"""Build deterministic 256 MiB ARM64 UEFI GPT + FAT32 + SHA-256 Merkle CoW disk image (`adamant-os-arm64.raw`).

Disk Layout (512-byte LBAs, 524,288 LBAs = 256 MiB):
  - LBA 0               : Protective MBR (0xEE)
  - LBA 1 .. 33         : Primary GPT Header & Partition Array
  - LBA 2048 .. 131071  : Partition 1 — 63 MiB FAT32 EFI System Partition:
                            \\EFI\\BOOT\\BOOTAA64.EFI
                            \\EFI\\ADAMANT\\SLOT_A.EFI
                            \\EFI\\ADAMANT\\SLOT_B.EFI
                            \\LICENSE.TXT
                          (Validated via `fsck_msdos -n`)
  - LBA 131072 .. 524254: Partition 2 — Adamant volumes, format in tools/cow_format.py:
                            LBA 0x20000         : Ring A (seeded with the factory volume)
                            LBA 0x30000         : Ring B
                            LBA 0x40000..0x5FFFF: 8 x 8 MiB snapshot banks
  - LBA 524255 .. 524287: Backup GPT Partition Array & Header
The kernel writes only inside partition 2, and only after it has found exactly this partition (type and GUID).
"""
from __future__ import annotations

import binascii
import hashlib
import json
from pathlib import Path
import shutil
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import cow_format  # noqa: E402
import artifacts  # noqa: E402
import default_fs  # noqa: E402
import forge  # noqa: E402
import safe_run  # noqa: E402

SECTOR = 512
TOTAL_LBAS = 524288  # 256 MiB (fits Ring A @ 0x20000, Ring B @ 0x30000, 8 x 8 MiB Venti /dump @ 0x40000..0x60000)
ESP_START_LBA = 2048
ESP_END_LBA = 131071
COW_START_LBA = cow_format.RING_A_LBA
COW_END_LBA = TOTAL_LBAS - 34
assert COW_START_LBA == ESP_END_LBA + 1 and COW_END_LBA >= cow_format.END_LBA - 1


def guid_le(u: str) -> bytes:
    p = u.split("-")
    return (
        struct.pack("<IHH", int(p[0], 16), int(p[1], 16), int(p[2], 16))
        + bytes.fromhex(p[3])
        + bytes.fromhex(p[4])
    )


def crc32(data: bytes) -> int:
    return binascii.crc32(data) & 0xFFFFFFFF


def build_fat32_esp(num_sectors: int, files: dict[tuple[str, ...], bytes]) -> bytes:
    """Construct a clean, spec-compliant FAT32 filesystem image without root/loop mounts."""
    spc = 1  # 1 sector (512B) per cluster => ~128,000 clusters >= 65,525 (true FAT32!)
    reserved = 32
    fats = 2
    # Compute sectors per FAT: (num_sectors - reserved) / (1 + fats * 4 / 512)
    spf = ((num_sectors - reserved + 127) // 128 + 7) & ~7
    data_start = reserved + fats * spf
    total_clusters = (num_sectors - data_start) // spc
    assert total_clusters >= 65525, f"FAT32 requires >=65525 clusters, got {total_clusters}"

    img = bytearray(num_sectors * SECTOR)

    # Boot Sector (BPB) at sector 0 & backup at sector 6
    bpb = bytearray(SECTOR)
    bpb[0:3] = b"\xEB\x58\x90"
    bpb[3:11] = b"ADAMANT1"
    struct.pack_into("<HBHBHHBHHHIII", bpb, 11, SECTOR, spc, reserved, fats, 0, 0, 0xF8, 0, 63, 255, ESP_START_LBA, num_sectors, spf)
    struct.pack_into("<HHIHH", bpb, 40, 0, 0, 2, 1, 6)  # RootClus=2, FSInfo=1, BkBootSec=6
    bpb[64] = 0x80
    bpb[66] = 0x29
    struct.pack_into("<I", bpb, 67, 0xAD4A1001)
    bpb[71:82] = b"ADAMANT_ESP"
    bpb[82:90] = b"FAT32   "
    bpb[510:512] = b"\x55\xAA"
    img[0:SECTOR] = bpb
    img[6 * SECTOR : 7 * SECTOR] = bpb

    fat_words = [0] * (spf * (SECTOR // 4))
    fat_words[0] = 0x0FFFFFF8
    fat_words[1] = 0x0FFFFFFF
    next_clus = 2

    def alloc_chain(data: bytes) -> int:
        nonlocal next_clus
        n = max(1, (len(data) + SECTOR - 1) // SECTOR)
        first = next_clus
        for i in range(n):
            c = first + i
            fat_words[c] = 0x0FFFFFFF if i == n - 1 else (c + 1)
            off = (data_start + (c - 2) * spc) * SECTOR
            chunk = data[i * SECTOR : (i + 1) * SECTOR]
            img[off : off + len(chunk)] = chunk
        next_clus += n
        return first

    def short_entry(name83: bytes, attr: int, clus: int, size: int) -> bytes:
        assert len(name83) == 11
        # Date 2026-12-22: ((2026-1980)<<9)|(12<<5)|22 = (46<<9)|384|22 = 23958
        date_val = ((2026 - 1980) << 9) | (12 << 5) | 22
        return struct.pack(
            "<11sBBBHHHHHHHI",
            name83,
            attr,
            0,
            0,
            0,
            date_val,
            date_val,
            (clus >> 16) & 0xFFFF,
            0,
            date_val,
            clus & 0xFFFF,
            size,
        )

    def fmt_83(comp: str) -> bytes:
        up = comp.upper()
        if "." in up:
            stem, ext = up.split(".", 1)
        else:
            stem, ext = up, ""
        assert 1 <= len(stem) <= 8 and len(ext) <= 3
        return stem.ljust(8).encode("ascii") + ext.ljust(3).encode("ascii")

    # Build directory tree
    tree: dict = {}
    for path_tup, payload in sorted(files.items()):
        cur = tree
        for part in path_tup[:-1]:
            cur = cur.setdefault(part, {})
        cur[path_tup[-1]] = payload

    def write_dir(node: dict, parent_clus: int, is_root: bool) -> int:
        nonlocal next_clus
        my_clus = next_clus
        fat_words[my_clus] = 0x0FFFFFFF
        next_clus += 1

        entries = bytearray()
        if is_root:
            entries.extend(short_entry(b"ADAMANT_ESP", 0x08, 0, 0))
        else:
            entries.extend(short_entry(b".          ", 0x10, my_clus, 0))
            entries.extend(short_entry(b"..         ", 0x10, 0 if parent_clus == 2 else parent_clus, 0))

        for name, val in sorted(node.items()):
            if isinstance(val, dict):
                sub_c = write_dir(val, my_clus, False)
                entries.extend(short_entry(fmt_83(name), 0x10, sub_c, 0))
            else:
                fc = alloc_chain(val)
                entries.extend(short_entry(fmt_83(name), 0x20, fc, len(val)))

        assert len(entries) <= SECTOR
        off = (data_start + (my_clus - 2) * spc) * SECTOR
        img[off : off + len(entries)] = entries
        return my_clus

    root_c = write_dir(tree, 2, True)
    assert root_c == 2

    # FSInfo at sector 1 & backup at sector 7
    free_clusters = total_clusters - (next_clus - 2)
    fsinfo = bytearray(SECTOR)
    struct.pack_into("<I", fsinfo, 0, 0x41615252)
    struct.pack_into("<I", fsinfo, 484, 0x61417272)
    struct.pack_into("<II", fsinfo, 488, free_clusters, next_clus)
    struct.pack_into("<I", fsinfo, 508, 0xAA550000)
    img[1 * SECTOR : 2 * SECTOR] = fsinfo
    img[7 * SECTOR : 8 * SECTOR] = fsinfo

    # Serialize both FAT copies
    fat_bytes = struct.pack(f"<{len(fat_words)}I", *fat_words)
    for f_idx in range(fats):
        foff = (reserved + f_idx * spf) * SECTOR
        img[foff : foff + len(fat_bytes)] = fat_bytes

    return bytes(img)


def esp_bytes(efi_bytes: bytes) -> bytes:
    lic_bytes = (ROOT / "LICENSE").read_bytes()
    esp_sectors = ESP_END_LBA - ESP_START_LBA + 1
    return build_fat32_esp(
        esp_sectors,
        {
            ("EFI", "BOOT", "BOOTAA64.EFI"): efi_bytes,
            ("EFI", "ADAMANT", "SLOT_A.EFI"): efi_bytes,
            ("EFI", "ADAMANT", "SLOT_B.EFI"): efi_bytes,
            ("LICENSE.TXT",): lic_bytes,
        },
    )


def disk_bytes(esp_img: bytes, factory_cow: bytes) -> bytes:
    """The whole disk image. tools/release_gate.py compares the file with this."""
    disk = bytearray(TOTAL_LBAS * SECTOR)

    # Protective MBR at LBA 0
    mbr = bytearray(SECTOR)
    struct.pack_into(
        "<BBBBBBBBII",
        mbr,
        446,
        0x00,
        0x00,
        0x02,
        0x00,
        0xEE,
        0xFF,
        0xFF,
        0xFF,
        1,
        TOTAL_LBAS - 1,
    )
    mbr[510:512] = b"\x55\xAA"
    disk[0:SECTOR] = mbr

    # GPT Partition Entry Array (128 entries * 128 bytes = 16,384 bytes = 32 LBAs)
    entries = bytearray(128 * 128)
    esp_type = guid_le("C12A7328-F81F-11D2-BA4B-00A0C93EC93B")
    esp_guid = guid_le("AD4A0001-2027-4A49-8001-000000000001")
    cow_type = guid_le(cow_format.PART_TYPE)
    cow_guid = guid_le(cow_format.PART_GUID)

    struct.pack_into(
        "<16s16sQQQ72s",
        entries,
        0,
        esp_type,
        esp_guid,
        ESP_START_LBA,
        ESP_END_LBA,
        0,
        "ADAMANT-EFI".encode("utf-16le").ljust(72, b"\x00"),
    )
    struct.pack_into(
        "<16s16sQQQ72s",
        entries,
        128,
        cow_type,
        cow_guid,
        COW_START_LBA,
        COW_END_LBA,
        0,
        "ADAMANT-MERKLE-COW".encode("utf-16le").ljust(72, b"\x00"),
    )
    entries_crc = crc32(entries)
    disk_guid = guid_le("AD4A0000-2027-4A49-9000-424149464149")

    def make_gpt_hdr(my_lba: int, alt_lba: int, entries_lba: int) -> bytes:
        hdr = bytearray(92)
        struct.pack_into(
            "<8sIIIIQQQQ16sQIII",
            hdr,
            0,
            b"EFI PART",
            0x00010000,
            92,
            0,
            0,
            my_lba,
            alt_lba,
            34,
            TOTAL_LBAS - 34,
            disk_guid,
            entries_lba,
            128,
            128,
            entries_crc,
        )
        struct.pack_into("<I", hdr, 16, crc32(hdr))
        return bytes(hdr).ljust(SECTOR, b"\x00")

    # Primary GPT (LBA 1 + LBAs 2..33)
    disk[1 * SECTOR : 2 * SECTOR] = make_gpt_hdr(1, TOTAL_LBAS - 1, 2)
    disk[2 * SECTOR : 34 * SECTOR] = entries

    # Backup GPT (LBAs TOTAL_LBAS-33..TOTAL_LBAS-2 + LBA TOTAL_LBAS-1)
    disk[(TOTAL_LBAS - 33) * SECTOR : (TOTAL_LBAS - 1) * SECTOR] = entries
    disk[(TOTAL_LBAS - 1) * SECTOR : TOTAL_LBAS * SECTOR] = make_gpt_hdr(TOTAL_LBAS - 1, 1, TOTAL_LBAS - 33)

    # Partition 1: FAT32 ESP
    disk[ESP_START_LBA * SECTOR : (ESP_END_LBA + 1) * SECTOR] = esp_img

    # Partition 2: Factory 256-Bit SHA-256 Merkle CoW Volume at NVME_RING_A_LBA (0x20000)
    cow_off = COW_START_LBA * SECTOR
    disk[cow_off : cow_off + len(factory_cow)] = factory_cow
    return bytes(disk)


def build_disk() -> dict:
    efi_path, kind = artifacts.efi_path()  # a development image goes to a disk with a development name
    efi_bytes = efi_path.read_bytes()
    esp_img = esp_bytes(efi_bytes)

    esp_check_path = ROOT / "target/adamant/esp_fat32.img"
    esp_check_path.write_bytes(esp_img)
    # macOS has fsck_msdos, Linux the fsck.fat of dosfstools. With -n both only read and report.
    fsck = shutil.which("fsck_msdos") or ("/sbin/fsck_msdos" if Path("/sbin/fsck_msdos").exists() else shutil.which("fsck.fat"))
    fsck_ok = False
    if fsck:
        r = safe_run.run([fsck, "-n", str(esp_check_path)], text=True, timeout=120)
        if r.returncode != 0:
            raise RuntimeError(f"{Path(fsck).name} failed on FAT32 ESP:\n{r.stdout}\n{r.stderr}")
        fsck_ok = True

    factory_cow = default_fs.build_factory_cow_bytes()
    # The disk is made by the program of forge/, written in BAIFAI. This file makes it a second time, and both must be the same.
    tool = (ROOT / "target/adamant" / forge.NAME).read_bytes()
    disk = forge.disk(tool, efi_bytes, (ROOT / "LICENSE").read_bytes(), forge.volume(tool, default_fs.load_site_files()))
    if disk != disk_bytes(esp_img, factory_cow):
        raise RuntimeError("the BAIFAI program gives another disk than tools/disk.py")

    for other in artifacts.DISK_NAME.values():
        (ROOT / "target" / other).unlink(missing_ok=True)
    raw_path = ROOT / "target" / artifacts.DISK_NAME[kind]
    raw_path.write_bytes(disk)

    report = {
        "disk_path": raw_path.relative_to(ROOT).as_posix(),
        "build": kind,
        "efi_sha256": hashlib.sha256(efi_bytes).hexdigest(),
        "disk_bytes": len(disk),
        "disk_sha256": hashlib.sha256(disk).hexdigest(),
        "fsck_msdos_verified": fsck_ok,
        "esp_lba_range": [ESP_START_LBA, ESP_END_LBA],
        "merkle_cow_lba_range": [COW_START_LBA, COW_END_LBA],
        "factory_merkle_root_sha256": factory_cow[0x80:0xA0].hex(),
    }
    (ROOT / "target/adamant/disk_manifest.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


EBS_BLOCK_BYTES = 524_288     # 512 KiB AWS EBS Direct API block size
EBS_1GIB_LBAS = 2_097_152     # 1 GiB = 2,097,152 * 512B LBAs


def build_ebs_1gib_blocks(efi_bytes: bytes, lic_bytes: bytes) -> dict[int, bytes]:
    """Build sparse non-zero 512 KiB blocks for a 1 GiB AWS EBS snapshot with Backup GPT at end of 1 GiB."""
    total_lbas = EBS_1GIB_LBAS
    cow_end_lba = total_lbas - 34
    esp_sectors = ESP_END_LBA - ESP_START_LBA + 1
    esp_img = build_fat32_esp(
        esp_sectors,
        {
            ("EFI", "BOOT", "BOOTAA64.EFI"): efi_bytes,
            ("EFI", "ADAMANT", "SLOT_A.EFI"): efi_bytes,
            ("EFI", "ADAMANT", "SLOT_B.EFI"): efi_bytes,
            ("LICENSE.TXT",): lic_bytes,
        },
    )

    blocks: dict[int, bytearray] = {}

    def write_span(byte_offset: int, payload: bytes) -> None:
        pos = 0
        rem = len(payload)
        while rem > 0:
            cur = byte_offset + pos
            b_idx = cur // EBS_BLOCK_BYTES
            b_off = cur % EBS_BLOCK_BYTES
            take = min(rem, EBS_BLOCK_BYTES - b_off)
            chunk = payload[pos : pos + take]
            if any(chunk):
                blk = blocks.setdefault(b_idx, bytearray(EBS_BLOCK_BYTES))
                blk[b_off : b_off + take] = chunk
            pos += take
            rem -= take

    mbr = bytearray(SECTOR)
    struct.pack_into("<BBBBBBBBII", mbr, 446, 0x00, 0x00, 0x02, 0x00, 0xEE, 0xFF, 0xFF, 0xFF, 1, total_lbas - 1)
    mbr[510:512] = b"\x55\xAA"
    write_span(0, bytes(mbr))

    entries = bytearray(128 * 128)
    esp_type = guid_le("C12A7328-F81F-11D2-BA4B-00A0C93EC93B")
    esp_guid = guid_le("AD4A0001-2027-4A49-8001-000000000001")
    cow_type = guid_le(cow_format.PART_TYPE)
    cow_guid = guid_le(cow_format.PART_GUID)
    struct.pack_into(
        "<16s16sQQQ72s",
        entries,
        0,
        esp_type,
        esp_guid,
        ESP_START_LBA,
        ESP_END_LBA,
        0,
        "ADAMANT-EFI".encode("utf-16le").ljust(72, b"\x00"),
    )
    struct.pack_into(
        "<16s16sQQQ72s",
        entries,
        128,
        cow_type,
        cow_guid,
        COW_START_LBA,
        cow_end_lba,
        0,
        "ADAMANT-MERKLE-COW".encode("utf-16le").ljust(72, b"\x00"),
    )
    entries_crc = crc32(entries)
    disk_guid = guid_le("AD4A0000-2027-4A49-9000-424149464149")

    def make_gpt_hdr(my_lba: int, alt_lba: int, entries_lba: int) -> bytes:
        hdr = bytearray(92)
        struct.pack_into(
            "<8sIIIIQQQQ16sQIII",
            hdr,
            0,
            b"EFI PART",
            0x00010000,
            92,
            0,
            0,
            my_lba,
            alt_lba,
            34,
            total_lbas - 34,
            disk_guid,
            entries_lba,
            128,
            128,
            entries_crc,
        )
        struct.pack_into("<I", hdr, 16, crc32(hdr))
        return bytes(hdr).ljust(SECTOR, b"\x00")

    write_span(1 * SECTOR, make_gpt_hdr(1, total_lbas - 1, 2))
    write_span(2 * SECTOR, bytes(entries))
    write_span(ESP_START_LBA * SECTOR, esp_img)

    # Partition 2 (COW_START_LBA = 0x20000) left zeroed clean for factory boot (loads embedded verified volume)
    write_span((total_lbas - 33) * SECTOR, bytes(entries))
    write_span((total_lbas - 1) * SECTOR, make_gpt_hdr(total_lbas - 1, 1, total_lbas - 33))
    return {k: bytes(v) for k, v in sorted(blocks.items())}


if __name__ == "__main__":
    print(json.dumps(build_disk(), indent=2))
