"""Volume format 2 (`ADMNTCOW`): the one Python description of what the program at EL0 writes and
accepts (wasm/hal.bfc, bare/store.bfc).

Used by tools/default_fs.py and tools/disk.py to build the factory volume, and by the tests to parse, check and
forge volumes. The layout constants are the COW_* and COWH_* equates of hal/arm64/state.inc; tests/test_cow_format.py
compares the two. `python3 tools/cow_format.py --vectors` prints test vectors for ports of the format.

A bank is a 256-byte superblock, the tables, and the extents:
  superblock[0xE0:0x100] = HMAC-SHA-256(K_mac, superblock[0:0xE0])
  superblock[0x80:0xA0]  = SHA-256 of everything after the superblock
The keys come from a 32-byte root key that the instance keeps in a boot-services-only firmware variable.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import hmac
import json
import struct
import sys

MAGIC = b"ADMNTCOW"
SCHEMA = 2
HDR = 0x100
INODE_OFF, INODE_MAX, INODE_STRIDE = 0x100, 128, 192
KV_OFF, KV_MAX, KV_STRIDE = 0x6100, 64, 256
SVC_OFF, SVC_MAX, SVC_STRIDE = 0xA100, 16, 256
AUDIT_OFF, AUDIT_MAX, AUDIT_STRIDE = 0xB100, 64, 128
TLS_OFF, TLS_MAX_LIST = 0xD100, 6144
AUDBASE_OFF, SNAPREG_OFF, SEAL_OFF, SEAL_BYTES = 0xE920, 0xEA00, 0xEB00, 0xC0
DATA_OFF = 0xF100
ARENA_CAP = 0x5E0000
FILE_MAX, KV_VAL_MAX, AUDIT_MSG_MAX = 0x400000, 16384, 79
BANK_FACTORY, BANK_RING_A, BANK_RING_B, BANK_SNAP0 = 0, 1, 2, 0x10

SECTOR = 512
RING_A_LBA, RING_B_LBA, SNAP0_LBA, SNAP_STRIDE, END_LBA = 0x20000, 0x30000, 0x40000, 0x4000, 0x60000
PART_TYPE, PART_GUID = "0FC63DAF-8483-4772-8E79-3D69D8477DE4", "AD4A0002-2027-4A49-8002-000000000002"   # the GPT entry that holds all of it
BANK_LBA = {BANK_RING_A: RING_A_LBA, BANK_RING_B: RING_B_LBA, **{BANK_SNAP0 + i: SNAP0_LBA + i * SNAP_STRIDE for i in range(8)}}

# ST_STORAGE_REASON
OK, BAD_MAC, ROLLBACK, BAD_DIGEST, BAD_STRUCTURE, BAD_LAYOUT, IO_ERROR = range(7)
REASONS = ("ok", "bad-mac", "rollback", "bad-digest", "bad-structure", "bad-layout", "io-error")

# Firmware variables
VENDOR_GUID = "ad4a0003-2027-4a49-8003-000000000003"
SEAL_NAME, FLOOR_NAME = "AdamantSeal", "AdamantFloor"
SEAL_ATTRS, FLOOR_ATTRS = 3, 7                      # NV+BS, NV+BS+RT

HEADER = struct.Struct("<8sQQQIIIIQ32sIIQQQII32s32s32s32s")
HEADER_FIELDS = (
    "magic", "meta", "arena_bytes", "generation", "schema", "bank", "zero0", "svc_count", "kv_reserved", "image_sha256",
    "audit_count", "fw_deny_ip", "zero1", "slot_a", "slot_b", "fw_deny_mask", "fw_syn_cap", "digest", "audit_head", "zero3", "mac",
)
assert HEADER.size == HDR


class FormatError(ValueError):
    def __init__(self, reason: int, text: str):
        super().__init__(f"{REASONS[reason]}: {text}")
        self.reason = reason


@dataclass(frozen=True)
class Keys:
    mac: bytes
    enc: bytes
    aud: bytes


def derive_keys(root: bytes) -> Keys:
    return Keys(*(hmac.new(root, label, hashlib.sha256).digest() for label in (b"ADAMANT-KEY-MAC\0", b"ADAMANT-KEY-ENC\0", b"ADAMANT-KEY-AUD\0")))


# --- the metadata word (fs/merkle_cow.bfc: cow_root_tag, cow_root_pack)
def root_tag(word: int) -> int:
    a, b, c = word & 0xFFFF, word >> 16 & 0xFFFF, word >> 32 & 0xFFFF
    m = (((a + 40503) ^ (b << 1) ^ (c << 3)) * 73856093) & (1 << 64) - 1
    return (m ^ m >> 16) & 0xFFFF


def root_pack(gen: int, inodes: int, kvs: int, snap_mask: int, cfg: int, valid: int = 1) -> int:
    word = gen & 0x7FFF | valid << 15 | inodes << 16 | kvs << 24 | (snap_mask & 0xFF) << 32 | (cfg & 0xFF) << 40
    return word | root_tag(word) << 48


# --- superblock
def parse_header(vol: bytes) -> dict:
    return dict(zip(HEADER_FIELDS, HEADER.unpack_from(vol)))


def pack_header(**fields) -> bytes:
    base = {k: (b"" if k in ("magic", "image_sha256", "digest", "audit_head", "zero3", "mac") else 0) for k in HEADER_FIELDS}
    base.update(magic=MAGIC, schema=SCHEMA)
    unknown = fields.keys() - base.keys()
    if unknown:
        raise ValueError(f"no such superblock field: {sorted(unknown)}")
    base.update(fields)
    return HEADER.pack(*(base[k] for k in HEADER_FIELDS))


def payload_digest(vol: bytes) -> bytes:
    arena = struct.unpack_from("<Q", vol, 0x10)[0]
    return hashlib.sha256(vol[HDR : DATA_OFF + arena]).digest()


def header_mac(vol: bytes, keys: Keys) -> bytes:
    return hmac.new(keys.mac, bytes(vol[:0xE0]), hashlib.sha256).digest()


def resign(vol: bytearray, keys: Keys | None = None) -> bytearray:
    """Recompute the digest and, with keys, the MAC: what the instance would write for these contents."""
    vol[0x80:0xA0] = payload_digest(vol)
    if keys:
        vol[0xE0:0x100] = header_mac(vol, keys)
    return vol


def volume_bytes(vol: bytes) -> int:
    """Bytes of a bank that are read and written: whole 4 KiB pages."""
    return DATA_OFF + struct.unpack_from("<Q", vol, 0x10)[0] + 4095 & ~4095


# --- tables
def entries(vol: bytes, off: int, count: int, stride: int):
    for i in range(count):
        e = vol[off + i * stride : off + (i + 1) * stride]
        if struct.unpack_from("<I", e)[0]:
            yield i, e


def files(vol: bytes) -> dict[str, bytes]:
    out = {}
    for _, e in entries(vol, INODE_OFF, INODE_MAX, INODE_STRIDE):
        off, size, plen = *struct.unpack_from("<II", e, 8), struct.unpack_from("<I", e, 0x18)[0]
        out[e[0x20 : 0x20 + plen].decode()] = bytes(vol[DATA_OFF + off : DATA_OFF + off + size])
    return out


def kvs(vol: bytes) -> dict[str, tuple[int, bytes]]:
    out = {}
    for _, e in entries(vol, KV_OFF, KV_MAX, KV_STRIDE):
        ver, off, size, klen = struct.unpack_from("<IIII", e, 4)
        out[e[0x20 : 0x20 + klen].decode()] = (ver, bytes(vol[DATA_OFF + off : DATA_OFF + off + size]))
    return out


# --- audit chain
def audit_link(prev: bytes, record: bytes, keys: Keys) -> bytes:
    """Chain value after `record`. Its own chain field (+0x10..0x18, the first 8 bytes of this value) counts as zero."""
    return hmac.new(keys.aud, prev + record[:0x10] + b"\0" * 8 + record[0x18:0x80], hashlib.sha256).digest()


def audit_seq(count: int, slot: int) -> int:
    """Sequence number of the record in ring slot `slot` after `count` records, 0 = unused."""
    return 0 if count <= slot else count - ((count - 1 - slot) & 63)


def audit_records(vol: bytes, count: int) -> list[bytes]:
    """The records still in the ring, oldest first."""
    return [bytes(vol[AUDIT_OFF + (s - 1) % 64 * 128 :][:128]) for s in range(max(1, count - 63), count + 1)]


def audit_verify(vol: bytes, count: int, head: bytes, keys: Keys) -> bool:
    h = bytes(vol[AUDBASE_OFF : AUDBASE_OFF + 32])
    for seq, rec in zip(range(max(1, count - 63), count + 1), audit_records(vol, count)):
        h = audit_link(h, rec, keys)
        if struct.unpack_from("<Q", rec)[0] != seq or rec[0x10:0x18] != h[:8]:
            return False
    return hmac.compare_digest(h, head)


# --- structure: the same rules as cow_check_structure in `metal/nvme.bfc`
def extent_ok(off: int, size: int, longest: int, arena: int) -> bool:
    return 0 <= arena <= ARENA_CAP and arena % 8 == 0 and off % 8 == 0 and 0 <= off <= arena and 0 <= size <= longest and size <= arena - off


def check_structure(vol: bytes, bank: int, keys: Keys | None = None) -> None:
    def need(cond, text):
        if not cond:
            raise FormatError(BAD_STRUCTURE, text)

    h = parse_header(vol)
    arena, meta = h["arena_bytes"], h["meta"]
    need(0 <= arena <= ARENA_CAP and arena % 8 == 0 and DATA_OFF + arena <= len(vol), "arena size")
    need(meta >> 48 == root_tag(meta) and meta >> 15 & 1 and meta & 0x7FFF == h["generation"] & 0x7FFF, "metadata word")
    need(meta >> 44 & 15 == 0, "unknown configuration bits")
    need(h["fw_syn_cap"] == 0 or 16 <= h["fw_syn_cap"] <= 65535, "SYN burst limit")
    extents = []
    counts = [0, 0, 0]
    for i, e in entries(vol, INODE_OFF, INODE_MAX, INODE_STRIDE):
        active, mime, off, size, _, plen = struct.unpack_from("<IIIIQI", e)
        need(active == 1 and mime <= 15 and 2 <= plen <= 124, f"inode {i}")
        path = e[0x20 : 0x20 + plen]
        need(path[:1] == b"/" and min(path) >= 32 and e[0x20 + plen] == 0, f"path of inode {i}")
        need(extent_ok(off, size, FILE_MAX, arena), f"extent of inode {i}")
        extents.append((off, size))
        counts[0] += 1
    for i, e in entries(vol, KV_OFF, KV_MAX, KV_STRIDE):
        active, ver, off, size, klen = struct.unpack_from("<IIIII", e)
        need(active == 1 and 1 <= klen <= 64 and 1 <= ver <= h["kv_reserved"], f"KV record {i}")
        need(all(33 <= c <= 126 and c not in b'"\\' for c in e[0x20 : 0x20 + klen]), f"key of KV record {i}")
        need(extent_ok(off, size, KV_VAL_MAX, arena), f"extent of KV record {i}")
        extents.append((off, size))
        counts[1] += 1
    for i, e in entries(vol, SVC_OFF, SVC_MAX, SVC_STRIDE):
        active, op = struct.unpack_from("<II", e)
        rlen, klen, flags = struct.unpack_from("<III", e, 0x14)
        need(active == 1 and 1 <= op <= 7 and 6 <= rlen <= 63 and klen <= 63 and flags <= 255, f"service {i}")
        need(e[0x20:0x25] == b"/api/" and e[0x20 + rlen] == 0 and e[0x60 + klen] == 0, f"strings of service {i}")
        counts[2] += 1
    need(counts[0] == meta >> 16 & 255 and counts[1] == meta >> 24 & 255 and counts[2] == h["svc_count"], "entry counts")
    extents = sorted(x for x in extents if x[1])
    need(all(a + n <= b for (a, n), (b, _) in zip(extents, extents[1:])), "overlapping extents")
    for slot in range(AUDIT_MAX):
        seq, _, _, _, mlen = struct.unpack_from("<QQQII", vol, AUDIT_OFF + slot * AUDIT_STRIDE)
        need(seq == audit_seq(h["audit_count"], slot) and mlen <= AUDIT_MSG_MAX, f"audit record in slot {slot}")
    if keys and bank != BANK_FACTORY:
        need(audit_verify(vol, h["audit_count"], h["audit_head"], keys), "audit chain")
    if bank in (BANK_RING_A, BANK_RING_B):
        active, alg, count, size = struct.unpack_from("<IIII", vol, TLS_OFF)
        need(active <= 1, "certificate area")
        if active:
            need(alg <= 1 and 1 <= count <= 4 and 128 <= size <= TLS_MAX_LIST, "certificate list")
            pos, seen = 0, 0
            while pos < size:
                n = int.from_bytes(vol[TLS_OFF + 16 + pos : TLS_OFF + 19 + pos], "big")
                pos, seen = pos + n + 5, seen + 1
            need(pos == size and seen == count, "certificate framing")
        need(struct.unpack_from("<II", vol, SEAL_OFF) == (1, 128), "sealed credentials")
    else:
        need(not any(vol[AUDIT_OFF:DATA_OFF]), "instance state in a portable volume")


def check(vol: bytes, bank: int, keys: Keys, floor: int = 0, floor_mac: bytes | None = None) -> dict:
    """Accept or refuse a bank exactly as the machine does; raises FormatError with the machine's reason."""
    h = parse_header(vol)
    if h["magic"] != MAGIC or not hmac.compare_digest(h["mac"], header_mac(vol, keys)):
        raise FormatError(BAD_MAC, "superblock is not authentic")
    if h["schema"] != SCHEMA or h["bank"] != bank:
        raise FormatError(BAD_MAC, f"superblock belongs to bank {h['bank']:#x}, schema {h['schema']}")
    if h["arena_bytes"] > ARENA_CAP or h["arena_bytes"] % 8:
        raise FormatError(BAD_STRUCTURE, "arena size")
    if h["digest"] != payload_digest(vol):
        raise FormatError(BAD_DIGEST, "payload differs from the authenticated digest")
    check_structure(vol, bank, keys)
    if h["generation"] < floor:
        raise FormatError(ROLLBACK, f"generation {h['generation']} is below the floor {floor}")
    if h["generation"] == floor and floor_mac is not None and h["mac"] != floor_mac:
        raise FormatError(ROLLBACK, f"another volume of generation {floor} was committed")
    return h


# --- sealed credentials: ChaCha20-Poly1305 under a key used once (fresh salt, bank and generation)
def _chacha(key: bytes, counter: int, nonce: bytes, data: bytes) -> bytes:
    out = bytearray()
    for n in range(0, len(data), 64):
        init = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574, *struct.unpack("<8I", key), counter + n // 64, *struct.unpack("<3I", nonce)]
        s = init[:]
        for _ in range(10):
            for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
                for x, y, z, r in ((a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7)):
                    s[x] = s[x] + s[y] & 0xFFFFFFFF
                    v = s[z] ^ s[x]
                    s[z] = (v << r | v >> 32 - r) & 0xFFFFFFFF
        block = struct.pack("<16I", *(a + b & 0xFFFFFFFF for a, b in zip(s, init)))
        out += bytes(p ^ k for p, k in zip(data[n : n + 64], block))
    return bytes(out)


def _poly1305(key: bytes, msg: bytes) -> bytes:
    r, s, acc = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF, int.from_bytes(key[16:], "little"), 0
    for n in range(0, len(msg), 16):
        acc = (acc + int.from_bytes(msg[n : n + 16] + b"\1", "little")) * r % ((1 << 130) - 5)
    return (acc + s & (1 << 128) - 1).to_bytes(16, "little")


def _seal_params(salt: bytes, bank: int, gen: int, keys: Keys) -> tuple[bytes, bytes]:
    aad = struct.pack("<IIQ", bank, SCHEMA, gen)
    return hmac.new(keys.enc, b"ADAMANT-SECRETS\0" + salt + aad, hashlib.sha256).digest(), aad


def _tag(key: bytes, aad: bytes, ct: bytes) -> bytes:
    pad = lambda b: b + b"\0" * (-len(b) % 16)  # noqa: E731
    return _poly1305(_chacha(key, 0, bytes(12), bytes(32)), pad(aad) + pad(ct) + struct.pack("<QQ", len(aad), len(ct)))


def seal(secrets: dict, salt: bytes, bank: int, gen: int, keys: Keys) -> bytes:
    plain = struct.pack("<IIQ32s32s48x", 1, secrets["auth_mode"], 0, secrets["verifier"], secrets["p256"])
    key, aad = _seal_params(salt, bank, gen, keys)
    ct = _chacha(key, 1, bytes(12), plain)
    return struct.pack("<IIQ", 1, 128, 0) + salt + ct + _tag(key, aad, ct)


def unseal(vol: bytes, keys: Keys) -> dict:
    h = parse_header(vol)
    blk = bytes(vol[SEAL_OFF : SEAL_OFF + SEAL_BYTES])
    key, aad = _seal_params(blk[0x10:0x30], h["bank"], h["generation"], keys)
    ct = blk[0x30:0xB0]
    if not hmac.compare_digest(_tag(key, aad, ct), blk[0xB0:]):
        raise FormatError(BAD_MAC, "sealed credentials do not open")
    _, mode, _, verifier, p256 = struct.unpack("<IIQ32s32s48x", _chacha(key, 1, bytes(12), ct))
    return {"auth_mode": mode, "verifier": verifier, "p256": p256}


# --- building
@dataclass
class Spec:
    """Contents of a volume before serialization."""

    files: dict[str, tuple[int, bytes, int]] = field(default_factory=dict)   # path -> (mime, content, etag)
    kvs: dict[str, tuple[int, bytes]] = field(default_factory=dict)          # key -> (version, value)
    csp_strict: int = 1
    slot_a: int = 0x00300001                                                 # version 1, healthy, signed
    generation: int = 1
    kv_reserved: int = 0


def build_portable(spec: Spec, bank: int = BANK_FACTORY, keys: Keys | None = None) -> bytes:
    """A volume without instance state: the factory volume, or with keys a snapshot."""
    arena, tables = bytearray(), bytearray(DATA_OFF)

    def place(data: bytes) -> int:
        off = len(arena)
        arena.extend(data + b"\0" * (-len(data) % 8))
        return off

    for i, (path, (mime, content, etag)) in enumerate(sorted(spec.files.items())):
        name = path.encode()
        struct.pack_into("<IIIIQII", tables, INODE_OFF + i * INODE_STRIDE, 1, mime, place(content), len(content), etag, len(name), 0)
        tables[INODE_OFF + i * INODE_STRIDE + 0x20 : INODE_OFF + i * INODE_STRIDE + 0x20 + len(name)] = name
    for i, (key, (version, value)) in enumerate(sorted(spec.kvs.items())):
        name = key.encode()
        struct.pack_into("<IIIII", tables, KV_OFF + i * KV_STRIDE, 1, version, place(value), len(value), len(name))
        tables[KV_OFF + i * KV_STRIDE + 0x20 : KV_OFF + i * KV_STRIDE + 0x20 + len(name)] = name
    if len(arena) > ARENA_CAP:
        raise ValueError(f"contents take {len(arena)} bytes, more than {ARENA_CAP}")
    vol = tables + arena
    vol += bytes(-len(vol) % 4096)
    vol[:HDR] = pack_header(
        meta=root_pack(spec.generation, len(spec.files), len(spec.kvs), 0, spec.csp_strict),
        arena_bytes=len(arena), generation=spec.generation, bank=bank, kv_reserved=spec.kv_reserved, slot_a=spec.slot_a,
    )
    resign(vol, keys)
    check_structure(vol, bank, keys)
    return bytes(vol)


def read_bank(disk: bytes, bank: int, off: int | None = None) -> bytearray:
    """The bytes the machine would read for `bank` from a raw disk image (one page when it holds no volume). `off`: where it lies, if not at its own place."""
    off = BANK_LBA[bank] * SECTOR if off is None else off
    page = disk[off : off + 4096]
    arena = struct.unpack_from("<Q", page, 0x10)[0]
    if page[:8] != MAGIC or arena > ARENA_CAP:
        return bytearray(page)
    return bytearray(disk[off : off + volume_bytes(page)])


def vectors() -> dict:
    """Fixed inputs and the exact bytes they give, for a port that serializes the format itself."""
    keys = derive_keys(bytes(range(32)))
    spec = Spec({"/a.txt": (9, b"hello", 0xA430D84680AABD0B)}, {"k": (3, b"v")}, generation=0x8001, kv_reserved=4099)
    factory = build_portable(Spec(spec.files))
    snap = build_portable(spec, BANK_SNAP0 + 2, keys)
    rec = struct.pack("<QQQII80sQQ", 1, 2, 0, 200, 5, b"hello", 1, 7)
    sealed = seal({"auth_mode": 3, "verifier": b"\x11" * 32, "p256": b"\x22" * 32}, b"\x33" * 32, BANK_RING_A, 5, keys)
    return {
        "root_key": bytes(range(32)).hex(),
        "keys": {"mac": keys.mac.hex(), "enc": keys.enc.hex(), "aud": keys.aud.hex()},
        "root_pack(gen=1,inodes=4,kvs=0,snaps=0,cfg=1)": hex(root_pack(1, 4, 0, 0, 1)),
        "factory_superblock": factory[:HDR].hex(),
        "factory_sha256": hashlib.sha256(factory).hexdigest(),
        "snapshot2_superblock": snap[:HDR].hex(),
        "snapshot2_sha256": hashlib.sha256(snap).hexdigest(),
        "audit_link(zero, record)": audit_link(bytes(32), rec, keys).hex(),
        "sealed_credentials": sealed.hex(),
    }


if __name__ == "__main__":
    if "--vectors" in sys.argv:
        print(json.dumps(vectors(), indent=2))
    else:
        raise SystemExit(__doc__)
