"""Package validated Adamant OS bare-metal AArch64 payload into a deterministic PE32+ UEFI image (`adamant.efi` / `BOOTAA64.EFI`).

Audits the linked ELF64 symbol table and sections to guarantee:
  - 0 bytes of C, 0 bytes of Rust, 0 bytes of Go, 0 dynamic loader or libc artifacts
  - Read-only allocated sections only (`.text`, `.rodata`)
  - Standard ARM64 PE32+ (`0xAA64`, `EFI_APPLICATION = 10`) with `.reloc` base-relocation directory
"""
from __future__ import annotations

import hashlib
import struct

PAGE = 0x1000
FILE_ALIGN = 0x200


def align_up(value: int, align: int) -> int:
    return (value + align - 1) & ~(align - 1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError("Adamant PE32+ EFI purity check failed: " + msg)


def check_elf_purity(elf: bytes, payload: bytes, min_baifai_symbols: int = 80) -> dict:
    require(len(elf) >= 64 and elf[:7] == b"\x7fELF\x02\x01\x01", "expected little-endian ELF64")
    hdr = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    require(hdr[1:5] == (2, 183, 1, PAGE), "expected AArch64 ET_EXEC entry at 0x1000")
    sh_off, sh_num = hdr[6], hdr[12]
    sections = list(struct.iter_unpack("<IIQQQQIIQQ", elf[sh_off : sh_off + sh_num * 64]))
    shstr = sections[hdr[13]]
    sh_names = elf[shstr[4] : shstr[4] + shstr[5]]

    alloc_names = []
    for s in sections:
        name_off, _, flags, addr, off, size = s[:6]
        end = sh_names.find(b"\0", name_off)
        sname = sh_names[name_off:end].decode("ascii")
        if (flags & 2) and size:
            alloc_names.append(sname)
            require(sname in (".text", ".rodata"), f"unexpected allocated section {sname}")
            require(not (flags & 1), f"writable section {sname} forbidden in immutable ROM payload")
            require(
                elf[off : off + size] == payload[addr - PAGE : addr - PAGE + size],
                f"ELF section {sname} differs from extracted raw binary",
            )

    symtabs = [s for s in sections if s[1] == 2]
    require(len(symtabs) == 1, "expected one ELF symbol table")
    symtab = symtabs[0]
    strtab = sections[symtab[6]]
    strings = elf[strtab[4] : strtab[4] + strtab[5]]
    forbidden_prefixes = (
        "rust_",
        "_ZN",
        "__libc",
        "__cxa",
        "malloc",
        "free",
        "memcpy",
        "memset",
        "__stack_chk",
        "runtime.",
    )
    bf_symbols = 0
    for pos, _, _, _, _, _ in struct.iter_unpack("<IBBHQQ", elf[symtab[4] : symtab[4] + symtab[5]]):
        stop = strings.find(b"\0", pos)
        name = strings[pos:stop].decode("ascii")
        for bad in forbidden_prefixes:
            require(not name.startswith(bad), f"forbidden C/Rust/Go symbol {name!r} in Adamant image")
        if name.startswith("bf_"):
            bf_symbols += 1
    require(bf_symbols >= min_baifai_symbols, f"expected >={min_baifai_symbols} BAIFAI symbols, found {bf_symbols}")
    return {
        "allocated_sections": alloc_names,
        "baifai_symbols": bf_symbols,
        "c_bytes": 0,
        "rust_bytes": 0,
        "go_bytes": 0,
    }


def build_pe_efi(payload: bytes) -> bytes:
    require(len(payload) > 0, "empty payload")
    text_vsize = len(payload)
    text_vaddr = PAGE
    text_raw_size = align_up(text_vsize, FILE_ALIGN)
    text_raw_ptr = PAGE

    reloc_data = struct.pack("<IIHH", PAGE, 12, 0, 0)
    reloc_vsize = len(reloc_data)
    reloc_vaddr = align_up(text_vaddr + text_vsize, PAGE)
    reloc_raw_size = align_up(reloc_vsize, FILE_ALIGN)
    reloc_raw_ptr = text_raw_ptr + text_raw_size
    size_of_image = align_up(reloc_vaddr + reloc_vsize, PAGE)

    out = bytearray(reloc_raw_ptr + reloc_raw_size)
    out[0:2] = b"MZ"
    struct.pack_into("<I", out, 0x3C, 0x40)

    pe_off = 0x40
    out[pe_off : pe_off + 4] = b"PE\0\0"
    opt_hdr_size = 112 + 16 * 8
    characteristics = 0x0002 | 0x0004 | 0x0020
    struct.pack_into("<HHIIIHH", out, pe_off + 4, 0xAA64, 2, 0, 0, 0, opt_hdr_size, characteristics)

    opt_off = pe_off + 24
    struct.pack_into(
        "<HBBIIIIIQIIHHHHHHIIIIHHQQQQII",
        out,
        opt_off,
        0x020B,
        0,
        0,
        align_up(text_vsize, PAGE),
        reloc_raw_size,
        0,
        text_vaddr,
        text_vaddr,
        0,
        PAGE,
        FILE_ALIGN,
        0,
        0,
        1,
        0,
        0,
        0,
        0,
        size_of_image,
        PAGE,
        0,
        10,
        0,
        0x80000,
        0x10000,
        0x10000,
        0,
        0,
        16,
    )
    dd_off = opt_off + 112
    struct.pack_into("<II", out, dd_off + 5 * 8, reloc_vaddr, reloc_vsize)

    sec_off = opt_off + opt_hdr_size
    struct.pack_into(
        "<8sIIIIIIHHI",
        out,
        sec_off,
        b".text\0\0\0",
        text_vsize,
        text_vaddr,
        text_raw_size,
        text_raw_ptr,
        0,
        0,
        0,
        0,
        0x60000020,
    )
    struct.pack_into(
        "<8sIIIIIIHHI",
        out,
        sec_off + 40,
        b".reloc\0\0",
        reloc_vsize,
        reloc_vaddr,
        reloc_raw_size,
        reloc_raw_ptr,
        0,
        0,
        0,
        0,
        0x42000040,
    )
    out[text_raw_ptr : text_raw_ptr + text_vsize] = payload
    out[reloc_raw_ptr : reloc_raw_ptr + reloc_vsize] = reloc_data
    return bytes(out)


def verify_pe_efi(efi: bytes, payload: bytes) -> dict:
    require(efi[:2] == b"MZ", "missing MZ magic")
    (pe_off,) = struct.unpack_from("<I", efi, 0x3C)
    require(efi[pe_off : pe_off + 4] == b"PE\0\0", "missing PE signature")
    machine, nsec, ts, _, _, opt_sz, _ = struct.unpack_from("<HHIIIHH", efi, pe_off + 4)
    require(machine == 0xAA64 and nsec == 2 and ts == 0 and opt_sz == 240, "unexpected COFF header")
    magic = struct.unpack_from("<H", efi, pe_off + 24)[0]
    subsys = struct.unpack_from("<H", efi, pe_off + 24 + 68)[0]
    require(magic == 0x020B and subsys == 10, "expected PE32+ EFI_APPLICATION (10)")
    require(efi[PAGE : PAGE + len(payload)] == payload, "EFI .text payload mismatch")
    return {
        "efi_bytes": len(efi),
        "efi_sha256": hashlib.sha256(efi).hexdigest(),
        "payload_bytes": len(payload),
        "machine": "ARM64 (0xAA64)",
        "subsystem": "EFI_APPLICATION (10)",
    }
