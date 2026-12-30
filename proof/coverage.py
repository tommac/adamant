"""What was proven about the bytes of an image, and what was not, computed from the linked file.

Every byte of the two sections is given to exactly one entry. BAIFAI functions are `proven` when this image's machine code
was decoded, matched to the source rows and accepted by Lean. The assembly between them is `trusted`: it was tested, and
nothing here proves it. The program at EL0 is `compiled`: BAIFAI's native compiler made it from BAIFAI, it was tested, and
nothing here proves its machine code. For both this module checks one thing only, that they enter the proven code at
function entries. All public numbers are taken from this record (tools/claims.py).
"""
from __future__ import annotations

import hashlib
import json
import struct

import validate as v

SCHEMA = 1
BASE = 0x1000


class CoverageError(ValueError):
    pass


def require(ok: object, message: str) -> None:
    if not ok:
        raise CoverageError(message)


def read_elf(elf: bytes) -> tuple[dict[str, tuple[int, bytes, int]], list[tuple[int, str, str]]]:
    """({section: (address, bytes, flags)}, [(address, section, symbol)]) of the allocated part of a linked ELF64."""
    require(elf[:7] == b"\x7fELF\2\1\1" and len(elf) >= 64, "expected little-endian ELF64")
    head = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    table = list(struct.iter_unpack("<IIQQQQIIQQ", elf[head[6] : head[6] + head[12] * 64]))
    names = elf[table[head[13]][4] : table[head[13]][4] + table[head[13]][5]]

    def text(blob: bytes, at: int) -> str:
        return blob[at : blob.index(b"\0", at)].decode("ascii")

    sections, index = {}, {}
    for i, s in enumerate(table):
        if s[2] & 2 and s[5]:
            name = text(names, s[0])
            require(s[1] == 1 and name not in sections, f"unexpected section {name}")
            sections[name], index[i] = (s[3], elf[s[4] : s[4] + s[5]], s[2]), name
    symbols = []
    for s in table:
        if s[1] == 2:
            strings = elf[table[s[6]][4] : table[s[6]][4] + table[s[6]][5]]
            for at, _, _, section, addr, _ in struct.iter_unpack("<IBBHQQ", elf[s[4] : s[4] + s[5]]):
                name = text(strings, at)
                if section in index and name and name[0] != "$":
                    symbols.append((addr, index[section], name))
    return sections, sorted(symbols)


def _signed(value: int, bits: int) -> int:
    return value - (1 << bits) if value >> (bits - 1) else value


def branch_target(word: int, pc: int) -> int | None:
    """Where a direct branch goes: B, BL, B.cond, CBZ, CBNZ, TBZ, TBNZ."""
    if word & 0x7C000000 == 0x14000000:
        return pc + 4 * _signed(word & 0x3FFFFFF, 26)
    if word & 0xFF000010 == 0x54000000 or word & 0x7E000000 == 0x34000000:
        return pc + 4 * _signed(word >> 5 & 0x7FFFF, 19)
    if word & 0x7E000000 == 0x36000000:
        return pc + 4 * _signed(word >> 5 & 0x3FFF, 14)
    return None


def addresses_formed(words: list[int], start: int) -> list[tuple[int, int]]:
    """(pc, address) for each ADRP with a following ADD of the same register, and each ADR."""
    out = []
    for i, w in enumerate(words):
        pc = start + 4 * i
        if w & 0x1F000000 != 0x10000000:
            continue
        imm = _signed((w >> 5 & 0x7FFFF) << 2 | w >> 29 & 3, 21)
        if not w >> 31:
            out.append((pc, pc + imm))
            continue
        page, reg = (pc & ~0xFFF) + (imm << 12), w & 31
        for nxt in words[i + 1 : i + 4]:
            if nxt & 0xFFC00000 == 0x91000000 and nxt >> 5 & 31 == reg:
                out.append((pc, page + (nxt >> 10 & 0xFFF)))
                break
    return out


_FIXED = {
    8: 0xAA0003E9, 9: 0xF100013F, 10: 0x9A8B1149, 11: 0xEB0A013F, 13: 0xD65F03C0, 14: 0x8A0A0129, 15: 0xAA0A0129, 16: 0xCA0A0129,
    17: 0x8B0A0129, 18: 0xCB0A0129, 19: 0x9B0A7D29, 20: 0x9ACA2129, 21: 0x9ACA2929, 22: 0x9ACA2529,
}


def encode_record(record: int, index: int) -> int:
    """The instruction a self-reassembly record stands for, from the architecture manual rather than from the emitter."""
    op, arg = record >> 26, record & 0x3FFFFFF
    if op in (1, 2):
        require(arg < 4096, "bad frame record")
        return (0xD10003FF if op == 1 else 0x910003FF) | arg << 10
    if op in (3, 4):
        require(arg >> 5 < 4096, "bad stack record")
        return (0xF90003E0 if op == 3 else 0xF94003E0) | (arg >> 5) << 10 | arg & 31
    if op in (5, 6):
        require(arg < 1 << 23, "bad constant record")
        return (0xD2800000 if op == 5 else 0xF2800000) | arg
    if op == 7:
        return 0x94000000 | (arg - index) & 0x3FFFFFF
    if op == 12:
        require(arg < 14, "bad condition record")
        return 0x9A9F07E9 | (arg ^ 1) << 12
    require(op in _FIXED and arg == 0, f"unknown self-reassembly record {op}:{arg}")
    return _FIXED[op]


def check_records(records: bytes, code: bytes) -> int:
    """The boot-time emitter must be able to produce exactly the validated code from its records."""
    require(len(records) == len(code) and len(code) % 4 == 0, "one self-reassembly record per instruction is required")
    for i, ((r,), (w,)) in enumerate(zip(struct.iter_unpack("<I", records), struct.iter_unpack("<I", code))):
        require(encode_record(r, i) == w, f"self-reassembly record {i} gives 0x{encode_record(r, i):08x}, the image has 0x{w:08x}")
    return len(code) // 4


def _pieces(section: tuple[int, bytes, int], symbols: list[tuple[int, str]]) -> list[dict]:
    """Split a section at its symbols. Several names for one address become one entry with aliases."""
    base, data, _ = section
    end = base + len(data)
    marks: dict[int, list[str]] = {base: []}
    for addr, name in symbols:
        require(base <= addr <= end, f"{name} lies outside its section")
        if addr < end:
            marks.setdefault(addr, []).append(name)
    starts = sorted(marks)
    out = []
    for a, b in zip(starts, starts[1:] + [end]):
        names = sorted(marks[a])
        out.append({"name": names[0] if names else "(unnamed)", "address": a, "bytes": b - a, **({"aliases": names[1:]} if names[1:] else {})})
    return out


# What stands in the program for a function that it takes from the kernel (bare/target.bfc): x16 = the checked code + place, go there.
_STUB, _BR = 0xF9401B90, 0xD61F0200


def program_code(program: bytes, entries: dict[int, str]) -> tuple[int, set[str]]:
    """(bytes of code, functions of the kernel that it calls). `entries` is {place: name}. The constants follow the code; the start of the program forms their address."""
    words = [w for (w,) in struct.iter_unpack("<I", program[: len(program) & ~3])]
    require(len(words) > 10 and words[7] == 0x10000010 and words[8] & 0xFFE0001F == 0xD2800011 and words[9] & 0xFFE0001F == 0xF2A00011, "the program does not start as bare/target.bfc makes it")
    size = 28 + (words[8] >> 5 & 0xFFFF) + ((words[9] >> 5 & 0xFFFF) << 16)
    require(size % 4 == 0 and 40 < size <= len(program), "the program's code does not end in the program")
    called = set()
    for i, w in enumerate(words[: size // 4]):
        if w & 0xFFFFFC1F == _BR or w == _STUB:                         # the only jumps to an address that is computed
            j = i if w == _STUB else i - 3
            hi, lo = words[j + 1], words[j + 2]
            require(words[j] == _STUB and words[j + 3] == _BR and hi & 0xFFC003FF == 0x91400210 and lo & 0xFFC003FF == 0x91000210, f"word {i} of the program is no whole call of checked code")
            place = (hi >> 10 & 0xFFF) << 12 | lo >> 10 & 0xFFF
            require(place in entries, f"the program enters the checked code at 0x{place:x}, which is no function")
            called.add(entries[place])
    return size, called


def compute(elf: bytes, image: bytes, module: dict, *, lean_checked: bool) -> dict:
    """The record for this image. `lean_checked` is whether Lean accepted the proof generated from these bytes."""
    code, offsets, first = v.linked_text(elf, image)
    report = v.validate(module, code, offsets)
    sections, symbols = read_elf(elf)
    require(set(sections) == {".text", ".rodata"}, f"unexpected sections {sorted(sections)}")
    text = sections[".text"]
    require(text[2] & 5 == 4, ".text must be executable and read-only")
    require(sections[".rodata"][2] & 5 == 0, ".rodata must be neither writable nor executable")
    end, rodata = text[0] + len(text[1]), sections[".rodata"]
    require(text[0] == BASE and rodata[0] >= end and len(image) == rodata[0] + len(rodata[1]) - BASE, "unexpected memory layout")
    require(not any(image[end - BASE : rodata[0] - BASE]), "the padding after .text is not zero")
    last = first + len(code)
    at = {name: addr for addr, _, name in symbols}
    entries = {first + off: name for name, off in sorted(offsets.items(), reverse=True)}

    ops = rodata
    records = ops[1][at["ops_begin"] - ops[0] : at["ops_end"] - ops[0]]
    check_records(records, code)

    # The assembly: branches stay inside the text, and reach proven code at function entries only.
    called: set[str] = set()
    whole = [w for (w,) in struct.iter_unpack("<I", text[1])]
    outside = [(text[0], first), (last, text[0] + len(text[1]))]
    for a, b in outside:
        words = whole[(a - text[0]) // 4 : (b - text[0]) // 4]
        for i, w in enumerate(words):
            target = branch_target(w, a + 4 * i)
            if target is None:
                continue
            require(text[0] <= target < text[0] + len(text[1]), f"branch at 0x{a + 4 * i:x} leaves the text")
            require(not first <= target < last or target in entries, f"branch at 0x{a + 4 * i:x} enters a proven function in the middle")
            if target in entries:
                called.add(entries[target])
        for pc, addr in addresses_formed(words, a):
            if first < addr < last:             # the first function's address is also where the code begins, which is what the assembly takes it for
                require(addr in entries, f"0x{pc:x} forms an address inside a proven function (0x{addr:x})")
                called.add(entries[addr])

    program = rodata[1][at["program_begin"] - rodata[0] : at["program_end"] - rodata[0]]
    program_bytes, taken = program_code(program, {off: name for name, off in sorted(offsets.items(), reverse=True)})

    nodes, names = v.source_functions(module)
    calls = {n: {r[1] for r in v.source_rows(fn, nodes, names)[:-1] if r[0] == "call"} for n, fn in nodes.items()}
    called, taken = {names[n] for n in called}, {names[n] for n in taken}
    reach, todo = called | taken, list(called | taken)
    while todo:
        for callee in calls[todo.pop()] - reach:
            reach.add(callee)
            todo.append(callee)

    status = "proven" if lean_checked else "validated"
    functions = []
    for p in _pieces(text, [(a, n) for a, s, n in symbols if s == ".text" and n not in ("kernel_begin", "kernel_end")]):
        inside = first <= p["address"] < last
        if inside:
            name = names[entries[p["address"]]]
            p = {**p, "name": name, "aliases": sorted(a for a, t in names.items() if t == name and a != name)}
            if not p["aliases"]:
                del p["aliases"]
            p["reachable"] = name in reach
        functions.append({**p, "address": f"0x{p['address']:x}", "status": status if inside else "trusted"})
    data = []
    for p in _pieces(ops, [(a, n) for a, s, n in symbols if s == ".rodata" and n != "image_end"]):
        inside = at["ops_begin"] <= p["address"] < at["ops_end"]
        data.append({**p, "address": f"0x{p['address']:x}", "status": "re-encoded" if inside else "trusted"})

    done = sum(f["bytes"] for f in functions if f["status"] != "trusted")
    assembly = len(text[1]) - done
    total = len(text[1]) + program_bytes
    require(done == len(code) and sum(f["bytes"] for f in functions) == len(text[1]), "the functions do not add up to the section")
    dead = sorted(set(nodes) - reach)
    return {
        "schema": SCHEMA,
        "payload_sha256": hashlib.sha256(image).hexdigest(),
        "code_sha256": report["code_sha256"],
        "sections": {
            ".text": {"bytes": len(text[1]), "proven_bytes": done if lean_checked else 0, "trusted_bytes": len(text[1]) - (done if lean_checked else 0)},
            ".rodata": {"bytes": len(ops[1]), "proven_bytes": 0, "trusted_bytes": len(ops[1]) - program_bytes, "program_code_bytes": program_bytes, "re_encoded_bytes": len(records)},
        },
        "executable": {
            "bytes": total,
            "proven_bytes": done if lean_checked else 0,
            "proven_and_reachable_bytes": sum(f["bytes"] for f in functions if f.get("reachable")) if lean_checked else 0,
            "trusted_bytes": len(text[1]) - (done if lean_checked else 0),
            "assembly_bytes": assembly,
            "program_bytes": program_bytes,
            "proven_permille": 1000 * done // total if lean_checked else 0,
        },
        "baifai_functions": {"total": len(nodes), "called_from_assembly": len(called), "called_by_program": len(taken), "reachable": len(reach), "never_called": dead},
        "assembly_functions": sum(f["status"] == "trusted" for f in functions),
        "program": {"sha256": hashlib.sha256(program).hexdigest(), "bytes": len(program), "code_bytes": program_bytes, "status": "compiled", "checked_functions": sorted(taken)},
        "self_reassembly_records": len(records) // 4,
        "functions": functions,
        "data": data,
    }


def digest(record: dict) -> str:
    return hashlib.sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()
