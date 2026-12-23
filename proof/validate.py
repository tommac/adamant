"""Independent AArch64 machine-code decoder & translation validator for Adamant OS BAIFAI functions."""
from __future__ import annotations

import hashlib
from pathlib import Path
import re
import struct

MAX_FUNCTIONS = 256
MAX_BLOCK_INSTS = 256


def require(test: object, message: str) -> None:
    if not test:
        raise ValueError(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_functions(module: dict) -> tuple[dict, dict[str, str]]:
    require(
        set(module) <= {"ir_version", "name", "declarations", "aliases"}
        and type(module["ir_version"]) is int
        and module["ir_version"] == 2,
        "expected IR v2",
    )
    decls = module["declarations"]
    nodes = {fn["bind"]: fn for fn in decls}
    aliases = module.get("aliases", {})
    require(
        0 < len(nodes) == len(decls) <= MAX_FUNCTIONS
        and isinstance(aliases, dict)
        and not (nodes.keys() & aliases.keys()),
        "bad declaration or alias table",
    )
    symbols = {name: name for name in nodes}
    for alias, target in aliases.items():
        require(target.startswith("@") and target[1:] in nodes, "unknown alias target")
        symbols[alias] = target[1:]
    for name in symbols:
        require(name != "self" and re.fullmatch(r"[a-z][a-z0-9_]*", name) is not None, f"invalid symbol {name}")
    for name, fn in nodes.items():
        require(
            set(fn) == {"bind", "k", "eff", "in", "out", "body"}
            and fn["k"] == "fn"
            and fn["eff"] == []
            and fn["out"] == "i64"
            and len(fn["in"]) <= 4
            and fn["in"] == ["i64"] * len(fn["in"]),
            f"{name}: unsupported signature",
        )
    return nodes, symbols


def source_rows(fn: dict, nodes: dict, symbols: dict[str, str]) -> list[tuple]:
    require(set(fn["body"]) == {"b"}, "unsupported region")
    (block,) = fn["body"]["b"]
    require(
        set(block) == {"p", "i", "t"} and block["p"] == [] and len(block["i"]) <= MAX_BLOCK_INSTS,
        "expected one bounded straight-line block",
    )
    types = {f"${i}": "i64" for i in range(len(fn["in"]))}

    def operand(value: object) -> tuple[str, object]:
        if type(value) is bool:
            return "bool", int(value)
        if type(value) is int:
            require(-(1 << 63) <= value < (1 << 63), "out-of-range literal")
            return "i64", value % (1 << 64)
        require(isinstance(value, str) and value in types, f"unknown SSA operand {value!r}")
        return types[value], value

    rows: list[tuple] = []
    for i, (dst, op, *args) in enumerate(block["i"]):
        require(type(dst) is int and dst == i, "noncanonical destination")
        target = ""
        if op == "call":
            symbol, *args = args
            require(symbol.startswith("@") and symbol[1:] in symbols, "unknown call target")
            target = symbols[symbol[1:]]
        values = [operand(arg) for arg in args]
        kinds = [kind for kind, _ in values]
        terms = tuple(value for _, value in values)
        if op == "call":
            require(kinds == nodes[target]["in"], "bad arguments")
            terms = (target, *terms)
            result = "i64"
        elif op == "sel":
            require(len(kinds) == 3 and kinds[0] == "bool" and kinds[1] == kinds[2], "bad sel")
            result = kinds[1]
        elif op in ("eq", "ne"):
            require(len(kinds) == 2 and kinds[0] == kinds[1], "bad equality")
            result = "bool"
        else:
            require(kinds == ["i64", "i64"], "expected two i64 operands")
            if op in ("lt", "le", "gt", "ge"):
                result = "bool"
            else:
                require(
                    op in ("wadd", "wsub", "wmul", "bit_and", "bit_or", "bit_xor", "shl", "shr", "ushr"),
                    f"unsupported operation {op}",
                )
                result = "i64"
        types[f"%{i}"] = result
        rows.append((op, *terms))
    term, value = block["t"]
    kind, term_value = operand(value)
    require(term == "ret" and kind == "i64", "expected i64 return")
    return [*rows, ("ret", term_value)]


BINARY = {
    0x8A0A0129: "bit_and",
    0xAA0A0129: "bit_or",
    0xCA0A0129: "bit_xor",
    0x8B0A0129: "wadd",
    0xCB0A0129: "wsub",
    0x9B0A7D29: "wmul",
    0x9ACA2129: "shl",
    0x9ACA2929: "shr",
    0x9ACA2529: "ushr",
}
COMPARE = {
    0x9A9F17E9: "eq",
    0x9A9F07E9: "ne",
    0x9A9FA7E9: "lt",
    0x9A9FC7E9: "le",
    0x9A9FD7E9: "gt",
    0x9A9FB7E9: "ge",
}


class Decoder:
    def __init__(self, code: bytes, start: int, end: int, entries: dict[int, str]):
        self.code, self.pc, self.end = code, start, end
        self.entries = entries
        self.slots: dict[int, str] = {}
        self.frame = 0

    def peek(self) -> int:
        require(self.pc < self.end, "truncated function")
        return struct.unpack_from("<I", self.code, self.pc)[0]

    def take(self) -> int:
        word = self.peek()
        self.pc += 4
        return word

    def expect(self, value: int) -> None:
        require(self.peek() == value, f"byte {self.pc}: expected 0x{value:08x}, got 0x{self.peek():08x}")
        self.take()

    def store(self, reg: int, name: str) -> None:
        slot = 1 + len(self.slots)
        require(8 * slot < self.frame, "store outside frame")
        self.expect(0xF90003E0 | (slot << 10) | reg)
        self.slots[slot] = name

    def load(self, reg: int) -> object:
        word = self.take()
        if (word & 0xFFC003FF) == (0xF94003E0 | reg):
            slot = (word >> 10) & 4095
            require(slot in self.slots, "read of unwritten or reserved stack slot")
            return self.slots[slot]
        require((word & 0xFFE0001F) == (0xD2800000 | reg), f"expected materialization into x{reg}")
        value = (word >> 5) & 65535
        while (self.peek() & 0xFF80001F) == (0xF2800000 | reg):
            word = self.take()
            shift = ((word >> 21) & 3) * 16
            value = (value & ~(65535 << shift)) | (((word >> 5) & 65535) << shift)
        return value

    def operation(self) -> tuple:
        if (self.peek() >> 26) != 0b100101 and (self.peek() & 31) == 9:
            left, right = self.load(9), self.load(10)
            if self.peek() in BINARY:
                return BINARY[self.take()], left, right
            if self.peek() == 0xEB0A013F:
                self.take()
                require(self.peek() in COMPARE, "unrecognized signed comparison")
                return COMPARE[self.take()], left, right
            other = self.load(11)
            self.expect(0xF100013F)
            self.expect(0x9A8B1149)
            return "sel", left, right, other

        args = []
        while (self.peek() >> 26) != 0b100101:
            require(len(args) < 4, "too many native arguments")
            args.append(self.load(len(args)))
        delta = self.peek() & 0x3FFFFFF
        if delta & 0x2000000:
            delta -= 0x4000000
        target = self.pc + 4 * delta
        require(target in self.entries, "BL must target an exact function entry")
        self.take()
        self.expect(0xAA0003E9)
        return "call", self.entries[target], *args

    def check(self, argc: int, rows: list[tuple]) -> int:
        prologue = self.take()
        require((prologue & 0xFFC003FF) == 0xD10003FF, "expected SUB SP,SP,#imm12")
        self.frame = (prologue >> 10) & 4095
        require(self.frame > 0 and self.frame % 16 == 0, "bad frame alignment or size")
        self.expect(0xF90003FE)
        for i in range(argc):
            self.store(i, f"${i}")
        for i, expected in enumerate(rows[:-1]):
            actual = self.operation()
            require(actual == expected, f"row %{i}: {actual} != {expected}")
            self.store(9, f"%{i}")
        result = self.load(0)
        require(("ret", result) == rows[-1], "return value mismatch")
        self.expect(0xF94003FE)
        self.expect(0x910003FF | (self.frame << 10))
        self.expect(0xD65F03C0)
        require(self.pc == self.end, "unparsed trailing instructions")
        return self.frame


def validate(module: dict, code: bytes, offsets: dict[str, int]) -> dict:
    require(len(code) > 0 and len(code) % 4 == 0, "code must be a non-empty word stream")
    nodes, symbols = source_functions(module)
    require(set(offsets) == set(symbols), "offset table does not match module symbols")
    entries = {offsets[name]: name for name in nodes}
    require(len(entries) == len(nodes), "distinct functions share an entry offset")
    for alias, target in symbols.items():
        require(offsets[alias] == offsets[target], f"alias {alias} does not point at {target}")
    starts = sorted(entries)
    require(starts[0] == 0 and all(n % 4 == 0 and 0 <= n < len(code) for n in starts), "misaligned offset")

    frames: dict[str, int] = {}
    deps: dict[str, set[str]] = {}
    for start, end in zip(starts, starts[1:] + [len(code)]):
        name = entries[start]
        fn = nodes[name]
        rows = source_rows(fn, nodes, symbols)
        deps[name] = {row[1] for row in rows[:-1] if row[0] == "call"}
        frames[name] = Decoder(code, start, end, entries).check(len(fn["in"]), rows)

    depth: dict[str, int] = {}
    while len(depth) < len(nodes):
        ready = [name for name, targets in deps.items() if name not in depth and targets <= depth.keys()]
        require(bool(ready), "call cycle in validated code")
        for name in ready:
            depth[name] = frames[name] + max((depth[t] for t in deps[name]), default=0)

    return {
        "verified": True,
        "scope": "straight-line i64/bool AArch64 functions",
        "functions": len(nodes),
        "aliases": len(symbols) - len(nodes),
        "code_bytes": len(code),
        "words": len(code) // 4,
        "code_sha256": digest(code),
        "max_stack_bytes": max(depth.values()),
    }


def linked_text(elf: bytes, image: bytes, base: int = 0x1000) -> tuple[bytes, dict[str, int], int]:
    """Locate the BAIFAI function range using an unstripped ELF64 and match raw image bytes."""
    def section_bytes(s: tuple) -> bytes:
        pos, size = s[4:6]
        require(pos + size <= len(elf), "truncated ELF section")
        return elf[pos : pos + size]

    require(len(elf) >= 64, "truncated ELF header")
    hdr = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    require(
        hdr[0][:7] == b"\x7fELF\x02\x01\x01" and hdr[1:4] == (2, 183, 1) and hdr[11] == 64,
        "expected linked little-endian AArch64 ELF64",
    )
    off, count = hdr[6], hdr[12]
    require(count > 0 and off + count * 64 <= len(elf), "bad ELF section table")
    sections = list(struct.iter_unpack("<IIQQQQIIQQ", elf[off : off + count * 64]))
    code_sections, loaded = [], []
    for idx, section in enumerate(sections):
        kind, flags, address, _, size = section[1:6]
        if not (flags & 2 and size):
            continue
        require(kind == 1, "unexpected allocated ELF section")
        loaded.append((address - base, section_bytes(section)))
        if flags & 4:
            require(not (flags & 1), "writable executable text")
            code_sections.append(idx)
    require(len(code_sections) == 1, "expected one executable section")
    last = 0
    for start, data in sorted(loaded):
        end = start + len(data)
        require(
            last <= start and end <= len(image) and not any(image[last:start]) and image[start:end] == data,
            "ELF and raw image differ",
        )
        last = end
    require(last == len(image), "trailing raw image data")
    text_idx = code_sections[0]
    text = sections[text_idx]
    tables = [s for s in sections if s[1] == 2]
    require(len(tables) == 1, "expected one ELF symbol table")
    table = tables[0]
    require(
        table[9] == 24 and table[5] % 24 == 0 and table[6] < count and sections[table[6]][1] == 3,
        "bad symbol table",
    )
    strings = section_bytes(sections[table[6]])
    symbols, exports = {}, {}
    for pos, _, _, section, addr, _ in struct.iter_unpack("<IBBHQQ", section_bytes(table)):
        stop = strings.find(b"\0", pos)
        require(stop >= pos, "bad symbol name")
        name = strings[pos:stop].decode("ascii")
        if name.startswith("bf_") or name in ("kernel_begin", "kernel_end"):
            require(section == text_idx and name not in symbols, "invalid or duplicate text symbol")
            symbols[name] = addr
            if name.startswith("bf_"):
                exports[name[3:]] = addr
    require(bool(exports), "missing BAIFAI symbols")
    first = symbols.get("kernel_begin", min(exports.values()))
    end = symbols.get("kernel_end", text[3] + text[5])
    require(text[3] <= first < end <= text[3] + text[5] and first % 4 == 0, "invalid BAIFAI text range")
    return image[first - base : end - base], {name: addr - first for name, addr in exports.items()}, first


def guest_digest(binary: bytes, proof: dict) -> str:
    """Verify build-total appended certificates after the original guest payload."""
    guest = proof["guest"]
    require(
        proof["success"] is True
        and proof["total_proven"] is True
        and guest["success"] is True
        and guest["cross_checked"] is True
        and guest["partial"] is False
        and proof["program_id"] == guest["program_id"]
        and len(proof["verification"]) == guest["nodes"]
        and all(v["certificate"]["status"] == "proven" for v in proof["verification"]),
        "missing guest build or strict totality evidence",
    )
    size = guest["bf_bytes"]
    require(
        type(size) is int
        and 48 < size < len(binary)
        and binary[:12] == b"BAIFAI\0\x02\x06\0\0\0"
        and struct.unpack_from("<I", binary, 12)[0] == len(binary) - 48
        and hashlib.sha256(binary[48:]).digest() == binary[16:48],
        "bad total module header",
    )
    payload = binary[48:size]
    header = binary[:8] + struct.pack("<II", 0, len(payload)) + hashlib.sha256(payload).digest()
    recovered = digest(header + payload)
    require(recovered == guest["sha256"], "guest output digest mismatch")
    return recovered
