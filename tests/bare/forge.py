#!/usr/bin/env python3
"""BAIFAI's assembler, linker and packagers (forge/) against clang, lld and the Python packagers.

  tests/bare/forge.py FORGE.img [ROUNDS]

  random    instructions with random operands, as many as ROUNDS asks for. Whatever the assembler writes clang must write too, bit for bit; it may refuse what
            clang takes, but never take what clang refuses. For the instructions the image uses it may refuse nothing that they need, which `sources` shows.
  wrong     sources with one fault each: the assembler has to name it.
"""
from __future__ import annotations

import collections
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools")]
import el0_program  # noqa: E402
import forge  # noqa: E402

RND = random.Random(int(os.environ.get("SEED", "19")))
CONDS = "eq ne cs hs cc lo mi pl vs vc hi ls ge lt gt le al".split()
SYS = sorted(set(re.findall(r'\("([a-z0-9_]+)" \(@e_s ', (ROOT / "forge/arm64.bfc").read_text())))


def number() -> int:
    k = RND.random()
    if k < 0.3:
        return RND.choice((0, 1, 2, 3, 4, 7, 8, 12, 15, 16, 24, 31, 32, 33, 48, 63, 64, 65, 255, 256, 257, 4095, 4096, 4097, 8192, 65535, 65536, 0xFFF000, 0xFFFFFF, 0x1000000, 1 << 31, (1 << 32) - 1, 1 << 32, (1 << 63) - 1))
    if k < 0.5:
        return -RND.choice((1, 2, 3, 4, 8, 16, 255, 256, 257, 512, 1024, 4095, 4096, 4097, 65536, 1 << 31, (1 << 31) + 1, 1 << 63))
    if k < 0.75:      # a run of ones, turned and repeated: what the constants of and, orr and eor are
        size = RND.choice((2, 4, 8, 16, 32, 64))
        run, turn = RND.randrange(1, size), RND.randrange(size)
        one = ((1 << run) - 1) << turn
        one = (one | one >> size) & (1 << size) - 1
        return sum(one << i for i in range(0, 64, size)) if RND.random() < 0.7 else one
    return RND.randrange(1 << RND.randrange(1, 64)) * RND.choice((1, 1, 1, 4, 8))


def reg(w: str | None = None, sp: float = 0.08) -> str:
    w = w or RND.choice("xxxw")
    k = RND.random()
    if k < sp:
        return "sp" if w == "x" else "wsp"
    return f"{w}zr" if k < sp + 0.06 else f"{w}{RND.randrange(31)}"


def imm() -> str:
    n = number()
    return f"#{n}" if RND.random() < 0.7 else f"#{'-' if n < 0 else ''}{abs(n):#x}"


def shift(kinds=("lsl", "lsr", "asr", "ror", "uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx")) -> str:
    return f", {RND.choice(kinds)} #{RND.choice((0, 1, 2, 3, 4, 5, 8, 12, 16, 31, 32, 48, 63, 64))}"


def memory(w: int) -> str:
    base, k = (reg("x", 0.2) if RND.random() < 0.97 else reg("w")), RND.random()
    step = RND.choice((1, w, w, 8))
    off = RND.choice((0, step, -step, RND.randrange(-600, 600), step * RND.randrange(0, 4200), step * RND.randrange(-80, 80)))
    if k < 0.1:
        return f"[{base}]"
    if k < 0.55:
        return f"[{base}, #{off}]"
    if k < 0.68:
        return f"[{base}, #{off}]!"
    if k < 0.8:
        return f"[{base}], #{off}"
    index = reg(None, 0.03)
    return f"[{base}, {index}]" if RND.random() < 0.4 else f"[{base}, {index}, {RND.choice(('lsl', 'uxtw', 'sxtw', 'sxtx', 'uxtb'))}{RND.choice(('', ' #0', ' #1', ' #2', ' #3', ' #4'))}]"


def same(n: int) -> list[str]:
    """n registers, nearly always of one size"""
    w = RND.choice("xxw")
    return [reg(w if RND.random() < 0.96 else None) for _ in range(n)]


def instruction() -> str:
    k = RND.randrange(24)
    if k < 4:
        op, r = RND.choice("add adds sub subs and orr eor ands bic bics".split()), same(3)
        last = imm() if RND.random() < 0.5 else r[2]
        return f"{op} {r[0]}, {r[1]}, {last}" + (shift() if RND.random() < 0.4 else "")
    if k < 6:
        op, r = RND.choice("cmp cmn tst mvn mov".split()), same(2)
        last = imm() if RND.random() < 0.5 else r[1]
        return f"{op} {r[0]}, {last}" + (shift() if RND.random() < 0.3 and op != "mov" else "")
    if k == 6:
        return f"{RND.choice(('movz', 'movk', 'movn'))} {reg()}, #{RND.choice((0, 1, 65535, 65536, RND.randrange(65536)))}" + (f", lsl #{RND.choice((0, 16, 32, 48, 8, 64))}" if RND.random() < 0.7 else "")
    if k == 7:
        r = same(3)
        return f"{RND.choice('lsl lsr asr ror'.split())} {r[0]}, {r[1]}, {imm() if RND.random() < 0.6 else r[2]}"
    if k == 8:
        r = same(2)
        return f"{RND.choice(('ubfx', 'bfi'))} {r[0]}, {r[1]}, #{RND.randrange(0, 66)}, #{RND.randrange(0, 66)}"
    if k == 9:
        r = same(4)
        op = RND.choice("adc adcs sbc sbcs mul udiv umulh madd msub".split())
        return f"{op} {', '.join(r[:4 if op in ('madd', 'msub') else 3])}"
    if k == 10:
        return RND.choice((f"umaddl {reg('x')}, {reg('w')}, {reg('w')}, {reg('x')}", f"uxtw {reg('x')}, {reg('w')}", f"rev {', '.join(same(2))}", f"rev16 {', '.join(same(2))}", f"fmov {reg('x')}, d{RND.randrange(33)}"))
    if k < 13:
        r, c = same(3), RND.choice(CONDS)
        op = RND.choice("csel csinc cset csetm cinc".split())
        return f"{op} {', '.join(r[:{'csel': 3, 'csinc': 3, 'cinc': 2}.get(op, 1)])}, {c}"
    if k == 13:
        r = same(2)
        return f"{RND.choice(('ccmp', 'ccmn'))} {r[0]}, {imm() if RND.random() < 0.5 else r[1]}, #{RND.randrange(0, 17)}, {RND.choice(CONDS)}"
    if k < 17:
        op = RND.choice("ldr str ldur stur ldtr sttr".split())
        w = RND.choice("xw")
        return f"{op} {reg(w)}, {memory(8 if w == 'x' else 4)}"
    if k < 19:
        op = RND.choice("ldrb strb ldurb ldtrb sttrb ldrh strh ldurh sturh ldrsh".split())
        return f"{op} {reg('x' if op == 'ldrsh' else 'w')}, {memory(1 if op.endswith('b') else 2)}"
    if k < 21:
        w = RND.choice("xwq")
        a, b = (f"q{RND.randrange(32)}" if w == "q" else reg(w) for _ in range(2))
        return f"{RND.choice(('ldp', 'stp'))} {a}, {b}, {memory({'x': 8, 'w': 4, 'q': 16}[w])}"
    if k == 21:
        s = RND.choice(SYS + ["s3_0_c12_c12_4", f"s3_{RND.randrange(8)}_c{RND.randrange(16)}_c{RND.randrange(17)}_{RND.randrange(9)}"])
        return RND.choice((f"mrs {reg('x')}, {s}", f"msr {s}, {reg('x')}", f"msr daifset, #{RND.randrange(17)}", f"msr daifclr, #{RND.randrange(17)}"))
    if k == 22:
        return RND.choice((f"{RND.choice(('svc', 'hvc', 'smc'))} #{RND.choice((0, 1, 65535, 65536))}", f"br {reg('x')}", f"blr {reg('x')}", f"dc civac, {reg('x')}", f"dc cvau, {reg('x')}", "ic iallu", "tlbi vmalle1",
                           "tlbi alle1", "dsb sy", "dsb nsh", "dmb sy", "isb", "eret", "wfe", "wfi", "yield", "nop", "ret"))
    return RND.choice((f"{RND.choice(('cbz', 'cbnz'))} {reg()}, .+{4 * RND.randrange(0, 200)}", f"b .+{4 * RND.randrange(0, 200)}"))


def clang(lines: list[str]) -> list[int | None]:
    """The word of each instruction, or None where clang takes it not"""
    tool = shutil.which("clang") or "clang"
    with tempfile.TemporaryDirectory() as tmp:
        src, obj, out = (Path(tmp) / n for n in ("a.S", "a.o", "a.bin"))

        def run(which: list[int]) -> subprocess.CompletedProcess:
            src.write_text("".join(f"{lines[i]}\n" for i in which))
            return subprocess.run([tool, "--target=aarch64-unknown-none-elf", "-march=armv8-a", "-ferror-limit=0", "-c", str(src), "-o", str(obj)], capture_output=True, text=True)
        good = list(range(len(lines)))
        bad = {int(m) - 1 for m in re.findall(r"a\.S:(\d+):\d+: error", run(good).stderr)}
        good = [i for i in good if i not in bad]
        if (r := run(good)).returncode:
            raise RuntimeError(r.stderr[:2000])
        data = obj.read_bytes()
        shoff, = struct.unpack_from("<Q", data, 0x28)
        for i in range(struct.unpack_from("<H", data, 0x3C)[0]):
            _, kind, flags, _, at, size = struct.unpack_from("<IIQQQQ", data, shoff + 64 * i)
            if kind == 1 and flags & 4 and size:
                code = data[at : at + size]
        assert len(code) == 4 * len(good)
        words: list[int | None] = [None] * len(lines)
        for n, i in enumerate(good):
            words[i], = struct.unpack_from("<I", code, 4 * n)
        return words


def randomly(tool: bytes, rounds: int) -> None:
    lines = sorted({instruction() for _ in range(rounds)}) if rounds else []
    lines = [line for line in lines if ".+" not in line]      # places are checked by the image, whose sources are full of them
    want = clang(lines)
    got = [None if w == "-1" else int(w) for w in forge.ask(tool, "words", {"a.S": "\n".join(lines).encode()})["words"].decode().split()]
    assert len(got) == len(lines), (len(got), len(lines))
    wrong = [(line, f"{g:08x}", "refused" if w is None else f"{w:08x}") for line, g, w in zip(lines, got, want) if g is not None and g != w]
    shown = collections.Counter()
    for w in wrong:
        shown[w[0].split()[0]] += 1
        if shown[w[0].split()[0]] <= 4:
            print("FAIL", *w)
    shy = collections.Counter(line.split()[0] for line, g, w in zip(lines, got, want) if g is None and w is not None)
    print(f"{len(lines)} instructions: {sum(g is not None for g in got)} written as clang writes them, {sum(w is None and g is None for g, w in zip(got, want))} refused by both, {sum(shy.values())} refused here only {dict(shy.most_common(8))}")
    if os.environ.get("SHY"):
        print(*[(line, f"{w:08x}") for line, g, w in zip(lines, got, want) if g is None and w is not None][:60], sep="\n")
    if wrong:
        raise SystemExit(f"{len(wrong)} instructions differ")


HEAD = '.section .text.boot,"ax"\n_start:\n'
WRONG = {
    "an unknown instruction": ("frob x0, x1\n", "a.S:3: frob: no such instruction"),
    "a register that doesn't exist": ("add x0, x1, x31\n", "a.S:3: add: no such instruction"),
    "registers of two sizes": ("add x0, w1, x2\n", "a.S:3: add"),
    "a constant that doesn't fit": ("add x0, x1, #4097\n", "a.S:3: add"),
    "a name nobody defines": ("bl nowhere\n", "a.S:3: bl: no such instruction"),
    "a name defined twice": ("a: nop\na: nop\n", "a.S:4: defined twice: a"),
    "a branch that is too far": ("tbz x0, #1, far\n.zero 40000\nfar: nop\n", "a.S:3: tbz: no such instruction"),
    "a byte that is no byte": (".byte 256\n", "a.S:3: a value doesn't fit"),
    "an address in 32 bits is not lost": ('.section .rodata.boot,"a"\n.byte _start\n', "a.S:4: a value doesn't fit"),
    "an unknown directive": (".frob 1\n", "a.S:3: unknown directive .frob"),
    "an unknown section": ('.section .data,"aw"\n', "a.S:3: the image has no section .data"),
    "a file that isn't there": ('#include "gone.S"\n', "a.S:3: no file gone.S"),
    "an error the source asks for": (".if 1 == 1\n.error \"too long\"\n.endif\n", "a.S:4: too long"),
    "macros without an end": (".macro m\nm\n.endm\nm\n", "too deep"),
    "code that isn't aligned": (".byte 1\nnop\n", "a.S:4: an instruction starts at a multiple of 4"),
    "something after the instruction": ("nop nop\n", "a.S:3: nop"),
}


def wrong(tool: bytes) -> None:
    for what, (text, why) in WRONG.items():
        try:
            forge.link(tool, {"a.S": (HEAD + text).encode()}, ("a.S",))
        except el0_program.ProgramError as exc:
            if why not in str(exc):
                raise SystemExit(f"{what}: {exc}, not {why!r}") from None
        else:
            raise SystemExit(f"{what}: not refused")
    print(f"{len(WRONG)} faults named")


if __name__ == "__main__":
    image = Path(sys.argv[1]).read_bytes()
    wrong(image)
    randomly(image, int(sys.argv[2]) if len(sys.argv) > 2 else 60000)
