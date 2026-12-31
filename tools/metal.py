#!/usr/bin/env python3
"""The supervisor's own code (EL1) in BAIFAI: metal/*.bfc, made into one block of machine code that hal/arm64/boot.S includes.

  tools/metal.py --check    fail if metal/names.bfc differs from hal/arm64/state.inc, or if the sources break one of the rules below
  tools/metal.py --write    write metal/names.bfc

metal/target.bfc and metal/steps.bfc are laid on BAIFAI's native compiler (bare/merge.bfc), and the result runs like the other tools of the build, at EL0 with one message in and one answer
out. It gives the block, metal.img, and metal.S, in which the block and what it calls outside have their names.

Rules: only metal/raw.bfc works with plain addresses (raw.*). Every other module names a region and an offset, which the compiler or the running code holds against the
region's length. The firmware's own tables (fw.*) are read by metal/uefi.bfc and metal/mmu.bfc alone, and memory of EL0 (user.*) is touched where the program and the jobs are
served, after bf.prog_inside has judged the address. metal/checked.bfc declares the policy functions with as many arguments as they have. Nothing here proves the machine code: the tests run it.
"""
from __future__ import annotations

from pathlib import Path
import re
import struct
import sys

import el0_program as el0

ROOT = el0.ROOT
NAMES, CHECKED, RAW = "metal/names.bfc", "metal/checked.bfc", "metal/raw.bfc"
TARGET = ("metal/target.bfc", "metal/steps.bfc", NAMES)      # laid on the compiler, one behind the other
SOURCES = (RAW, NAMES, *(f"metal/{n}.bfc" for n in ("mmu", "nvme", "ena", "ip", "tcp", "imds", "exc", "program", "jobs", "cores", "uefi", "boot", "main")), CHECKED)
ONLY = {"raw.": (), "fw.": ("metal/mmu.bfc", "metal/uefi.bfc"), "user.": ("metal/exc.bfc", "metal/program.bfc", "metal/jobs.bfc")}      # who may use what metal/raw.bfc declares under such a name
FILES = ("metal.S", "metal.img")      # in a build directory


def numbers(root: Path = ROOT) -> dict[str, int]:
    """The numbers of state.inc"""
    known: dict[str, int] = {}
    for line in (root / "hal/arm64/state.inc").read_text().splitlines():
        if m := re.match(r"\s*\.equ\s+(\w+)\s*,\s*([^/]*)", line):
            known[m[1]] = eval(m[2].strip().replace("/", "//"), {"__builtins__": {}}, known)
    return known


def names(root: Path = ROOT) -> str:
    known = numbers(root)
    used = {n for s in {*SOURCES, *TARGET} - {NAMES} for n in re.findall(r"\(@([A-Z][A-Z0-9_]*)\)", (root / s).read_text())}
    if missing := sorted(used - set(known)):
        raise el0.ProgramError(f"not in state.inc: {', '.join(missing)}")
    return "; The numbers of hal/arm64/state.inc that are used here (tools/metal.py --write)\n" + "".join(f"fn {n}()->I:{known[n]:#x}\n" for n in sorted(used))


def _arguments(text: str) -> dict[str, int]:
    """{function: how many arguments}. `fn name 4:` is short for four numbers."""
    out = {m[1]: len(m[2].split()) for m in re.finditer(r"^fn ([\w.]+)\(([^()]*)\)", text, re.M)}
    return out | {m[1]: int(m[2]) for m in re.finditer(r"^fn ([\w.]+) (\d+)(?=[ :])", text, re.M)}


def wrong(modules: list[str], root: Path = ROOT) -> list[str]:
    """What breaks a rule. `modules` are the sources of the policy functions."""
    out = [] if (root / NAMES).read_text() == names(root) else [f"{NAMES} differs from hal/arm64/state.inc: tools/metal.py --write"]
    there = {p.relative_to(root).as_posix() for p in (root / "metal").glob("*.bfc")}
    out += [f"{s} is not in tools/metal.py" for s in sorted(there - {*TARGET, *SOURCES})]
    held = {n for n in _arguments((root / RAW).read_text()) if n.startswith(tuple(ONLY))} | set(re.findall(r"@(raw\.\w+)", (root / RAW).read_text()))
    for s in SOURCES:
        if s != RAW:
            out += [f"{s}:{i}: {n} belongs in {', '.join((RAW, *may))}" for i, line in enumerate((root / s).read_text().splitlines(), 1) for n in re.findall(r"@([\w.]+)", line.split(";")[0])
                    if n in held or n.startswith("raw.") for prefix, may in ONLY.items() if n.startswith(prefix) and s not in may]
    have: dict[str, int] = {}
    for m in modules:
        have |= _arguments((root / m).read_text())
    mine = {n[3:]: k for n, k in _arguments((root / CHECKED).read_text()).items() if n.startswith("bf.")}
    out += [f"{CHECKED}: bf.{n} has {k} arguments, the policy function has {have.get(n)}" for n, k in sorted(mine.items()) if have.get(n) != k]
    used = {n for s in SOURCES if s != CHECKED for n in re.findall(r"@bf\.(\w+)", (root / s).read_text())}
    return out + [f"{CHECKED}: bf.{n} is not used" for n in sorted(set(mine) - used)]


def source(root: Path = ROOT) -> bytes:
    return b"!bf2 metal\n" + b"".join((root / s).read_bytes() + b"\n" for s in SOURCES)


def overlay(root: Path = ROOT) -> bytes:
    return b"\n".join((root / s).read_bytes() for s in TARGET)


def backend(compile_, root: Path = ROOT) -> bytes:
    """The module of the compiler that TARGET makes"""
    read = lambda p: (root / p).read_bytes()  # noqa: E731
    text = el0.merge(read("toolchain/merge.img"), read("toolchain/native.bfc"), overlay(root))
    return compile_("metalc", text.replace(b"!bf2 native", b"!bf2 metalc", 1))


def make(compile_, root: Path = ROOT) -> dict[str, bytes]:
    """{metal.S, metal.img}"""
    tool = el0.native((root / "toolchain/native.img").read_bytes(), el0.TOOL_MAY, backend(compile_, root), el0.runtime(compile_, root))
    out = el0.ask(tool, compile_("metal", source(root)))
    n, = struct.unpack_from("<Q", out)
    return dict(zip(FILES, (out[8 + n:], out[8 : 8 + n])))


def main() -> int:
    if sys.argv[1:] == ["--write"]:
        (ROOT / NAMES).write_text(names())
        return 0
    if sys.argv[1:] != ["--check"]:
        print(__doc__, file=sys.stderr)
        return 2
    import build
    found = wrong(build.MODULES)
    print("\n".join(found), file=sys.stderr, end="\n" if found else "")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
