#!/usr/bin/env python3
"""Test harness: the fast byte routines of bare/rt.bfc against the plain functions of wasm/lib.bfc that they stand for. One source is linked with them and
without them (`native --plain`), and both images get the same calls. A routine that no longer matches its function by content is not used by any program; that
is a failure as well, because the comparison would then say nothing about it. So every one of them has to stand in the linked test program.

    tuned.py TUNED.img PLAIN.img NATIVE RUNTIME.bf RUNTIME.bfc TUNED.bf"""
from __future__ import annotations

import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "tools"), str(Path(__file__).resolve().parent)]
os.environ.setdefault("BARE_CPU", "hvf" if sys.platform == "darwin" else "")
from machine import Arena, Disk  # noqa: E402

CASES, STEP = int(os.environ.get("BARE_CASES", "160000")), 2000


def names(native: str, program: str, runtime: str) -> set[str]:
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "names"
        subprocess.run([native, "--allow", "fs.read,fs.write", "--names", program, runtime, str(out)], check=False, capture_output=True)
        if not out.exists():
            subprocess.run([native, "--names", program, runtime, str(out)], check=True)
        return {line.split()[1] for line in out.read_text().splitlines() if line.strip()}


def main() -> None:
    fast, plain, native, runtime, source, program = sys.argv[1:7]
    # Functions with the same content are one function, which the list of names gives one of their names.
    text = dict(re.findall(r"^fn ([A-Za-z0-9_.]+)(\(.*(?:\n  .*)*)", Path(source).read_text(), re.M))
    tuned = [f for f in text if f.startswith("tuned.w_")] + ["tuned.sl"]
    used = {text[n] for n in names(native, program, runtime) if n in text}
    left = [f for f in tuned if text[f] not in used]
    if left:
        sys.exit(f"in no program, because wasm/lib.bfc says something else: {' '.join(left)}")
    a, b = (Arena(Path(p).read_bytes(), Disk(blocks=1)) for p in (fast, plain))
    size = 0
    for at in range(0, CASES, STEP):
        m = struct.pack("<qq", at, STEP)
        x, y = a.ask(m), b.ask(m)
        if a.traps or b.traps:
            sys.exit(f"cases from {at}: trap {a.traps} {b.traps} {a.log[-2:]} {b.log[-2:]}")
        if x != y:
            for i in range(at, at + STEP):
                m = struct.pack("<qq", i, 1)
                x, y = a.ask(m), b.ask(m)
                if x != y:
                    sys.exit(f"case {i} (kind {i % 16}):\n  fast  {x[:300]!r}\n  plain {y[:300]!r}")
            sys.exit(f"cases from {at}: different together, the same one by one")
        size += len(x)
    print(f"ok   {CASES} calls of {len(tuned)} fast routines give what the plain functions give, {size} bytes compared")


if __name__ == "__main__":
    main()
