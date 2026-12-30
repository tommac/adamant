#!/usr/bin/env python3
"""Test harness: the image's program behind the interface of wasm/tests/port.py, so that the security suites of the kernel run against the machine code
that bare/ makes from the same sources. The program under test has bare/machine.bfc as it is; tests/bare/units.bfc adds messages that read and replace its state
and call one function by name. `native.py --dispatch UNITS FILE ...` writes the
functions of UNITS (without its tests) and the list of all functions that can be called."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
os.environ.setdefault("BARE_CPU", "hvf")
import machine  # noqa: E402
from machine import BLOCK, Arena, Disk  # noqa: E402

BLOCKS = [16384, 24576] + [32768 + 2048 * i for i in range(8)]
LOGS = [17920, 26112]
FLOOR = 16


class Kernel(Arena):
    """An arena whose supervisor also keeps a rollback floor. With `broken` the disk fails."""

    def __init__(self, image: bytes, disk: Disk, floor: bytes = bytes(40), **kw):
        self.floor, self.broken, self.floors = floor, False, 0
        super().__init__(image, disk, **kw)

    def call(self, op: int, a: list[int]) -> int | None:
        if self.broken and op in (7, 8, 9, 17):
            return -5
        if op == FLOOR:
            if not self.shown(a[0], a[1]) or a[1] != 40:
                return -14
            self.floor, self.floors = bytes(self.cpu.read(a[0], a[1])), self.floors + 1
            return 0
        return super().call(op, a)


def boot_message(up: int, wall: int, sha: bytes, root: bytes | None, floor: bytes, iid: bytes, disk: int = 1) -> bytes:
    return b"B" + struct.pack("<qq", up, wall) + os.urandom(48) + sha + (bytes([disk]) + root + floor if root else bytes(73)) + iid


class Rpc:
    """What rpc.mjs offers for the module, for the program at EL0."""

    def __init__(self, path: Path):
        self.image = Path(path).read_bytes()
        self.k: Kernel | None = None
        self.peer = 0

    def close(self) -> None:
        if self.k:
            self.k.cpu.close()

    def ensure(self) -> Kernel:
        if self.k is None:
            self.k = Kernel(self.image, Disk(blocks=1))
        return self.k

    def ask(self, message: bytes) -> bytes:
        k, n = self.ensure(), len(self.ensure().traps)
        out = k.ask(message)
        if len(k.traps) > n:
            raise RuntimeError(f"trap {k.traps[n:]} {k.log[-2:]} {k.where}")
        return out

    def __call__(self, op: str, *args):
        return getattr(self, "do_" + op)(*args)

    def do_boot(self, disk: bytes, seed: bytes, iid: str | bytes, now: str, nv: bytes) -> None:
        self.close()
        d = Disk(blocks=49152)
        if disk:
            at, banks = 52, []
            for n in struct.unpack_from("<11I", disk, 8):
                banks.append(disk[at:at + n])
                at += n
            for block, bank in zip(BLOCKS + LOGS[:1], banks):
                d.data[block * BLOCK:block * BLOCK + len(bank)] = bank
            d.data[LOGS[1] * BLOCK:LOGS[1] * BLOCK + len(banks[10])] = banks[10]
        self.k = Kernel(self.image, d, nv[32:] if nv else bytes(40))
        iid = iid.encode() if isinstance(iid, str) else iid
        self.uart = self.ask(boot_message(int(now), 0, hashlib.sha256(self.image).digest(), nv[:32] if nv else None, nv[32:], iid)).decode()

    def do_uart(self) -> str:
        return self.uart

    def do_ask(self, request: bytes, flags: int, now: str, fails: int):
        before, self.k.broken = self.ask(b"F"), bool(fails)
        out = self.ask(b"H" + bytes([flags & 1]) + struct.pack("<qI", int(now), self.peer) + request)
        self.k.broken = False
        return [out[64:], self.ask(b"F") != before]

    def do_load(self, state: bytes) -> None:
        self.ask(b"L" + state)

    def do_state(self) -> bytes:
        return self.ask(b"S")

    def do_disk(self) -> bytes:
        return self.ask(b"D")

    def named(self, name: str, args: tuple) -> bytes:
        m = b"C" + bytes([len(name)]) + name.encode()
        for a in args:
            a = a if isinstance(a, (bytes, bytearray)) else struct.pack("<Q", int(a) & (1 << 64) - 1)
            m += struct.pack("<I", len(a)) + a
        out = self.ask(m)
        if out == b"no such function":
            raise RuntimeError(f"no function {name} that can be called by name")
        return out

    def do_call(self, name: str, *args) -> str:
        return str(struct.unpack("<q", self.named(name, args))[0])

    def do_bytes(self, name: str, *args) -> bytes:
        return self.named(name, args)


def helpers(text: str) -> str:
    """The functions of units.bfc: a test in it ends at the next line that starts at the margin."""
    out, on = [], True
    for line in text.splitlines(keepends=True):
        if re.match(r"[a-z;]", line):
            on = not line.startswith("test ")
        out += [line] * on
    return "".join(out)


def dispatch(files: list[str]) -> str:
    """fn t_named: the function with name $0 on the arguments $1, for every function whose arguments and result are numbers or bytes."""
    seen, arms = set(), []
    get = {"I": "(@ld64 (@li_b $1 {i}) 0)", "B": "(!= (@at (@li_b $1 {i}) 0) 0)", "Bytes": "(@li_b $1 {i})"}
    put = {"I": "(@st64 {x})", "B": "(@st64 (if {x} 1 0))", "Bytes": "{x}"}
    for f in files:
        # `fn name 4:` is short for four numbers in and one out
        text = re.sub(r"^fn ([a-z_0-9]+) (\d+)(?=[ :])", lambda m: f"fn {m[1]}({' '.join('I' * int(m[2]))})->I", Path(f).read_text(encoding="utf-8"), flags=re.M)
        for m in re.finditer(r"^fn ([a-z_0-9]+)\(([^()]*)\)->(Bytes|I|B)\b( eff|)", text, re.M):
            args = m[2].split()
            if m[1] in seen or m[4] or not set(args) <= set(get):
                continue
            seen.add(m[1])
            call = " ".join([f"@{m[1]}", *(get[t].format(i=i) for i, t in enumerate(args))])
            arms.append(f'  ("{m[1]}" ' + put[m[3]].format(x=f"({call})") + ")")
    # One case for all would nest too deep.
    parts = [arms[i:i + 60] for i in range(0, len(arms), 60)]
    out = [f"fn t_named_{i}(S [Bytes])->Bytes:(case $0\n" + "\n".join(p) + f"\n  (_ {f'(@t_named_{i + 1} $0 $1)' if i + 1 < len(parts) else '(@s chr)'.replace('chr', chr(34) + 'no such function' + chr(34))}))" for i, p in enumerate(parts)]
    return "; Generated by tests/bare/native.py.\n" + "\n".join(reversed(out)) + "\n"


if __name__ == "__main__":
    if sys.argv[1:2] == ["--dispatch"]:
        sys.stdout.write(helpers(Path(sys.argv[2]).read_text(encoding="utf-8")) + dispatch(sys.argv[3:] + sys.argv[2:3]))
