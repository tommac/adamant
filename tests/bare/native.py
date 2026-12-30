#!/usr/bin/env python3
"""Test harness: the image's program behind the interface of wasm/tests/port.py, so that the security suites of the kernel run against the machine code
that bare/ makes from the same sources. The program under test has bare/machine.bfc as it is; tests/bare/units.bfc adds messages that read and replace its state
and call one function by name (tools/el0_program.py makes that program)."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import struct
import sys

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "tools"), str(Path(__file__).resolve().parent)]
os.environ.setdefault("BARE_CPU", "hvf")
import machine  # noqa: E402
from machine import BLOCK, Arena, Disk  # noqa: E402

BLOCKS = [16384, 24576] + [32768 + 2048 * i for i in range(8)]
LOGS = [17920, 26112]
FLOOR, SIGN = 16, 18


class Kernel(Arena):
    """An arena whose supervisor also keeps a rollback floor. With `broken` the disk fails."""

    def __init__(self, image: bytes, disk: Disk, floor: bytes = bytes(40), **kw):
        self.floor, self.broken, self.floors, self.signs = floor, False, 0, 0
        super().__init__(image, disk, **kw)

    def call(self, op: int, a: list[int]) -> int | None:
        if self.broken and op in (7, 8, 9, 17):
            return -5
        if op == FLOOR:
            if not self.shown(a[0], a[1]) or a[1] != 40:
                return -14
            self.floor, self.floors = bytes(self.cpu.read(a[0], a[1])), self.floors + 1
            return 0
        if op == SIGN:
            from cryptolib import signed
            if not self.shown(a[1], a[2]) or not self.inside(a[3], 72):
                return -14
            out = signed(a[0], bytes(self.cpu.read(a[1], a[2])))
            self.signs += 1
            self.cpu.write(a[3], out)
            return len(out)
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
