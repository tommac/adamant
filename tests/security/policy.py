"""The kernel's own policy functions, evaluated from the module the image was linked from.

`target/adamant/adamant.bf2.json` holds every `.bfc` function as straight-line code over 64-bit integers. The tests ask it
what the authorization matrix says and compare that with what the machine does over each protocol, so a row that changes
in kernel/plan9_ns.bfc changes the test with it. What the rows ought to say is written down in the tests themselves.
"""
from __future__ import annotations

import json
import os
from pathlib import Path

MASK = (1 << 64) - 1


def _signed(x: int) -> int:
    x &= MASK
    return x - (1 << 64) if x >> 63 else x


_OPS = {
    "wadd": lambda a, b: _signed(a + b),
    "wsub": lambda a, b: _signed(a - b),
    "wmul": lambda a, b: _signed(a * b),
    "bit_and": lambda a, b: a & b,
    "bit_or": lambda a, b: a | b,
    "bit_xor": lambda a, b: a ^ b,
    "shl": lambda a, b: _signed((a & MASK) << (b & 63)),
    "ushr": lambda a, b: _signed((a & MASK) >> (b & 63)),
    "shr": lambda a, b: a >> (b & 63),
    "eq": lambda a, b: a == b,
    "ne": lambda a, b: a != b,
    "lt": lambda a, b: a < b,
    "le": lambda a, b: a <= b,
    "gt": lambda a, b: a > b,
    "ge": lambda a, b: a >= b,
    "sel": lambda c, a, b: a if c else b,
}


class Policy:
    def __init__(self, path: Path | None = None):
        path = path or Path(os.environ.get("ADAMANT_BUILD") or Path(__file__).resolve().parents[2] / "target/adamant") / "adamant.bf2.json"
        self.fns = {d["bind"]: d for d in json.loads(path.read_text())["declarations"] if d["k"] == "fn"}

    def __getattr__(self, name: str):
        if name.startswith("_") or name not in self.fns:
            raise AttributeError(name)
        return lambda *args: self.call(name, *args)

    def call(self, name: str, *args: int) -> int:
        fn = self.fns[name]
        if len(args) != len(fn["in"]):
            raise TypeError(f"{name} takes {len(fn['in'])} arguments")
        args = [_signed(a) for a in args]
        (block,) = fn["body"]["b"]
        ssa: list = []

        def val(x):
            if isinstance(x, str):
                return args[int(x[1:])] if x[0] == "$" else ssa[int(x[1:])]
            return x

        for n, op, *rest in block["i"]:
            if n != len(ssa):
                raise ValueError(f"{name}: value {n} out of order")
            if op == "call":
                ssa.append(self.call(rest[0][1:], *(val(x) for x in rest[1:])))
            else:
                ssa.append(_OPS[op](*(val(x) for x in rest)))
        kind, out = block["t"]
        if kind != "ret":
            raise ValueError(f"{name}: terminator {kind}")
        return val(out)
