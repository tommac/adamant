"""tools/machine.py with the supervisor's call 18, which makes public keys and signatures (hal/arm64/program.S). Here the Python reference makes them."""
from __future__ import annotations

import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / p) for p in ("tools", "tests/security")]
import machine  # noqa: E402
from refcrypto import signed  # noqa: E402

SIGN = 18


class Arena(machine.Arena):
    signs = 0

    def call(self, op: int, a: list[int]) -> int | None:
        if op != SIGN:
            return super().call(op, a)
        if not self.shown(a[1], a[2]) or not self.inside(a[3], 72):
            return -14
        out = signed(a[0], bytes(self.cpu.read(a[1], a[2])))
        self.signs += 1
        self.cpu.write(a[3], out)
        return len(out)
