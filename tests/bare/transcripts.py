#!/usr/bin/env python3
"""The transcripts of parley/check.bfc on the freestanding image: transcripts.py IMAGE [NAME ...]. Every session is an arena of its own, all on one disk, as
the hosted check has a process for each. A line is `session tool arguments|text that the answer has`, with ' for "."""
from __future__ import annotations

import json
import re
import sys
import time
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "tools"), str(Path(__file__).resolve().parent)]
from machine import Disk  # noqa: E402
from signer import Arena  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
TOGETHER = {"SHOP2": "SHOP1"}     # goes on where the other one ends


def scripts() -> dict[str, list[str]]:
    src = (ROOT / "parley/check.bfc").read_text(encoding="utf-8")
    found = {m[1]: m[2].replace('\\"', '"').replace("\\\\", "\\").split("\n") for m in re.finditer(r'^fn ([A-Z][A-Z0-9]*)\(\)->S:"(.*?)(?<!\\)"$', src, re.S | re.M)}
    found.pop("ALL")
    for later, first in TOGETHER.items():
        found[later] = found.pop(first) + found[later]
    return found


def flat(b: bytes) -> str:
    return b.decode("utf-8", "replace").replace("\\", "").replace('"', "'")


def quoted(s: str) -> str:
    return s.replace("'", '"')


def play(image: bytes, lines: list[str], size: int = 256 << 20) -> tuple[int, list[str], dict]:
    disk, sessions, seal, wrong, now = Disk(), {}, "", [], [1_800_000_000_000]
    steps = 0

    def tick() -> int:
        now[0] += 1
        return now[0]

    def start(env: dict[str, str]) -> Arena:
        return Arena(image, disk, size=size, clock=tick, env=env)
    for line in lines:
        if not line.strip():
            continue
        steps += 1
        who, rest = line[0], line[2:]
        if who == "-":
            now[0] += int(float(rest) * 1000)
            continue
        if "|" not in rest:
            sessions[who] = start({"new": {}, "seal": {"PARLEY_SEAL": seal}, "none": {"PARLEY_SEAL": ""},
                                   "torn": {"PARLEY_SEAL": seal[:-1] + ("1" if seal[-1:] == "0" else "0")}}[rest.strip()])
            continue
        ask, want = rest.split("|", 1)
        name, _, args = ask.partition(" ")
        text = quoted(args) if name == ">" else '{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"adamant_%s","arguments":%s}}' % (name, quoted(args) or "{}")
        got = sessions[who].ask(text.encode())
        f = flat(got)
        if m := re.search(r"cap_[0-9a-f]{32}_[0-9a-f]{32}[^']*", f):
            seal = m[0]
        no, w = want.startswith("!"), want.removeprefix("!").replace("\\", "")
        hit = w in f if w else not f
        try:
            whole = not got or isinstance(json.loads(got), dict)
        except ValueError:
            whole = False
        if hit == no or not whole:
            wrong.append(f"{line[:200]}\n   got {f[:500]}")
    return steps, wrong, {"traps": sum(len(s.traps) for s in sessions.values()), "alive": max(s.number(248) for s in sessions.values())}


def main() -> None:
    image, only = Path(sys.argv[1]).read_bytes(), sys.argv[2:]
    bad = 0
    for name, lines in scripts().items():
        if only and name not in only:
            continue
        t = time.time()
        steps, wrong, what = play(image, lines)
        bad += bool(wrong)
        print(f"{'FAIL' if wrong else 'ok  '} {name} {steps} steps, {time.time() - t:.0f} s, {what}", flush=True)
        for w in wrong[:4]:
            print("  ", w)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
