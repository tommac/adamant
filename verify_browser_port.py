#!/usr/bin/env python3
"""Check the numbers of paper/browser_port against its recorded data. Standard library only, no network, about a second.

  1. The sources in paper/browser_port/measured are the ones that the experiment with planted faults measured.
  2. Its faults are the first ones of the seeded draw over all places in those sources. None was left out or added.
  3. The counts, the exact McNemar test and every generated number of the paper follow from the recorded result of each fault.

This does not repeat the comparison with ARM64 or the experiment. Both need the BAIFAI compiler, Node.js and an ARM64
emulator: see wasm/check.py and paper/browser_port/seeded_faults.py at commit 3a79cbb.
"""
import hashlib, json, random, re, runpy, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent / "paper/browser_port"
SWAP = {"==": "!=", "!=": "==", "<": "<=", "<=": "<", ">": ">=", ">=": ">", "&": "|", "|": "&"}
# A string or a comment (skipped), an operator after a parenthesis, or an integer that is not part of a name.
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|;[^\n]*|\((==|!=|<=|>=|<|>|&|\|) |(?<![\w$.%#@"-])(\d+)(?![\w."])')


def need(ok, problem):
    if not ok:
        raise SystemExit(f"FAILED: {problem}")


def places(name, text):
    """Every place where the experiment may plant a fault, in source order: (file, offset, old token, new token)."""
    first = re.search(r"^fn \w+", text, re.M).start()
    for m in TOKEN.finditer(text):
        line = text[text.rfind("\n", 0, m.start()) + 1:]
        if (m[1] or m[2]) and m.start() > first and not line.startswith("fn "):
            yield (name, m.start(1), m[1], SWAP[m[1]]) if m[1] else (name, m.start(2), m[2], str(int(m[2]) + 1))


def main():
    data = json.loads((HERE / "seeded_faults.json").read_text(encoding="utf-8"))
    every = []
    for name in ("hal", "http"):
        raw = (HERE / f"measured/{name}.bfc").read_bytes()
        need(hashlib.sha256(raw).hexdigest() == data["module_sources"][name], f"measured/{name}.bfc is not the source that was measured")
        every += places(name, raw.decode("utf-8"))
    need(len(every) == data["sites"], f"{len(every)} places, but {data['sites']} are recorded")
    print(f"ok: the measured sources have {len(every)} places for a fault")

    drawn = sorted(data["results"] + data["not_compiled"], key=lambda f: f["draw"])
    order = random.Random(data["seed"]).sample(every, len(every))
    need(len(drawn) == data["faults"] + data["did_not_compile"], "the number of faults is wrong")
    for n, f in enumerate(drawn):
        need((n, *order[n]) == (f["draw"], f["file"], f["at"], f["old"], f["new"]), f"fault {n} is not number {n} of the draw")
    print(f"ok: the {data['faults']} faults and the {data['did_not_compile']} that did not compile are the first {len(drawn)} of the draw with seed {data['seed']}")

    sys.argv = ["make_numbers.py", "--check"]
    runpy.run_path(str(HERE / "make_numbers.py"))   # stops this program if a number disagrees
    print("not checked here: the comparison with ARM64 and the experiment itself, which need the compiler and an emulator")


if __name__ == "__main__":
    main()
