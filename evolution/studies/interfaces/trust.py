"""How to trust a result: what tests alone notice, and what the whole path notices. Test harness only.

    ADAMANT_BUILD=DIR BAIFAI_BIN=... python trust.py FAULTS.json [--out FILE] [MODULE ...]

FAULTS.json holds modules with a requirement, a right implementation and faulty ones. An agent wrote them that knew nothing of the checks; every fault has a witness, an input
where the result is wrong. Four ways to decide whether a source is taken:

  tests    the requirement's own tests and the visible cases, run by BAIFAI's interpreter, without contracts
  cases    these and the hidden cases, the same way
  proof    adamant_code op check on the machine without the hidden cases: types, every function total, contracts proven, tests and visible cases
  path     the same with the hidden cases, which is what the machine does before it takes a result

A faulty source that is taken is a wrong result that somebody trusts. A right one that is refused is work lost. Nothing is said about faults of other kinds than those that
were planted, nor about a requirement that is wrong itself.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
sys.path[:0] = [str(ROOT / p) for p in ("tests/security", "tests/bare", "tests", "tools")]
BAIFAI = os.environ.get("BAIFAI_BIN") or "baifai"


def after(text: str, i: int) -> int:
    """Where the expression ends that begins at i"""
    while text[i] in " \n":
        i += 1
    if text[i] != "(":
        while text[i] not in " \n):":
            i += 1
        return i
    depth = 0
    while True:
        c = text[i]
        if c == '"':
            i += 1
            while text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif c == ";":
            i = text.index("\n", i)
        depth += (c == "(") - (c == ")")
        i += 1
        if depth == 0:
            return i


def bare(source: str) -> str:
    """The module without the contracts of its functions"""
    out, i = [], 0
    while (j := source.find("\nfn ", i)) >= 0:
        k = after(source, source.index("(", j))
        while source[k : k + 1] not in (":", ""):
            m = k
            while source[m] == " ":
                m += 1
            if source[m] in "?!" and source[m + 1] == " ":
                out.append(source[i:k])
                i = k = after(source, m + 1)
            else:
                k = after(source, m) if source[m] == "(" else m + 1
        out.append(source[i:k])
        i = k
    return "".join(out) + source[i:]


def told(v):
    """A value as adamant_code takes it"""
    return {"bytes": v["hex"]} if isinstance(v, dict) and "hex" in v else [told(x) for x in v] if isinstance(v, list) else v


def case(c: dict) -> dict:
    return {**c, "with": [told(v) for v in c["with"]], **({"gives": told(c["gives"])} if "gives" in c else {})}


def lit(v) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return '"' + "".join({'"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r", "\t": "\\t", "\0": "\\0"}.get(c, c) for c in v) + '"'
    if isinstance(v, dict):
        return f'b"{v["hex"]}"'
    kind = "S" if v and isinstance(v[0], str) else "Bytes" if v and isinstance(v[0], dict) else "I"
    return "(list " + " ".join([kind, *map(lit, v)]) + ")"


def passes(module: dict, source: str, cases: list[dict]) -> tuple[bool, str]:
    """Do its tests and these cases pass in the interpreter?"""
    checks = "".join(f"test case_{i}:(assert (== (@{c['call']} {' '.join(map(lit, c['with']))}) {lit(c['gives'])}))\n" for i, c in enumerate(cases) if "gives" in c)
    with tempfile.TemporaryDirectory() as d:
        src, bf = Path(d, "m.bfc"), Path(d, "m.bf")
        src.write_text(bare(source).rstrip("\n") + "\n" + checks)
        env = {**os.environ, "BAIFAI_MAX_MEMORY": "4096"}
        for cmd in ([BAIFAI, "--json", "self-build", "--cross-check", "--compiler", ROOT / "toolchain/rebuilt.bf", src, bf], [BAIFAI, "--json", "run", bf, "--max-steps", "200000000"]):
            p = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, timeout=300, env=env)
            if p.returncode and "tests" not in p.stdout:
                return False, f"{cmd[2]}: {(p.stdout or p.stderr)[:300]}"
    r = json.loads(p.stdout)
    bad = [t["name"] for t in r["tests"] if t["status"] != "passed"]
    return not bad and len(r["tests"]) > 0, ", ".join(bad)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("faults", type=Path)
    ap.add_argument("modules", nargs="*")
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    from test_code import Machine
    rows = []
    for m in json.loads(a.faults.read_text())["modules"]:
        if a.modules and m["module"] not in a.modules:
            continue
        need = {**{k: m[k] for k in ("module", "must", "open")}, **{k: [case(c) for c in m[k] if "\\u0000" not in json.dumps(c)] for k in ("cases", "hidden")}}
        left_out = sum("\\u0000" in json.dumps(c) for c in m["cases"] + m["hidden"])
        if left_out:
            print(f"{m['module']}: {left_out} case(s) with U+0000, which no string that the machine takes may hold, are left out there")
        for name, source, bad in [(m["module"], m["good"], None), *((b["id"], b["source"], b) for b in m["bad"])]:
            took, said = {}, {}
            for way, cases in (("tests", m["cases"]), ("cases", m["cases"] + m["hidden"])):
                at = time.monotonic()
                took[way], why = passes(m, source, cases)
                said[way] = {"why": why, "s": round(time.monotonic() - at, 2)}
            for way, asks in (("proof", {**need, "hidden": []}), ("path", need)):
                at, machine = time.monotonic(), Machine()
                r = machine.code("check", module=m["module"], code=asks, source=source)
                took[way] = r.get("passed") is True
                said[way] = {"why": "" if took[way] else json.dumps(r, ensure_ascii=False)[:600], "s": round(time.monotonic() - at, 2)}
            rows.append({"module": m["module"], "id": name, "faulty": bad is not None, "kind": bad and bad["kind"], "taken": took, "said": said})
            print(f"{name:22} {'faulty' if bad else 'right ':6} taken by: {', '.join(k for k, v in took.items() if v) or '-':20} {bad['kind'] if bad else ''}", flush=True)
    for way in ("tests", "proof", "cases", "path"):
        bad, good = [r for r in rows if r["faulty"]], [r for r in rows if not r["faulty"]]
        print(f"{way:6} takes {sum(r['taken'][way] for r in bad)} of {len(bad)} faulty and {sum(r['taken'][way] for r in good)} of {len(good)} right ones")
    if a.out:
        a.out.write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
