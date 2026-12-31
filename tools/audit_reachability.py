#!/usr/bin/env python3
"""List BAIFAI functions of the kernel that neither the supervisor nor the program at EL0 ever calls, directly or indirectly.

A theorem about a function protects the running system only if the image calls
that function. This is a source-level check: it reads `invoke` sites and `bf_`
references in hal/arm64/*.S, `@bf.name` in metal/*.bfc and `@name` calls in the .bfc modules. The program
calls the kernel's checked code for the functions that tools/checked_code.py
names, and has code of its own for the others. proof/coverage.py finds the same
from the bytes of the image.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "proof")]


def graph(files: list[str]) -> dict[str, set[str]]:
    """{function: the functions that its text names}"""
    calls: dict[str, set[str]] = {}
    for f in files:
        text = re.sub(r'"(?:\\.|[^"\\])*"|;.*', lambda m: '""' if m[0][0] == '"' else "", (ROOT / f).read_text())
        for part in re.split(r"(?m)^(?=[a-z])", text):
            if part.startswith("fn "):          # "fn name 3:" and "fn name(I I)->I": the name ends where its characters do
                calls[re.match(r"[A-Za-z0-9_]+", part[3:].lstrip())[0]] = set(re.findall(r"@([A-Za-z0-9_]+)", part))
    return calls


def reach(calls: dict[str, set[str]], start: set[str], stop: set[str] = frozenset()) -> set[str]:
    """What can be called from `start`; the functions in `stop` are found, but not what they call."""
    seen, todo = set(start), list(start)
    while todo:
        name = todo.pop()
        for callee in (set() if name in stop else calls[name] & calls.keys()) - seen:
            seen.add(callee)
            todo.append(callee)
    return seen


def audit() -> dict:
    import build
    import checked_code
    import el0_program
    import metal

    calls, checked = graph(build.MODULES), set(checked_code.names())
    asm = "".join(re.sub(r"//.*", "", f.read_text()) for f in (ROOT / "hal/arm64").glob("*.S"))
    direct = set(re.findall(r"\b(?:invoke\s+|bf_)([A-Za-z0-9_]+)", asm))
    direct = (direct | {n for s in metal.SOURCES for n in re.findall(r"@bf\.([A-Za-z0-9_]+)", (ROOT / s).read_text())}) & calls.keys()
    taken = reach(graph(el0_program.SOURCES), {"serve_init", "serve_line"}, checked) & checked
    seen = reach(calls, direct | taken)
    return {"functions": len(calls), "called_directly": len(direct), "called_by_program": len(taken), "reachable": len(seen), "never_called": sorted(calls.keys() - seen)}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
