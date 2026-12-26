#!/usr/bin/env python3
"""List BAIFAI functions that the assembly runtime never calls, directly or indirectly.

A theorem about a function protects the running system only if the image calls
that function. This is a source-level check: it reads `invoke` sites and `bf_`
references in hal/arm64/*.S and `@name` calls in the .bfc modules.
"""
from __future__ import annotations

import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MODULE_DIRS = ("kernel", "crypto", "fs", "db", "net", "services")


def audit() -> dict:
    calls: dict[str, set[str]] = {}
    for d in MODULE_DIRS:
        for f in sorted((ROOT / d).rglob("*.bfc")):
            text = re.sub(r";.*", "", f.read_text())
            for part in re.split(r"(?m)^fn\s+", text)[1:]:
                # "fn name 3:" and "fn name(I I)->I": the name ends where its characters do.
                calls[re.match(r"[A-Za-z0-9_]+", part)[0]] = set(re.findall(r"@([A-Za-z0-9_]+)", part))
    asm = "".join(re.sub(r"//.*", "", f.read_text()) for f in (ROOT / "hal/arm64").glob("*.S"))
    direct = set(re.findall(r"\b(?:invoke\s+|bf_)([A-Za-z0-9_]+)", asm)) & calls.keys()
    seen, todo = set(direct), list(direct)
    while todo:
        for callee in calls[todo.pop()] & calls.keys() - seen:
            seen.add(callee)
            todo.append(callee)
    return {"functions": len(calls), "called_directly": len(direct), "reachable": len(seen), "never_called": sorted(calls.keys() - seen)}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
