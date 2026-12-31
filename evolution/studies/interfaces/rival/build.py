#!/usr/bin/env python3
"""Builds the program and its tests: build.py [OUT]. rules.bfc has to pass the strict gate; everything else is assembled and its tests are run.

The same steps as build.sh, which built it for both rounds and whose digest stands in ../results/round1-frozen.txt and round2-frozen.txt; this repository has no shell scripts."""
from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TOOLS = Path(os.environ.get("RIVAL_TOOLS") or ROOT / "target/b220/target")
OUT = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "target/study/rival").resolve()
WORK = OUT / "build"


def step(*args: object) -> None:
    r = subprocess.run([str(a) for a in args], cwd=WORK, capture_output=True, text=True, env={**os.environ, "BAIFAI_MAX_MEMORY": "4096", "BAIFAI_COMPILER": str(TOOLS / "baifai/rebuilt.bf")})
    if r.returncode:
        sys.exit(r.stdout + r.stderr)


WORK.mkdir(parents=True, exist_ok=True)
for source in (*HERE.glob("*.bfc"), *HERE.glob("*.bfp")):
    shutil.copy(source, WORK)
baifai, native, runtime = TOOLS / "release/baifai", TOOLS / "dripstone/native", TOOLS / "dripstone/native_rt.bf"
step(baifai, "--json", "build-total", "rules.bfc", "rules.bf")
for name in ("sha.bfc", "text.bfp", "world.bfp", "judge.bfp", "rival.bfp"):
    module = f"{Path(name).stem}.bf"
    step(baifai, "--json", "assemble", name, module)
    step(baifai, "--json", "run", module, "--max-steps", 100000000, "--max-depth", 5000)
for made, more in (("rival", ()), ("rival-fault", ("--fault",))):
    step(native, *more, "--allow", "fs.read,fs.write,clock,net,proc", "rival.bf", runtime, f"{made}.new")
    (WORK / f"{made}.new").chmod(0o755)
    (WORK / f"{made}.new").replace(OUT / made)
print(OUT / "rival")
