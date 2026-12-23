#!/usr/bin/env python3
"""Check the WebAssembly port.

  check.py                       unit vectors and state digests, BAIFAI VM against wasm;
                                 audit log rules over HTTP, MCP and ACP in wasm
  check.py --arm64 TREE          also replay recorded traffic of the emulated ARM64 build in TREE

TREE is a checkout with a finished build (tools/build.py and tools/disk.py) of
the same sources. Recording needs the `unicorn` package; run this script with
an interpreter that has it. Fuzz scenarios have no end and are recorded for 25 seconds each.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

import build

WORK = build.OUT / "check"
SLICES = [f"web:{i}" for i in range(5)] + [f"admro:{i}" for i in range(3)] + ["admrw", "mcp1:0", "mcp1:1", "mcp1:2", "mcp1:9", "mcp2", "fac", "acp", "tail9", "owner"] + [f"seals:{i}" for i in range(4)]


def units() -> None:
    sources = [build.ROOT / f"{m}.bfc" for m in build.KERNEL] + [build.HERE / f"{m}.bfc" for m in build.HAL]
    # `test` nodes use emit, which the wasm profile does not have; h_* functions are called directly there.
    build.compile_module("units", sources + [build.HERE / "tests/units.bfc"], WORK, unsupported_ok=True)
    host = os.environ.get("BAIFAI_BIN", build.BAIFAI / "target/release/baifai")
    text = (build.HERE / "tests/units.bfc").read_text(encoding="utf-8")
    digests = re.findall(r"^fn (h_\w+)\(\)", text, re.M)
    plain = [t for t in re.findall(r"^test (t_\w+)", text, re.M) if "h" + t[1:] not in digests]
    wasm = json.loads(build.run(["node", build.HERE / "tests/units.mjs", WORK / "units.wasm", *digests, *plain]))
    vm = json.loads(build.run([host, "--json", "run", WORK / "units.bf", "--allow-io", "--max-steps", 20_000_000_000, "--max-depth", 1_000_000]))
    bad = 0
    ran = {t["name"]: t for t in vm["tests"]}
    for name in plain + ["t" + d[1:] for d in digests]:
        t = ran[name]
        digest = bytes.fromhex(t["output"].removeprefix("0x")).decode() if t.get("output") else ""
        want = digest or "passed"
        got = wasm.get("h" + name[1:]) or wasm.get(name)
        ok = t["status"] == "passed" and got == want
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {name:12} vm {t['steps']:>12,} steps  {want[:24]}")
    if bad:
        raise SystemExit(f"{bad} unit tests differ")
    print("audit log", build.run(["node", build.HERE / "tests/audit.mjs", WORK / "units.wasm"]).strip())


def arm64(tree: Path, seeds: list[int], jobs: int) -> None:
    text = WORK / "arm64_text.bfc"
    text.write_text(build.run([sys.executable, "-B", build.HERE / "sync_text.py", "--arm64-text"]), encoding="utf-8")
    # The port keeps its audit log differently on purpose (ledger.bfc); everything else must match.
    swap = {"text": text, "ledger": build.HERE / "tests/ledger_arm64.bfc"}
    sources = [build.ROOT / f"{m}.bfc" for m in build.KERNEL] + [swap.get(m, build.HERE / f"{m}.bfc") for m in build.HAL if m != "site"]
    build.compile_module("arm64text", sources, WORK)
    todo = SLICES + [f"fuzz:{s}" for s in seeds]
    recs = [WORK / f"{n.replace(':', '-')}.json" for n in todo]
    t0 = time.time()
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(lambda x: build.run([sys.executable, "-B", build.HERE / "tests/record_arm64.py", tree, x[0], x[1], 25 if x[0].startswith("fuzz") else 90]), zip(todo, recs)))
    cut = [r.stem for r in recs if not json.loads(r.read_text())["done"]]
    print(f"recorded {len(recs)} scenarios in {time.time() - t0:.0f} s; stopped by the time limit: {', '.join(cut) or 'none'}")
    r = subprocess.run(["node", build.HERE / "tests/replay.mjs", WORK / "arm64text.wasm", *recs], text=True, capture_output=True)
    print((r.stdout + r.stderr)[-6000:].strip())
    if r.returncode:
        raise SystemExit("the port and the ARM64 build differ")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--arm64", type=Path)
    ap.add_argument("--fuzz", type=int, nargs="*", default=[11, 12, 13, 14, 15, 16])
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) - 4))
    ap.add_argument("--skip-units", action="store_true")
    a = ap.parse_args()
    if not a.skip_units:
        units()
    if a.arm64:
        arm64(a.arm64.resolve(), a.fuzz, a.jobs)


if __name__ == "__main__":
    main()
