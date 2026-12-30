#!/usr/bin/env python3
"""Check the WebAssembly port.

  check.py                       unit vectors and state digests, BAIFAI VM against wasm;
                                 audit log rules over HTTP, MCP and ACP in wasm;
                                 a privileged action without its check is refused (tests/authorization.py);
                                 the security and storage suites of the kernel (tests/security) against wasm;
                                 the finished page of build.py in headless Chrome, what it stores verified by
                                 tools/cow_format.py

tests/bare/same.py compares the module with the program of the image, request by request.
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

import build

WORK = build.OUT / "check"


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
        print(f"{'ok  ' if ok else 'FAIL'} {name:12} vm {t['steps']:>13,} steps  {want[:24]}")
    if bad:
        raise SystemExit(f"{bad} unit tests differ")


def rules(jobs: int) -> None:
    print("audit log", build.run(["node", build.HERE / "tests/audit.mjs", WORK / "units.wasm"]).strip(), flush=True)
    print("former gaps", build.run(["node", build.HERE / "tests/gaps.mjs", WORK / "units.wasm"]).strip(), flush=True)
    if subprocess.run([sys.executable, "-B", build.HERE / "tests/security.py", WORK / "units.wasm", "-j", str(jobs)]).returncode:
        raise SystemExit("a security suite failed")


def page() -> None:
    """The page of build.py, which has to be newer than its sources."""
    index, saved = build.OUT / "index.html", WORK / "page.json"
    sources = [build.HERE / f"{m}.bfc" for m in build.HAL] + [build.ROOT / f"{m}.bfc" for m in build.KERNEL] + [build.HERE / "loader.html"]
    if not index.exists() or index.stat().st_mtime < max(p.stat().st_mtime for p in sources):
        raise SystemExit(f"{index} is missing or older than its sources: run wasm/build.py")
    print("page", build.run(["node", build.HERE / "tests/page.mjs", index, saved]).strip().splitlines()[-1])
    sys.path[:0] = [str(build.ROOT / "tools"), str(build.HERE / "tests")]
    import cow_format as cf
    from port import Disk
    r = {k: bytes.fromhex(v) for k, v in json.loads(saved.read_text()).items()}
    keys, disk = cf.derive_keys(r["nvram"][:32]), Disk(r["disk"])
    rings = [cf.check(v, b, keys) for b in (1, 2) if (v := bytes(cf.read_bank(disk, b)))[:8] == cf.MAGIC]
    assert rings and max(h["generation"] for h in rings) == int.from_bytes(r["nvram"][32:40], "little")
    newest = max(rings, key=lambda h: h["generation"])
    assert newest["mac"] == r["nvram"][40:]
    assert newest["image_sha256"] == r["image"] == bytes.fromhex(build.sha(build.OUT / "adamant.wasm"))
    print(f"tools/cow_format.py verified {len(rings)} rings that the browser stored; the newest names this module and has the stored floor")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=3)
    a = ap.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(1) as pool:
        refused = pool.submit(build.run, [sys.executable, "-B", build.HERE / "tests/authorization.py"])
        units()
        print(refused.result().strip())
    rules(a.jobs)
    page()


if __name__ == "__main__":
    main()
