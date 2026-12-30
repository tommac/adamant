#!/usr/bin/env python3
"""Check the WebAssembly port.

  check.py                       unit vectors and state digests, BAIFAI VM against wasm;
                                 audit log rules over HTTP, MCP and ACP in wasm;
                                 a privileged action without its check is refused (tests/authorization.py);
                                 the security and storage suites of the kernel (tests/security) against wasm;
                                 the finished page of build.py in headless Chrome, what it stores verified by
                                 tools/cow_format.py
  check.py --arm64 TREE          also replay recorded traffic of the emulated ARM64 build in TREE, compare both
                                 disks and let tools/cow_format.py verify them

TREE is a checkout with a finished build (tools/build.py and tools/disk.py) of
the same sources. Recording needs the `unicorn` package; run this script with
an interpreter that has it. Fuzz scenarios have no end and are recorded for 25 seconds of CPU time each. A recording is made again
only when its scenario, the recorder or the image has changed.
"""
from __future__ import annotations

import argparse
import ast
import base64
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

import build

WORK = build.OUT / "check"
SLICES = ["boot", "second", "says", "clear", "wrong", "owner", "snapx", "tail9", "fac", "acp", "admrw", "mcp2"] + [f"mcp1:{i}" for i in (0, 1, 2, 9)] + [
    f"{name}:{i}" for name, n in (("web", 5), ("admro", 3), ("seals", 4), ("drafts", 4), ("finds", 3), ("limited", 7), ("args", 3), ("walks", 3), ("power", 3)) for i in range(n)]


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


def disks(tree: Path, recs: list[Path]) -> None:
    """Every bank that either build wrote verifies and opens with the instance's keys, by the Python description of the format."""
    sys.path[:0] = [str(build.ROOT / "tools"), str(build.HERE / "tests")]
    import cow_format as cf
    from port import Disk
    images, banks = set(), 0
    for rec in recs:
        r = json.loads(rec.read_text())
        images.add(base64.b64decode(r["image"]).hex())
        keys = cf.derive_keys(base64.b64decode(r["root"]))
        port = Disk((WORK / "vol" / f"{rec.stem}.wasm.disk").read_bytes())
        for bank, arm in ((int(b), base64.b64decode(v)) for b, v in r["banks"].items()):
            both = arm, bytes(cf.read_bank(port, bank))
            a, b = (cf.check(v, bank, keys) for v in both)
            assert a["generation"] == b["generation"] and a["image_sha256"].hex() in images, f"{rec.stem}, bank {bank}"
            if bank < cf.BANK_SNAP0:
                assert cf.unseal(both[0], keys) == cf.unseal(both[1], keys), f"{rec.stem}, bank {bank}: other credentials"
            banks += 1
    want = json.loads((tree / "proof/build_record.json").read_text())["payload_sha256"]
    if images != {want}:
        raise SystemExit(f"the recorded machines call themselves {images}, the build record says {want}")
    print(f"tools/cow_format.py verified and opened {banks} banks of each build; the ARM64 volumes name the image of the build record, {want[:16]}…")


def recipe(tree: Path, name: str) -> str:
    """Digest of everything that a recording depends on; of scenarios.py that is what the scenario uses."""
    tests = build.HERE / "tests"
    text = (tests / "scenarios.py").read_text(encoding="utf-8")
    top = ast.parse(text).body
    names = lambda n: {x.id for x in ast.walk(n) if isinstance(x, ast.Name)}
    makes = lambda n: {n.name} if isinstance(n, (ast.FunctionDef, ast.ClassDef)) else names(n)
    kind = next(k.value.id for n in top if isinstance(n, ast.Assign) and names(n.targets[0]) == {"S"} for k in n.value.keywords if k.arg == name.partition(":")[0])
    used, last = {kind, "play"}, set()
    while used != last:
        last = set(used)
        used |= {x for n in top if makes(n) & last and "S" not in makes(n) for x in names(n)}
    parts = [name, *(ast.get_source_segment(text, n) for n in top if makes(n) & used and "S" not in makes(n))]
    parts += [build.sha(p) for p in (tests / "record_arm64.py", tests / "fields.py", tree / "tests/security/harness.py", tree / "tools/sim.py", tree / "tools/uc_cpu.py", tree / "target/adamant/BOOTAA64.DEV.EFI", tree / "target/adamant/BOOTAA64.EFI") if p.exists()]
    return hashlib.sha256("\0".join(parts).encode()).hexdigest()


def arm64(tree: Path, seeds: list[int], jobs: int, only: list[str] | None = None) -> None:
    text = WORK / "arm64_text.bfc"
    text.write_text(build.run([sys.executable, "-B", build.HERE / "sync_text.py", "--arm64-text"]) + "fn keeps_orders()->B:false\nfn uart_hello()->Bytes:b\"\"\nfn uart_live()->Bytes:b\"\"\nfn about_more(Bytes)->Bytes:b\"\"\n", encoding="utf-8")
    # The port keeps refusals and the mark of a service's write differently on purpose (ledger.bfc); everything else must match.
    swap = {"text": text, "ledger": build.HERE / "tests/ledger_arm64.bfc"}
    sources = [build.ROOT / f"{m}.bfc" for m in build.KERNEL] + [swap.get(m, build.HERE / f"{m}.bfc") for m in build.HAL if m not in ("tab", "site", "ui")]
    build.compile_module("arm64text", sources, WORK)
    todo = [n for n in SLICES + [f"fuzz:{s}" for s in seeds] if not only or n in only or n.partition(":")[0] in only]
    recs = [WORK / f"{n.replace(':', '-')}.json" for n in todo]
    (WORK / "vol").mkdir(exist_ok=True)
    for old in (WORK / "vol").iterdir():
        old.unlink()
    t0 = time.time()

    def record(x: tuple[str, Path]) -> bool:
        want, made = recipe(tree, x[0]), x[1].with_suffix(".recipe")
        if x[1].exists() and made.exists() and made.read_text() == want:
            return False
        made.unlink(missing_ok=True)
        build.run([sys.executable, "-B", build.HERE / "tests/record_arm64.py", tree, x[0], x[1], 25 if x[0].startswith("fuzz") else 300])
        made.write_text(want)
        return True

    with ThreadPoolExecutor(jobs) as pool:
        new = sum(pool.map(record, zip(todo, recs)))
    cut = [r.stem for r in recs if not json.loads(r.read_text())["done"]]
    print(f"{len(recs)} scenarios, {new} of them recorded in {time.time() - t0:.0f} s; stopped by the time limit: {', '.join(cut) or 'none'}")
    r = subprocess.run(["node", build.HERE / "tests/replay.mjs", WORK / "arm64text.wasm", WORK / "vol", *recs], text=True, capture_output=True)
    print((r.stdout + r.stderr)[-6000:].strip())
    if r.returncode:
        raise SystemExit("the port and the ARM64 build differ")
    disks(tree, recs)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--arm64", type=Path)
    ap.add_argument("--fuzz", type=int, nargs="*", default=[11, 12, 13, 14, 15, 16])
    ap.add_argument("--only", nargs="*", help="only these scenarios of the comparison")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--skip-units", action="store_true", help="only the comparison with ARM64")
    a = ap.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    if not a.skip_units:
        with ThreadPoolExecutor(1) as pool:
            refused = pool.submit(build.run, [sys.executable, "-B", build.HERE / "tests/authorization.py"])
            units()
            print(refused.result().strip())
        rules(a.jobs)
        page()
    if a.arm64:
        arm64(a.arm64.resolve(), a.fuzz, a.jobs, a.only)


if __name__ == "__main__":
    main()
