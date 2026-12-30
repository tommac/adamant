#!/usr/bin/env python3
"""Run the adversarial suites, every test in its own process and a few at a time.

  tests/security/run.py [-j N] [--backend hvf|unicorn] [--list] [--record] [pattern ...]

A pattern selects tests whose file::name contains it (c01, h09, test_storage). Exit status: 0 all passed,
1 a failure, 2 nothing matched. A skipped test names its reason and is counted, never hidden.
Tests run on the image for users. One that has to look into the program at EL0 can't do that there, and runs on the image for tests instead, which has the same
kernel and the same program with a few more messages (tools/el0_program.py). The report says which ran where.
A run without a pattern writes target/adamant/security_report.<backend>.json, which the release gate reads (tools/suite_records.py).
--record adds the tests of such a run to tests/required_tests.json, the list of tests that may not disappear.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import artifacts  # noqa: E402
import safe_run  # noqa: E402
import sim  # noqa: E402
import suite_records  # noqa: E402


def discover() -> list[tuple[str, str]]:
    return [tuple(name.split("::")) for name in suite_records.discover(ROOT)]


def child(module: str, name: str) -> int:
    sys.path.insert(0, str(HERE))
    from harness import Skip

    try:
        getattr(__import__(module), name)()
    except Skip as why:
        print(f"SKIP {why}")
        return 77
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("-j", type=int, default=max(2, min(4, (os.cpu_count() or 4) // 3)))
    ap.add_argument("--backend", choices=("hvf", "unicorn", "auto"), default=os.environ.get("ADAMANT_SIM", "auto"))
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--record", action="store_true", help="add the tests of this complete run to tests/required_tests.json")
    ap.add_argument("--child", nargs=2, help=argparse.SUPPRESS)
    ap.add_argument("patterns", nargs="*")
    args = ap.parse_args()
    if args.child:
        return child(*args.child)
    tests = [t for t in discover() if not args.patterns or any(p in "::".join(t) for p in args.patterns)]
    if args.list:
        print("\n".join("::".join(t) for t in tests))
        return 0
    if not tests:
        print("no test matches", file=sys.stderr)
        return 2
    if args.record and args.patterns:
        ap.error("--record needs a complete run")
    backend = sim.pick_backend(args.backend)
    env = {**os.environ, "ADAMANT_SIM": backend}
    on_tests = artifacts.OUT / artifacts.TESTS
    report_path = artifacts.OUT / suite_records.report_name("security", backend)
    record = not args.patterns and not os.environ.get("ADAMANT_BUILD")        # another build than the one to be released leaves no report
    if record:
        report_path.unlink(missing_ok=True)
        efi, for_tests = artifacts.efi_path()[0].read_bytes(), artifacts.efi_path(on_tests)[0].read_bytes()
        disk_sha = hashlib.sha256(artifacts.disk_path()[0].read_bytes()).hexdigest()

    def run(t: tuple[str, str]) -> tuple[tuple[str, str], int, str, float, bool]:
        start = time.monotonic()
        try:
            p = safe_run.run([sys.executable, "-B", __file__, "--child", *t], text=True, merge_stderr=True, env=env, timeout=args.timeout)
            looks_in = p.returncode == 77 and suite_records.NEEDS_MESSAGES in p.stdout and not os.environ.get("ADAMANT_BUILD") and on_tests.is_dir()
            if looks_in:
                p = safe_run.run([sys.executable, "-B", __file__, "--child", *t], text=True, merge_stderr=True, env={**env, "ADAMANT_BUILD": str(on_tests)}, timeout=args.timeout)
            return t, p.returncode, p.stdout, time.monotonic() - start, looks_in
        except safe_run.ChildError as exc:
            return t, 124, str(exc), time.monotonic() - start, False

    failed, skipped, looked = [], [], []
    results: dict[str, tuple[str, str]] = {}
    with ThreadPoolExecutor(args.j) as pool:
        for fut in as_completed([pool.submit(run, t) for t in tests]):
            (mod, name), rc, out, secs, looks_in = fut.result()
            looked += [f"{mod}::{name}"] * looks_in
            word = {0: "ok", 77: "skip"}.get(rc, "FAIL")
            print(f"{word:5}{secs:6.1f}s  {mod}::{name}" + (f"  ({out.strip().splitlines()[-1][5:]})" if rc == 77 else ""), flush=True)
            why = out.strip().splitlines()[-1][5:] if rc == 77 else ""
            results[f"{mod}::{name}"] = ({0: "passed", 77: "skipped"}.get(rc, "failed"), why)
            if rc == 77:
                skipped.append(name)
            elif rc:
                failed.append(name)
                print("      " + "\n      ".join(out.strip().splitlines()[-25:]), flush=True)
    print(f"{backend}: {len(tests) - len(failed) - len(skipped)} passed, {len(failed)} failed, {len(skipped)} skipped" + (f"; {len(looked)} of them on the image for tests" if looked else ""))
    if record:
        report = suite_records.make(ROOT, efi, for_tests, disk_sha, backend, results, looked)
        if artifacts.efi_path()[0].read_bytes() != efi or artifacts.efi_path(on_tests)[0].read_bytes() != for_tests:
            print("the image changed while the tests ran", file=sys.stderr)
            return 1
        artifacts.write_atomic(report_path, (json.dumps(report, indent=2) + "\n").encode())
        if args.record and not failed:
            print(f"added to {suite_records.REQUIRED}: {', '.join(suite_records.record(ROOT, results, backend)) or 'nothing new'}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
