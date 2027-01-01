#!/usr/bin/env python3
"""Run every tests/test_*.py, each in its own process, and name each test that was skipped.

  tests/run_units.py [--no-skips] [PATTERN...]     --no-skips: after a full build nothing has a reason to be skipped
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import safe_run  # noqa: E402


UNIT_TIMEOUT = 3 * 3600.0        # stops a hang: two of the files build the image or check a whole build, which takes hours where ARM64 is emulated


def run(path: Path) -> tuple[Path, bool, int, list[str], str]:
    r = safe_run.run([sys.executable, "-B", str(path), "-v"], cwd=ROOT, timeout=UNIT_TIMEOUT, text=True, merge_stderr=True)
    count = re.search(r"^Ran (\d+) tests? in", r.stdout, re.M)
    skipped = re.findall(r"^(?:(\w+ \(.*?\)).*?\.\.\. |setUpClass \((.*?)\) \.\.\. )skipped (.*)$", r.stdout, re.M)
    names = [f"{a or b}: {why}" for a, b, why in skipped]
    ran = int(count[1]) - sum(bool(a) for a, _, _ in skipped) if count else 0
    return path, r.returncode == 0 and count is not None, ran, names, r.stdout


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--no-skips", action="store_true")
    ap.add_argument("--without", action="append", default=[], help="leave out the files whose name contains this")
    ap.add_argument("pattern", nargs="*")
    a = ap.parse_args()
    files = [p for p in sorted((ROOT / "tests").glob("test_*.py")) if (not a.pattern or any(x in p.name for x in a.pattern)) and not any(x in p.name for x in a.without)]
    if not files:
        print("run_units: no test file matches", file=sys.stderr)
        return 1
    failed = skips = total = 0
    with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        for path, ok, ran, skipped, text in pool.map(run, files):
            if ok:
                print(f"ok   {path.name}: {ran} passed{f', {len(skipped)} skipped' if skipped else ''}")
                total += ran
            else:
                print(f"FAIL {path.name}\n{text[-6000:]}")
                failed += 1
            for s in skipped:
                print(f"     skipped {s}")
            skips += len(skipped)
    print(f"{total} passed, {skips} skipped, {failed} of {len(files)} files failed")
    return 1 if failed or not total or (a.no_skips and skips) else 0


if __name__ == "__main__":
    sys.exit(main())
