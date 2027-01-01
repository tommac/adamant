#!/usr/bin/env python3
"""Build twice from clean copies in different places and compare the images byte for byte.

  tools/check_reproducible.py                release builds; also compared with target/ if it holds a release build
  tools/check_reproducible.py --skip-lean    development builds, faster

The copies have other names, another time zone, language and file mode mask, and no earlier build output. An image that
depends on any of these, on a path or on the time differs here.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

import artifacts
import safe_run
import toolchain

ROOT = Path(__file__).resolve().parents[1]
IGNORE = shutil.ignore_patterns(".git", "target", "__pycache__", ".lake", "*.raw", ".DS_Store")
BUILD_TIMEOUT = 3 * 3600.0       # stops a hang: where every instruction of ARM64 is emulated, one build takes well over a quarter of an hour
VARIANTS = (
    ("first", {"TZ": "UTC", "LANG": "C", "SOURCE_DATE_EPOCH": "1"}, 0o022),
    ("a second place with a longer name", {"TZ": "Pacific/Auckland", "LANG": "de_DE.UTF-8", "PYTHONHASHSEED": "7"}, 0o077),
)


def build_copy(work: Path, variant: tuple[str, dict, int], skip_lean: bool) -> dict[str, str]:
    name, env, mask = variant
    tree = work / name
    shutil.copytree(ROOT, tree, ignore=IGNORE, symlinks=True)
    # The copy finds the host by its digest too; the sibling directories it would look in are not there.
    child_env = {**os.environ, **env, "BAIFAI_BIN": toolchain.find("baifai", unpinned=skip_lean).path}
    for script, *args in (("tools/build.py", *(["--skip-lean"] if skip_lean else [])), ("tools/disk.py",)):
        argv = [sys.executable, "-B", "-c", "import os,runpy,sys; os.umask(int(sys.argv.pop(1))); sys.argv.pop(0); runpy.run_path(sys.argv[0], run_name='__main__')",
                str(mask), str(tree / script), *args]
        r = safe_run.run(argv, cwd=tree, env=child_env, timeout=BUILD_TIMEOUT, text=True, merge_stderr=True)
        if r.returncode:
            raise RuntimeError(f"{script} failed in the copy {name!r}:\n{r.stdout[-3000:]}")
    return digests(tree / "target")


def digests(target: Path) -> dict[str, str]:
    efi, raw = artifacts.efi_path(target / "adamant")[0], artifacts.disk_path(target)[0]
    manifest = target / "adamant/build_manifest.json"
    return {"efi": toolchain.file_sha256(efi), "disk": toolchain.file_sha256(raw), "manifest": toolchain.file_sha256(manifest)}


def main() -> int:
    ap = argparse.ArgumentParser(description="Build twice in different places and compare.")
    ap.add_argument("--skip-lean", action="store_true")
    args = ap.parse_args()
    (ROOT / "target").mkdir(exist_ok=True)
    # Each build's proof of the kernel takes up to 13 GiB: on a machine with less than 32 GiB the two run one after the other.
    memory = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    with tempfile.TemporaryDirectory(prefix="reproduce-") as tmp, ThreadPoolExecutor(2 if memory >= 32 << 30 else 1) as pool:
        got = dict(zip((v[0] for v in VARIANTS), pool.map(lambda v: build_copy(Path(tmp), v, args.skip_lean), VARIANTS)))
    if not args.skip_lean:
        try:
            if artifacts.efi_path()[1] == artifacts.RELEASE:
                got["target"] = digests(ROOT / "target")
        except (artifacts.ArtifactError, OSError):
            pass  # nothing built here yet
    same = len({json.dumps(d, sort_keys=True) for d in got.values()}) == 1
    print(json.dumps({"reproducible": same, "builds": got}, indent=2))
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
