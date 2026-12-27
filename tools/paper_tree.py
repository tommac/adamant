"""The paper describes one release, and is checked against the tree of the commit it was written for, not against the
latest build. Version 3 describes release 1.2.0: COMMIT is the last commit whose build is the image of 1.2.0, and the
paper's own checks passed there. paper/ here has to be that commit's paper/, byte for byte. A new version of the paper
names the commit it describes in COMMIT, and that commit's checks of the paper have to pass.

verify_adamant_paper.py runs those checks in a copy of the commit's tree. A clone needs the commit: actions/checkout with
fetch-depth: 0.
"""
from __future__ import annotations

import io
from pathlib import Path
import tarfile

import safe_run

ROOT = Path(__file__).resolve().parents[1]
COMMIT = "5cd50b0a42bcbe2cb4dc57cf46ab504a54f3df2c"
RELEASE = "1.2.0"
DIR = "paper"
# What the commit's own checks of the paper are.
CHECKS = (("tools/claims.py", "--check"), ("verify_adamant_paper.py",))


class PaperError(RuntimeError):
    pass


def _git(root: Path, *args: str) -> bytes:
    # The archive of the whole tree is the largest answer: some tens of MB.
    r = safe_run.run(["git", "-C", str(root), *args], timeout=120, max_output=1 << 30)
    if r.returncode != 0:
        why = r.stderr.decode(errors="replace").strip()[:300]
        raise PaperError(f"git {args[0]}: {why}; the commit the paper describes has to be in this clone (fetch-depth: 0)")
    return r.stdout


def changed(root: Path = ROOT, commit: str = COMMIT) -> list[str]:
    """The files of paper/ that differ from those of the commit, new and untracked ones included."""
    _git(root, "cat-file", "-e", f"{commit}^{{commit}}")
    diff = _git(root, "diff", "--no-renames", "--name-only", "-z", commit, "--", DIR)
    new = _git(root, "ls-files", "--others", "--exclude-standard", "-z", "--", DIR)
    return sorted({p for p in (diff + new).decode().split("\0") if p})


def tree(to: Path, root: Path = ROOT, commit: str = COMMIT) -> None:
    """The files of the commit, written below `to`."""
    with tarfile.open(fileobj=io.BytesIO(_git(root, "archive", "--format=tar", commit))) as tar:
        tar.extractall(to, filter="data")
