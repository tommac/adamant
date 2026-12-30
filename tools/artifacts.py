"""Names and marks of what a build writes.

A release build writes BOOTAA64.EFI, a development build (no Lean, unlisted tools) BOOTAA64.DEV.EFI. The mark is in the
file itself as well, in header bytes no firmware reads, so renaming a development image does not make it a release.
"""
from __future__ import annotations

import os
from pathlib import Path
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "target/adamant"
TESTS = "tests"             # in a build directory: the same kernel with a program that has messages for the tests
RELEASE, DEVELOPMENT = "release", "development"
EFI_NAME = {RELEASE: "BOOTAA64.EFI", DEVELOPMENT: "BOOTAA64.DEV.EFI"}
DISK_NAME = {RELEASE: "adamant-os-arm64.raw", DEVELOPMENT: "adamant-os-arm64.dev.raw"}
MARK_AT = 0x28  # e_res2 of the DOS header: 20 reserved bytes
MARK = {RELEASE: bytes(20), DEVELOPMENT: b"ADAMANT-DEVELOPMENT\0"}


class ArtifactError(RuntimeError):
    pass


def kind_of(efi: bytes) -> str:
    """What the image says it is. Anything that is neither mark is refused."""
    if len(efi) < 0x40 or efi[:2] != b"MZ":
        raise ArtifactError("not an EFI image")
    for kind, mark in MARK.items():
        if efi[MARK_AT : MARK_AT + 20] == mark:
            return kind
    raise ArtifactError("the EFI header carries an unknown build mark")


def require_release(efi: bytes, what: str = "this image") -> None:
    if kind_of(efi) != RELEASE:
        raise ArtifactError(f"{what} is a development build (--skip-lean or --unpinned-tools) and cannot be released: run tools/build.py without them")


def _one(paths: dict[str, Path], how: str) -> tuple[Path, str]:
    found = [(p, kind) for kind, p in paths.items() if p.is_file()]
    if len(found) != 1:
        raise ArtifactError(f"{'both a release and a development' if found else 'no'} image in {next(iter(paths.values())).parent}: {how}")
    return found[0]


def efi_path(out: Path = OUT) -> tuple[Path, str]:
    """The one image in a build directory. Its mark must agree with its name."""
    path, kind = _one({k: out / n for k, n in EFI_NAME.items()}, "run tools/build.py")
    with path.open("rb") as f:
        if kind_of(f.read(0x40)) != kind:
            raise ArtifactError(f"{path.name} is not a {kind} build")
    return path, kind


def disk_path(target: Path = ROOT / "target") -> tuple[Path, str]:
    return _one({k: target / n for k, n in DISK_NAME.items()}, "run tools/build.py, then tools/disk.py")


def write_atomic(path: Path, data: bytes) -> None:
    """All of the bytes under the final name, or the old file."""
    fd, tmp = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp, 0o644)
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise
