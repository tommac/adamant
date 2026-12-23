"""Read a directory that is about to become a public web root.

The tree may have been written by someone else, and may change while it is read. Every component is opened relative to
the directory descriptor above it with O_NOFOLLOW, its type is taken from the open descriptor, and the bytes returned
are the bytes that were checked. Callers never open a path a second time.

Refused: symbolic links, hard links, devices, sockets, pipes, names a URL or the volume cannot carry, and trees beyond the
bounds. Hidden entries (.env, .git, .DS_Store ...) are left out and reported; `.well-known` at the top is published.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import errno
import os
from pathlib import Path
import stat

# The volume's own limits (tools/default_fs.py). A tree beyond them could not be installed.
MAX_FILES = 128
MAX_PATH = 124
MAX_FILE_BYTES = 0x3E0000
MAX_TOTAL_BYTES = 0x5E0000
MAX_DEPTH = 16
MAX_ENTRIES = 4096  # everything seen, hidden entries and directories included

_FORBIDDEN = set("\\?#\"%")
_RESERVED = ("/mcp", "/api")


class SiteError(ValueError):
    """The directory cannot be published as it is."""


@dataclass
class Site:
    files: dict[str, bytes] = field(default_factory=dict)  # "/assets/site.css" -> bytes, in path order
    hidden: list[str] = field(default_factory=list)


def is_hidden(parts: tuple[str, ...]) -> bool:
    return any(p.startswith(".") and not (i == 0 and p == ".well-known") for i, p in enumerate(parts))


def check_path(rel: str, max_path: int = MAX_PATH) -> None:
    """The same rule as validate_site_path in the kernel, so a refused name fails here and not on the machine."""
    size = len(rel.encode("utf-8", "surrogateescape"))
    if not 2 <= size <= max_path:
        raise SiteError(f"Site path {rel[:48]!r}... is {size} bytes; the limit is {max_path}")
    if any(not 33 <= ord(c) <= 126 or c in _FORBIDDEN for c in rel):
        raise SiteError(f"Site path {rel!r} has a character that a published path cannot contain")
    if not rel.startswith("/") or any(part in ("", ".", "..") or ".." in part for part in rel[1:].split("/")):
        raise SiteError(f"Site path {rel!r} is not a plain path")
    if any(rel == r or rel.startswith(r + "/") for r in _RESERVED) or rel.startswith(("/_a", "/_b")):
        raise SiteError(f"Site path {rel!r} is reserved for the control interfaces")


def _kind(mode: int) -> str:
    for test, name in (
        (stat.S_ISLNK, "a symbolic link"), (stat.S_ISFIFO, "a pipe"), (stat.S_ISSOCK, "a socket"),
        (stat.S_ISCHR, "a device"), (stat.S_ISBLK, "a device"),
    ):
        if test(mode):
            return name
    return "not a regular file"


def _refuse_special(rel: str, mode: int) -> None:
    if stat.S_ISLNK(mode):
        raise SiteError(f"Refusing to publish {rel}: it is a symbolic link, which may resolve outside the site directory")
    if not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
        raise SiteError(f"Refusing to publish {rel}: it is {_kind(mode)}")


def _open_at(dir_fd: int, name: str, rel: str) -> tuple[int, os.stat_result]:
    # The first look keeps a device or pipe from being opened at all; the second, on the descriptor, is the one that counts.
    before = os.stat(name, dir_fd=dir_fd, follow_symlinks=False)
    _refuse_special(rel, before.st_mode)
    try:
        fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC, dir_fd=dir_fd)
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.EMLINK):
            raise SiteError(f"Refusing to publish {rel}: it is a symbolic link, which may resolve outside the site directory") from None
        raise
    after = os.fstat(fd)
    if (after.st_dev, after.st_ino, stat.S_IFMT(after.st_mode)) != (before.st_dev, before.st_ino, stat.S_IFMT(before.st_mode)):
        os.close(fd)
        raise SiteError(f"{rel} was replaced while the site was read")
    return fd, after


def _read_file(fd: int, info: os.stat_result, rel: str, max_bytes: int) -> bytes:
    if info.st_nlink != 1:
        raise SiteError(f"Refusing to publish {rel}: it has {info.st_nlink} hard links, so it is also a file somewhere else")
    if info.st_size > max_bytes:
        raise SiteError(f"Site file {rel!r} is {info.st_size} bytes; the limit is {max_bytes}")
    data = bytearray()
    while block := os.read(fd, min(1 << 20, max_bytes + 1 - len(data))):
        data += block
        if len(data) > max_bytes:
            raise SiteError(f"Site file {rel!r} is larger than {max_bytes} bytes")
    end = os.fstat(fd)
    if len(data) != info.st_size or (end.st_size, end.st_mtime_ns) != (info.st_size, info.st_mtime_ns):
        raise SiteError(f"{rel} changed while it was read")
    return bytes(data)


def _open_root(directory: str | os.PathLike[str]) -> int:
    # The operator names this directory, so a link to it is followed. Nothing below it is.
    try:
        return os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    except (FileNotFoundError, NotADirectoryError):
        raise SiteError(f"Site directory does not exist: {directory}") from None


def read_site(
    directory: str | os.PathLike[str],
    *,
    max_files: int = MAX_FILES,
    max_file_bytes: int = MAX_FILE_BYTES,
    max_total_bytes: int = MAX_TOTAL_BYTES,
    max_path: int = MAX_PATH,
) -> Site:
    site = Site()
    seen = total = 0

    def walk(dir_fd: int, parts: tuple[str, ...]) -> None:
        nonlocal seen, total
        if len(parts) > MAX_DEPTH:
            raise SiteError(f"Site directory /{'/'.join(parts)} is more than {MAX_DEPTH} levels deep")
        names = []
        with os.scandir(dir_fd) as entries:
            for entry in entries:
                seen += 1
                if seen > MAX_ENTRIES:
                    raise SiteError(f"Site has more than {MAX_ENTRIES} entries")
                names.append(entry.name)
        for name in sorted(names):
            here = (*parts, name)
            rel = "/" + "/".join(here)
            if is_hidden(here):
                site.hidden.append(rel)
                continue
            fd, info = _open_at(dir_fd, name, rel)
            try:
                if stat.S_ISDIR(info.st_mode):
                    walk(fd, here)
                    continue
                check_path(rel, max_path)
                if len(site.files) >= max_files:
                    raise SiteError(f"Site has more than {max_files} files")
                data = _read_file(fd, info, rel, max_file_bytes)
                total += len(data)
                if total > max_total_bytes:
                    raise SiteError(f"Site is larger than {max_total_bytes} bytes")
                site.files[rel] = data
            finally:
                os.close(fd)

    root = _open_root(directory)
    try:
        walk(root, ())
    finally:
        os.close(root)
    site.files = dict(sorted(site.files.items()))
    return site


def read_one(directory: str | os.PathLike[str], rel: str, *, max_bytes: int = MAX_FILE_BYTES) -> bytes | None:
    """One file below `directory` under the same rules, or None when it is absent."""
    parts = rel.strip("/").split("/")
    fd = _open_root(directory)
    try:
        for i, name in enumerate(parts):
            here = "/" + "/".join(parts[: i + 1])
            if name in ("", ".", ".."):
                raise SiteError(f"{rel!r} is not a plain path")
            try:
                nxt, info = _open_at(fd, name, here)
            except FileNotFoundError:
                return None
            os.close(fd)
            fd = nxt
        if not stat.S_ISREG(info.st_mode):
            raise SiteError(f"{rel} is not a regular file")
        return _read_file(fd, info, rel, max_bytes)
    finally:
        os.close(fd)


def read_regular(path: str | os.PathLike[str], *, max_bytes: int) -> bytes:
    """A file named by the operator that must be a real file, not a link (release artifacts)."""
    path = Path(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise SiteError(f"{path.name} is {_kind(info.st_mode)}")
        if info.st_size > max_bytes:
            raise SiteError(f"{path.name} is larger than {max_bytes} bytes")
        data = bytearray()
        while block := os.read(fd, 1 << 20):
            data += block
            if len(data) > max_bytes:
                raise SiteError(f"{path.name} is larger than {max_bytes} bytes")
        return bytes(data)
    finally:
        os.close(fd)
