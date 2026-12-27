"""Find the host tools by digest.

toolchain/lock.json lists, per platform, the exact programs that produced the reviewed image. A candidate is used because
its bytes match, never because of where it lies or what it says about itself. An unlisted tool needs `--unpinned-tools`,
and everything built with it is marked as a development build, which no release step accepts.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil

import safe_run

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "toolchain/lock.json"
TOOLS = ("baifai", "clang", "rust-lld", "rust-objcopy", "lean")
VERSION_ARGS = {"baifai": ["--version"], "clang": ["--version"], "rust-lld": ["-flavor", "gnu", "--version"], "rust-objcopy": ["--version"], "lean": ["--version"]}


class ToolchainError(RuntimeError):
    pass


@dataclass(frozen=True)
class Tool:
    name: str
    path: str
    sha256: str
    version: str
    pinned: bool
    libraries_sha256: str | None = None


def host() -> str:
    return f"{platform.system().lower()}-{platform.machine().lower()}"


def load_lock(path: Path = LOCK) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def file_sha256(path: str | os.PathLike[str]) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while block := f.read(1 << 20):
            h.update(block)
    return h.hexdigest()


def tree_sha256(root: Path, files: list[Path]) -> str:
    h = hashlib.sha256()
    for f in sorted(files, key=lambda p: p.relative_to(root).as_posix()):
        h.update(f"{file_sha256(f)}  {f.relative_to(root).as_posix()}\n".encode())
    return h.hexdigest()


def lean_libraries_sha256(lean: Path) -> str:
    """Lean's program is a 50 kB stub. The kernel is in the shared libraries, and `import Std` trusts the compiled modules."""
    lib = lean.resolve().parents[1] / "lib/lean"
    files = [p for p in lib.iterdir() if p.is_file() and re.search(r"\.(dylib|so)$", p.name)]
    for package in ("Init", "Std"):
        files += [p for p in lib.glob(f"{package}.*") if p.is_file() and p.suffix != ".ilean"]
        files += [p for p in (lib / package).rglob("*") if p.is_file() and p.suffix != ".ilean"]
    if not files:
        raise ToolchainError(f"no Lean libraries under {lib}")
    return tree_sha256(lib, files)


def candidates(name: str, toolchain: str = "") -> list[str]:
    """Where this tool may lie. BAIFAI_BIN, when set, is the only candidate: it was chosen by hand."""
    found: list[str | None] = []
    if name == "baifai":
        if os.environ.get("BAIFAI_BIN"):
            return [p for p in [os.environ["BAIFAI_BIN"]] if Path(p).is_file()]
        near = ROOT.parent / "baifai/target"
        found = [str(ROOT / "toolchain/baifai"), str(near / "release/baifai"), str(near / "os-aws/toolchain/baifai"), shutil.which("baifai")]
    elif name == "clang":
        if platform.system() == "Darwin" and Path("/usr/bin/xcrun").exists():
            # /usr/bin/clang only forwards to the selected developer tools; pin the program that does the work.
            r = safe_run.run(["/usr/bin/xcrun", "-f", "clang"], timeout=60, text=True)
            found.append(r.stdout.strip() if r.returncode == 0 else None)
        found.append(shutil.which("clang"))
    elif name == "lean":
        version = toolchain or load_lock()["lean_proof_model"]["toolchain"]
        home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
        found = [str(home / "toolchains" / version.replace("/", "--").replace(":", "---") / "bin/lean")]
    else:
        found = [shutil.which(name)]
        home = Path(os.environ.get("RUSTUP_HOME") or Path.home() / ".rustup")
        found += [str(p) for p in sorted((home / "toolchains").glob(f"*/lib/rustlib/*/bin/{name}"))]
    out: list[str] = []
    for path in found:
        if path and Path(path).is_file() and path not in out:
            out.append(path)
    return out


def version(name: str, path: str) -> str:
    r = safe_run.run([path, *VERSION_ARGS[name]], timeout=60, max_output=1 << 20, text=True)
    return (r.stdout.strip().splitlines() or [""])[0]


def find(name: str, *, unpinned: bool = False, lock: dict | None = None) -> Tool:
    lock = load_lock() if lock is None else lock
    pins = lock.get("host_tools", {}).get(host(), {}).get(name) or {}
    wanted = [d for d in pins.get("sha256", []) if re.fullmatch(r"[0-9a-f]{64}", d)]
    seen = []
    paths = candidates(name, lock.get("lean_proof_model", {}).get("toolchain", ""))
    for path in paths:
        digest = file_sha256(path)
        seen.append(f"{path} ({digest[:16]}...)")
        if digest not in wanted:
            continue
        libraries = lean_libraries_sha256(Path(path)) if name == "lean" else None
        if libraries and libraries != pins.get("libraries_sha256"):
            raise ToolchainError(f"{path}: the Lean libraries differ from toolchain/lock.json ({libraries[:16]}...)")
        return Tool(name, path, digest, str(pins["version"]), True, libraries)
    if unpinned and paths:
        path = paths[0]
        libraries = lean_libraries_sha256(Path(path)) if name == "lean" else None
        return Tool(name, path, file_sha256(path), version(name, path), False, libraries)
    listed = "none is listed for this platform" if not wanted else "expected " + " or ".join(f"{d[:16]}..." for d in wanted)
    raise ToolchainError(
        f"no {name} with a digest from toolchain/lock.json for {host()}: {listed}; found {'; '.join(seen) or 'nothing'}. "
        "Install the listed tool" + (" or point BAIFAI_BIN at it" if name == "baifai" else "")
        + ", or pass --unpinned-tools for a development build that cannot be released."
    )


def recheck(tools: list[Tool]) -> None:
    """The digests again, after the last use: a tool replaced in the middle of a build is caught here."""
    for t in tools:
        if file_sha256(t.path) != t.sha256:
            raise ToolchainError(f"{t.name} changed while it was in use")


def identity(tools: list[Tool]) -> dict:
    """For the build record: versions and digests, never a local path."""
    out = {}
    for t in tools:
        out[t.name] = {"version": t.version, "sha256": t.sha256, "pinned": t.pinned}
        if t.libraries_sha256:
            out[t.name]["libraries_sha256"] = t.libraries_sha256
    return out


def is_pinned(name: str, entry: object, lock: dict | None = None) -> bool:
    """Whether a recorded tool is one of the listed programs of any platform. The record's own `pinned` is not asked."""
    lock = load_lock() if lock is None else lock
    if not isinstance(entry, dict):
        return False
    for tools in lock.get("host_tools", {}).values():
        pins = tools.get(name) if isinstance(tools, dict) else None
        if pins and entry.get("sha256") in pins.get("sha256", []) and entry.get("version") == pins.get("version"):
            if entry.get("libraries_sha256") == pins.get("libraries_sha256"):
                return True
    return False


def keeps_no_proof_cache(entry: object, lock: dict | None = None) -> bool:
    """Whether a recorded BAIFAI is a listed program whose entry says it keeps no proof cache, so that its report states none."""
    lock = load_lock() if lock is None else lock
    if not is_pinned("baifai", entry, lock):
        return False
    for tools in lock.get("host_tools", {}).values():
        pins = tools.get("baifai") if isinstance(tools, dict) else None
        if pins and entry.get("sha256") in pins.get("sha256", []) and entry.get("version") == pins.get("version"):  # type: ignore[union-attr]
            return pins.get("proof_cache") == "none"
    return False


if __name__ == "__main__":
    # The entry for this machine, to be reviewed and copied into toolchain/lock.json by hand.
    entry = {}
    for tool in (find(n, unpinned=True) for n in TOOLS):
        entry[tool.name] = {"version": version(tool.name, tool.path), "sha256": [tool.sha256]}
        if tool.libraries_sha256:
            entry[tool.name]["libraries_sha256"] = tool.libraries_sha256
    print(json.dumps({host(): entry}, indent=2))
