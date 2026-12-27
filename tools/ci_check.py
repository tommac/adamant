#!/usr/bin/env python3
"""What CI checks before it runs anything of a change, and what it needs before it can build.

  tools/ci_check.py sources CHANGE --reviewed TREE   pins, source languages, links and workflows of CHANGE
  tools/ci_check.py pins lean|image                  fail, naming every digest that this platform still lacks
  tools/ci_check.py fetch NAME FILE                  download one entry of ci_downloads, if its digest matches

For a pull request CI runs the copy of this file from the base branch, and TREE is the base branch as well: a change
cannot bring the digest, the path or the rule it is judged by. A change of a pin therefore fails here, and is merged by
somebody who has checked it. `sources` needs only the standard library.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
# Fixed here: the lock file of a change does not get to say which file its digest is about.
PINNED = {
    "baifai_guest_compiler": "toolchain/rebuilt.bf",
    "lean_proof_model": "proof/Arm64.lean",
    "boot_self_reassembler": "kernel/emitter.bfc",
}
PIN_KEYS = (*PINNED, "host_tools", "ci_downloads", "target_purity_policy")
OTHER_LANGUAGES = {".c", ".h", ".cc", ".cpp", ".cxx", ".hpp", ".m", ".mm", ".rs", ".go", ".zig", ".swift", ".a", ".o", ".so", ".dylib"}
TEST_ONLY = {"tests/hvf/hvrun.c"}  # drives the hypervisor on a Mac; the linker never sees it
NOT_SOURCES = {".git", "target"}
MAX_DOWNLOAD = 4 << 30
# What each job fetches. The image job needs the programs that build the image on linux-x86_64, and Unicorn for the suites.
DOWNLOADS = {"lean": ("lean",), "image": ("lean", "baifai", "llvm", "rust", "unicorn")}

ACTION = re.compile(r"[\w.-]+/[\w./-]+@[0-9a-f]{40}")
EXPRESSIONS = {"github.event.pull_request.base.sha || github.sha"}


def _files(tree: Path) -> list[Path]:
    out = []
    for folder, dirs, names in os.walk(tree):
        if Path(folder) == tree:
            dirs[:] = [d for d in dirs if d not in NOT_SOURCES]
        out += [Path(folder) / n for n in (*names, *(d for d in dirs if (Path(folder) / d).is_symlink()))]
    return sorted(out)


def workflow_problems(text: str) -> list[str]:
    """Rules for a workflow, read line by line. Forms of YAML that such a reading could misunderstand are refused."""
    problems: list[str] = []

    def need(ok: object, problem: str) -> None:
        if not ok:
            problems.append(problem)

    # A comment ends a line only where it cannot be part of a value. An expression counts even in a comment: a script expands it.
    code = ["" if re.match(r"\s*#", l) else re.sub(r"^(\s*(?:- )?uses: \S+)\s+#.*$", r"\1", l) for l in text.splitlines()]
    joined = "\n".join(code) + "\n"
    for number, line in enumerate(code, 1):
        run = re.match(r"\s*(?:- )?run: ", line)
        need(not re.match(r"\s*(?:- )?[\"'?{\[&*!<%]", line) and not re.search(r":\s+[|>&*!{][-+\w]*\s*$", line) and (run or "\\" not in line and "\t" not in line),
             f"line {number} is in a form this check does not read")
        need(not re.search(r"\b(?:curl|wget)\b", line), f"line {number} downloads something; use tools/ci_check.py fetch, which compares a digest")
        need("pip install" not in line or "--no-index" in line, f"line {number} installs packages without digests")
    need(re.search(r"^permissions:\n  contents: read\n(?=\S|\n|\Z)", joined, re.M), "the workflow does not limit its token to `contents: read`")
    need(len(re.findall(r"permissions", joined)) == 1, "a job sets permissions of its own")
    for word, why in {
        "pull_request_target": "runs with the rights of the base branch", "workflow_run": "runs with the rights of the base branch",
        "secrets": "a secret is within reach of a change", "write-all": "gives write access", "self-hosted": "runs a change on a machine that is kept",
        "continue-on-error": "hides a failure", "GITHUB_ENV": "sets the environment of later steps", "GITHUB_PATH": "changes which programs later steps run",
    }.items():
        need(word not in joined, f"`{word}`: {why}")
    for found in re.findall(r"\$\{\{(.*?)(?:\}\}|\Z)", text, re.S):
        need(found.strip() in EXPRESSIONS, f"the expression {found.strip()[:80]!r} is not on the list; in a script it would be executed")
    need(not re.search(r"run:.*\$\{\{", joined), "a script contains an expression")
    uses = re.findall(r"^\s*(?:- )?uses: (\S+)$", joined, re.M)
    need(uses and len(uses) == joined.count("uses"), "no `uses`, or one in a form this check does not read")
    for action in uses:
        need(ACTION.fullmatch(action), f"{action} is not named by a commit digest")
    need(sum(u.startswith("actions/checkout@") for u in uses) == joined.count("          persist-credentials: false\n"), "a checkout leaves the token in .git/config")
    for image in re.findall(r"\b(?:image|container): *(\S.*)", joined):
        need(re.fullmatch(r"\S+@sha256:[0-9a-f]{64}", image.strip()), f"container {image.strip()} is not named by a digest")
    runners = re.findall(r"runs-on:(.*)", joined)
    for name in runners:
        need(re.fullmatch(r"ubuntu-\d\d\.\d\d", name.strip()), f"runs-on: {name.strip()} changes over time")
    need(runners and len(runners) == len(re.findall(r"^    timeout-minutes: \d+$", joined, re.M)), "a job has no time limit")
    return problems


def source_problems(change: Path, reviewed: Path) -> list[str]:
    problems = []
    trusted = json.loads((reviewed / "toolchain/lock.json").read_text())
    try:
        lock = json.loads((change / "toolchain/lock.json").read_text())
    except (OSError, ValueError):
        return ["toolchain/lock.json is missing or is not JSON"]
    for key in PIN_KEYS:
        if lock.get(key) != trusted.get(key):
            problems.append(f"toolchain/lock.json changes `{key}`: whoever merges this has to check the new value")
    for key, rel in PINNED.items():
        path = change / rel
        if trusted[key]["path"] != rel:
            problems.append(f"{key} is {rel}, not {trusted[key]['path']}")
        elif path.is_symlink() or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != trusted[key]["sha256"]:
            problems.append(f"{rel} is not the reviewed file")
    for path in _files(change):
        rel = path.relative_to(change).as_posix()
        if path.is_symlink():
            problems.append(f"{rel} is a symbolic link")
        elif path.suffix.lower() in OTHER_LANGUAGES and rel not in TEST_ONLY:
            problems.append(f"{rel}: only BAIFAI and AArch64 assembly go into the image, and only {', '.join(TEST_ONLY)} may be anything else")
        elif rel.startswith(".github/") and path.suffix in (".yml", ".yaml"):
            problems += [f"{rel}: {p}" for p in workflow_problems(path.read_text())]
    return problems


def missing_pins(what: str) -> list[str]:
    sys.path.insert(0, str(ROOT / "tools"))
    import toolchain

    lock = toolchain.load_lock()
    here = lock["host_tools"].get(toolchain.host(), {})
    names = ("lean",) if what == "lean" else toolchain.TOOLS
    missing = [f"host_tools.{toolchain.host()}.{n}" for n in names if not here.get(n, {}).get("sha256")]
    return missing + [f"ci_downloads.{n}" for n in DOWNLOADS[what] if not (lock["ci_downloads"].get(n) or {}).get("sha256")]


def fetch(name: str, to: Path) -> None:
    entry = json.loads((ROOT / "toolchain/lock.json").read_text())["ci_downloads"][name]
    if not re.fullmatch(r"[0-9a-f]{64}", entry["sha256"] or "") or not entry["url"].startswith("https://"):
        raise RuntimeError(f"ci_downloads.{name} has no digest; nothing is downloaded")
    # The file is read in pieces, since LLVM's is 2 GB, and gets its name only once its digest is the one the lock names.
    digest, size, part = hashlib.sha256(), 0, to.with_name(to.name + ".part")
    try:
        with urllib.request.urlopen(entry["url"], timeout=60) as reply, open(part, "wb") as out:
            while block := reply.read(1 << 20):
                size += len(block)
                if size > MAX_DOWNLOAD:
                    raise RuntimeError(f"{entry['url']} is larger than {MAX_DOWNLOAD} bytes")
                digest.update(block)
                out.write(block)
        if digest.hexdigest() != entry["sha256"]:
            raise RuntimeError(f"{entry['url']} is not the file the lock names")
        part.rename(to)
    finally:
        part.unlink(missing_ok=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("sources")
    s.add_argument("change", type=Path)
    s.add_argument("--reviewed", type=Path, required=True)
    sub.add_parser("pins").add_argument("what", choices=["lean", "image"])
    f = sub.add_parser("fetch")
    f.add_argument("name")
    f.add_argument("file", type=Path)
    a = ap.parse_args()
    try:
        if a.cmd == "fetch":
            fetch(a.name, a.file)
            return 0
        problems = source_problems(a.change, a.reviewed) if a.cmd == "sources" else [
            f"toolchain/lock.json has no digest for {m}: nobody has reviewed it, so this job cannot run" for m in missing_pins(a.what)
        ]
    except (OSError, ValueError, KeyError, RuntimeError) as exc:
        problems = [str(exc)]
    for p in problems:
        print(f"::error::{p}" if os.environ.get("GITHUB_ACTIONS") else f"ci_check: {p}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
