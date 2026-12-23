"""Run Lean and read its answer strictly.

A proof file counts only if Lean exits with 0 and prints nothing but one `#print axioms` record per audited theorem, in
order, naming no axiom outside AXIOMS. `sorry`, `native_decide` and `bv_decide` each add an axiom, so the audit finds
them; the text check below also refuses the commands with which a file could print a record itself or skip the kernel.
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import safe_run  # noqa: E402

TOOLCHAIN = "leanprover/lean4:v4.37.1"
AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
TIMEOUT = 900.0

_MODIFIERS = r"(?:@\[[^\]\n]*\]\s*)*((?:(?:private|protected|noncomputable|unsafe)\s+)*)"
_THEOREM = re.compile(r"^[ \t]*" + _MODIFIERS + r"(?:theorem|lemma)\s+([^\s:(\[{]+)", re.M)
_AXIOM_DECL = re.compile(r"^[ \t]*" + _MODIFIERS + r"axiom\s", re.M)
_AUDIT_CMD = re.compile(r"^[ \t]*#print axioms\s+(\S+)", re.M)
_RECORD = re.compile(r"'([^\n]+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
_COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
_FORBIDDEN = re.compile(
    r"(?<![\w.'])(sorry|admit|native_decide|bv_decide|unsafe|implemented_by|extern|csimp|run_cmd|run_elab|run_tac|run_meta|elab|elab_rules"
    r"|macro|macro_rules|syntax|notation|initialize|builtin_initialize|simproc|dsimproc|opaque|partial|sorryAx|ofReduceBool|trustCompiler)(?![\w'])"
    r"|#(?!print axioms )[a-z_]+"
)
_OPTIONS = {"maxRecDepth", "maxHeartbeats", "autoImplicit"}


class ProofError(ValueError):
    pass


def require(ok: object, message: str) -> None:
    if not ok:
        raise ProofError(message)


def parse_axiom_audit(output: str) -> list[tuple[str, set[str]]]:
    """Parse Lean's `#print axioms` output. Anything that is not an audit record is an error."""
    records = [(name, {dep for dep in re.split(r"[\s,]+", deps or "") if dep}) for name, deps in _RECORD.findall(output)]
    leftover = _RECORD.sub("", output).strip()
    require(not leftover, "Lean printed something other than axiom-audit records:\n" + leftover[:2000])
    return records


def check_source(rel: str, text: str, *, imports: tuple[str, ...] = ("Std",), generated: bool = False) -> list[str]:
    """Static checks on a proof file. Returns the names it audits, in order. `generated` text may define its own tactic."""
    require("debug.skipKernelTC" not in text, f"{rel}: debug.skipKernelTC would bypass the Lean kernel")
    require(not _AXIOM_DECL.search(text), f"{rel}: declares an axiom")
    code = _COMMENT.sub(" ", text)
    if not generated:
        found = _FORBIDDEN.search(code)
        require(not found, f"{rel}: uses {found[0] if found else ''}, which is not allowed in a proof file")
    options = set(re.findall(r"\bset_option\s+(\S+)", code)) - _OPTIONS
    require(not options, f"{rel}: sets {', '.join(sorted(options))}")
    foreign = set(re.findall(r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", code, re.M)) - set(imports)
    require(not foreign, f"{rel}: imports {', '.join(sorted(foreign))}")
    audited = _AUDIT_CMD.findall(text)
    require(audited, f"{rel}: no `#print axioms` audit at all")
    require(len(set(audited)) == len(audited), f"{rel}: a theorem is audited twice")
    declared = _THEOREM.findall(code)
    unaudited = [name for mods, name in declared if "private" not in mods and name not in audited]
    require(generated or not unaudited, f"{rel}: public theorem(s) without `#print axioms`: {', '.join(unaudited[:8])}")
    unknown = set(audited) - {name for _, name in declared}
    require(not unknown, f"{rel}: audits {', '.join(sorted(unknown)[:8])}, which it does not state")
    return audited


def check_audit(rel: str, audited: list[str], output: str) -> int:
    records = parse_axiom_audit(output)
    require(len(records) == len(audited), f"{rel}: {len(audited)} `#print axioms` commands but {len(records)} audit records")
    for want, (name, deps) in zip(audited, records):
        require(name == want or name.endswith("." + want), f"{rel}: audit record for {name!r} where {want!r} was expected")
        extra = deps - AXIOMS
        require(not extra, f"{rel}: {name} depends on {', '.join(sorted(extra))}")
    return len(records)


def run(lean: str, args: list[str], *, cwd: Path, rel: str, search_path: str = "", timeout: float = TIMEOUT) -> str:
    """Lean's output for one file. `lean` is the program itself, found by digest, not the elan proxy."""
    env = {**os.environ, "LEAN_PATH": search_path}
    r = safe_run.run([lean, *args], cwd=cwd, env=env, timeout=timeout, max_output=32 << 20, text=True, merge_stderr=True)
    require(r.returncode == 0, f"{rel}: lean exited {r.returncode}:\n{r.stdout[-4000:]}")
    return r.stdout
