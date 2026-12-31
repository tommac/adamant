#!/usr/bin/env python3
"""Public statements about what is proven come from proof/build_record.json, which the build writes and compares.

  tools/claims.py --check    fail if a document states another number, or more than the record supports
  tools/claims.py --write    put the numbers of the record into the documents

The paper describes one release, and paper/build_numbers.tex holds the numbers of that release's build. Both are checked
against the commit the paper describes (tools/paper_tree.py, verify_adamant_paper.py), so neither command changes them; the
paper's text is still read for claims no build supports. A new version of the paper takes its numbers with tex().

In Markdown a number stands between marks, `<!--n functions-->123<!--/n-->`, and one paragraph with the coverage between
`<!--coverage-->` and `<!--/coverage-->`. A count of functions, theorems, instruction words or tests outside such marks
fails the check, and so do phrases that claim a proof of the whole system.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
RECORD = "proof/build_record.json"
PAPER = "paper/adamant_whitepaper.tex"
NUMBERS = "paper/build_numbers.tex"
DOCS = ("README.md", "TLDR.md", "llms-install.md", "docs/*.md", "cloud/aws/marketplace/*.md")
OTHERS = ("server.json", "glama.json", "cloud/aws/marketplace/*.json", "cloud/aws/marketplace/*.yaml", "cloud/aws/marketplace/*.py", PAPER)

_NUMBER = re.compile(r"<!--n ([a-z_]+)-->(.*?)<!--/n-->", re.S)
_COVERAGE = re.compile(r"<!--coverage-->\n(.*?)<!--/coverage-->", re.S)
_N = r"(?<![\w.{~-])(?<!Lean )(?<!TLS )(?<!Python )\d+(?:(?:,|\{,\})\d{3})*[`*$]*\s+"
_WORDS = r"(?:(?!\S*[.:;]\s)[\w`().*/~-]+\s+){0,4}?"
_COUNTS = [
    re.compile(rf"{_N}{_WORDS}theorems?\b"),
    re.compile(rf"{_N}{_WORDS}(?:[\w-]+-)?(?:BAIFAI|bfc|proven|small|policy)[\w`* -]*\s+functions\b"),
    re.compile(rf"{_N}(?:AArch64|kernel machine|instruction)\s+words\b"),
    re.compile(rf"{_N}BAIFAI\s+(?:\w+\s+)?tests?\b"),
    re.compile(rf"{_N}`?\.bfc`?\s+modules\b"),
]
_WHOLE = r"(?:operating system|OS|kernel|system|image|server|code ?base)"
_OVERCLAIMS = [
    re.compile(p, re.I)
    for p in (
        rf"\b(?:fully|completely|entirely|100\s?%)\s+(?:formally\s+)?(?:verified|proven|proved)\b",
        rf"\bformally\s+verified\s+(?:[\w-]+\s+){{0,3}}{_WHOLE}\b",
        rf"\b(?:entire|whole)\s+{_WHOLE}\s+(?:is|has been|was)\s+(?:formally\s+)?(?:verified|proven|proved)\b",
        r"\b(?:every|each|all)\s+(?:executable\s+)?(?:instructions?|bytes?)\s+(?:\w+\s+){0,3}(?:is|are)\s+(?:verified|proven|proved)\b",
        r"\bprovably\s+secure\b|\bunhackable\b|\bbug-?free\b",
        r"\b100\s?%\s+(?:pure\s+)?BAIFAI\b",  # most of the code is handwritten assembly
    )
]
_NEGATED = re.compile(r"\b(?:not|no|never|neither|cannot)\b[^.;:]{0,40}\Z", re.I)


class ClaimError(ValueError):
    pass


def load(root: Path = ROOT) -> dict:
    return json.loads((root / RECORD).read_text())


def values(r: dict) -> dict[str, str]:
    """Every number a document may quote, as text."""
    numbers = {
        "functions": r["functions"],
        "functions_called": r["functions_called_from_assembly"],
        "functions_called_by_program": r["functions_called_by_program"],
        "functions_reachable": r["functions_reachable"],
        "functions_never_called": len(r["functions_never_called"]),
        "policy_functions": r["policy_functions"],
        "modules": r["modules"],
        "assembly_files": r["assembly_files"],
        "words": r["instruction_words"],
        "max_stack_bytes": r["max_stack_bytes"],
        "theorems_machine_code": r["theorems_machine_code"],
        "model_lemmas": r["theorems_machine_code"] - r["functions"] - 1,  # the rest: one theorem for each function, and the linked program
        "theorems_policy": r["theorems_os_invariants"],
        "theorems_bridge": r["theorems_bridge"],
        "theorems_total": r["theorems_machine_code"] + r["theorems_os_invariants"] + r["theorems_bridge"],
        "tests": r["baifai_tests"],
        "efi_bytes": r["efi_bytes"],
        "code_bytes": r["executable_bytes_proven"],
        "executable_bytes": r["executable_bytes"],
        "trusted_bytes": r["executable_bytes_trusted"],
        "program_bytes": r["executable_bytes_program"],
        "supervisor_bytes": r["executable_bytes_supervisor"],
        "assembly_bytes": r["executable_bytes_assembly"],
    }
    out = {k: f"{v:,}" for k, v in numbers.items()}
    out["proven_percent"] = f"{r['executable_permille_proven'] / 10:.1f}%"
    return out


def coverage_text(r: dict) -> str:
    v = values(r)
    return (
        f"Of the {v['executable_bytes']} executable bytes in the image, {v['code_bytes']} ({v['proven_percent']}) are BAIFAI functions whose machine code "
        f"Lean has checked against their source. Another {v['program_bytes']} bytes are the program that runs without rights at EL0: storage, credentials, tasks, "
        f"services, HTTP and MCP, written in BAIFAI and compiled by BAIFAI's native compiler. Its machine code is tested, not proven. It calls "
        f"{v['functions_called_by_program']} of the checked functions instead of having copies of its own. {v['supervisor_bytes']} bytes are the supervisor's drivers for disk and network "
        f"card, its ARP, IP and TCP, its clock and its main loop, written in BAIFAI too and compiled by the same compiler; they are tested, not proven. The last {v['assembly_bytes']} bytes are "
        f"handwritten assembly: start-up, exceptions, page tables, TLS with its cryptography, and what runs the program and the jobs. They are tested, not proven. All of these together can reach "
        f"{v['functions_reachable']} of the {v['functions']} functions. A theorem about a function says nothing about the code "
        f"that calls it. The build writes these numbers to `{RECORD}`; `tools/release_gate.py` recomputes them.\n"
    )


def _tex_number(text: str) -> str:
    return text.replace(",", "{,}").replace("%", r"\%")


_UNITS = "Zero One Two Three Four Five Six Seven Eight Nine Ten Eleven Twelve Thirteen Fourteen Fifteen Sixteen Seventeen Eighteen Nineteen Twenty".split()
TEX = {
    "Functions": "functions", "Called": "functions_called", "Reachable": "functions_reachable", "NeverCalled": "functions_never_called",
    "PolicyFunctions": "policy_functions", "Modules": "modules", "AssemblyFiles": "assembly_files", "Words": "words", "CodeBytes": "code_bytes",
    "MachineTheorems": "theorems_machine_code", "PolicyTheorems": "theorems_policy", "BridgeTheorems": "theorems_bridge",
    "AllTheorems": "theorems_total", "Tests": "tests", "EfiBytes": "efi_bytes", "ExecutableBytes": "executable_bytes",
    "TrustedBytes": "trusted_bytes", "ProvenPercent": "proven_percent", "ModelLemmas": "model_lemmas", "MaxStackBytes": "max_stack_bytes",
}


def tex(r: dict) -> str:
    v, never = values(r), r["functions_never_called"]
    lines = [f"% Written by tools/claims.py from {RECORD}. Do not edit."]
    lines += [f"\\newcommand{{\\num{name}}}{{{_tex_number(v[key])}}}" for name, key in TEX.items()]
    lines.append(f"\\newcommand{{\\numNeverCalledWord}}{{{_UNITS[len(never)] if len(never) < len(_UNITS) else _tex_number(str(len(never)))}}}")
    lines.append("\\newcommand{\\numNeverCalledList}{%\n" + ",\n".join(f"\\path{{{n}}}" for n in never) + ".}")
    return "\n".join(lines) + "\n"


def _files(root: Path, patterns: tuple[str, ...]) -> list[Path]:
    return [p for pattern in patterns for p in sorted(root.glob(pattern)) if p.is_file()]


def rendered(text: str, r: dict, where: str) -> str:
    v = values(r)

    def number(m: re.Match) -> str:
        if m[1] not in v:
            raise ClaimError(f"{where}: no number is called {m[1]}")
        return f"<!--n {m[1]}-->{v[m[1]]}<!--/n-->"

    return _COVERAGE.sub(lambda m: f"<!--coverage-->\n{coverage_text(r)}<!--/coverage-->", _NUMBER.sub(number, text))


def lint(text: str, where: str) -> list[str]:
    """Counts outside the marks, and claims no build supports."""
    bare = _COVERAGE.sub("", _NUMBER.sub("N", text))
    flat = re.sub(r"\s+", " ", bare)
    out = [f"{where}: a count that does not come from {RECORD}: {m[0]!r}" for p in _COUNTS for m in p.finditer(flat)]
    out += [f"{where}: claims more than the record supports: {m[0]!r}" for p in _OVERCLAIMS for m in p.finditer(flat) if not _NEGATED.search(flat[: m.start()])]
    return out


def problems(root: Path = ROOT) -> list[str]:
    r, out = load(root), []
    for path in _files(root, DOCS):
        where, text = path.relative_to(root).as_posix(), path.read_text()
        try:
            if rendered(text, r, where) != text:
                out.append(f"{where} states numbers of another build: run tools/claims.py --write")
        except ClaimError as exc:
            out.append(str(exc))
        out += lint(text, where)
    if "<!--coverage-->" not in (root / "README.md").read_text():
        out.append("README.md does not say how much is proven (<!--coverage-->)")
    for path in _files(root, OTHERS):
        out += lint(path.read_text(), path.relative_to(root).as_posix())
    paper = (root / PAPER).read_text()
    if not re.search(r"^\\input\{build_numbers\}", paper, re.M):
        out.append(f"{PAPER} does not read build_numbers.tex")
    if re.search(r"\\(?:re)?newcommand\{?\\num|\\def\\num", paper):
        out.append(f"{PAPER} defines a \\num... command itself")
    return out


def write(root: Path = ROOT) -> list[str]:
    r, changed = load(root), []
    for path in _files(root, DOCS):
        text = path.read_text()
        new = rendered(text, r, path.name)
        if new != text:
            path.write_text(new)
            changed.append(path.relative_to(root).as_posix())
    return changed


def main() -> int:
    if sys.argv[1:] == ["--write"]:
        print("updated: " + (", ".join(write()) or "nothing"))
    elif sys.argv[1:] != ["--check"]:
        print(__doc__, file=sys.stderr)
        return 2
    found = problems()
    for line in found:
        print(line, file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
