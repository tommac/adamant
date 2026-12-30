"""What the test suites leave behind for the release gate, and how it is judged.

tests/security/run.py writes target/adamant/security_report.<backend>.json after a complete run. The record names the
image and the disk by digest, the test sources by digest, and each test with its result. tests/required_tests.json lists
the tests that must exist: deleting a test, or a run that found none, is a failure and not a smaller success.

Unicorn runs everywhere, the hypervisor backend (hvf) only on a Mac. The gate wants unicorn always and hvf where this
machine has it. A test that has to look into the program at EL0 runs on the image for tests of the same build; the record says so and names that image too.
A skipped test is not a passed one: a skip needs a line with its reason under `security_may_skip` for that
backend, and where both backends ran, each test must have passed on one of them.
"""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import platform

import safe_run

SCHEMA = 2
NEEDS_MESSAGES = "needs the program with messages for tests"      # why a test can't run on the image for users
BACKENDS = ("unicorn", "hvf")
REQUIRED = "tests/required_tests.json"
RESULTS = ("passed", "failed", "skipped")


class SuiteError(RuntimeError):
    pass


def report_name(suite: str, backend: str) -> str:
    """`suite` is emulation, site_emulation or security."""
    if backend not in BACKENDS:
        raise SuiteError(f"unknown backend {backend!r}")
    return f"{suite}_report.{backend}.json"


def wanted_backends() -> list[str]:
    """Unicorn always; hvf on a machine that can run it, whatever ADAMANT_SIM says or whether its helper compiles."""
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        return ["unicorn"]
    r = safe_run.run(["/usr/sbin/sysctl", "-n", "kern.hv_support"], timeout=30, text=True)
    return ["unicorn", "hvf"] if r.stdout.strip() == "1" else ["unicorn"]


def discover(root: Path) -> list[str]:
    """Every `file::test` of the adversarial suites."""
    found = []
    for path in sorted((root / "tests/security").glob("test_*.py")):
        for node in ast.parse(path.read_text()).body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
                name = f"{path.stem}::{node.name}"
                if name in found:
                    raise SuiteError(f"{name} is defined twice: the first one would never run")
                found.append(name)
    return found


def sources_sha256(root: Path) -> str:
    """The tests, their harness and the simulator they run on."""
    h = hashlib.sha256()
    for path in [*sorted((root / "tests/security").glob("*.py")), *(root / "tools" / n for n in ("sim.py", "hvf_cpu.py", "uc_cpu.py")), root / "tests/hvf/hvrun.c"]:
        if path.is_file():
            h.update(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(root).as_posix()}\n".encode())
    return h.hexdigest()


def load_required(root: Path) -> dict:
    required = json.loads((root / REQUIRED).read_text())
    for key in ("baifai", "security"):
        names = required.get(key)
        if not (isinstance(names, list) and names and all(isinstance(n, str) for n in names) and len(set(names)) == len(names)):
            raise SuiteError(f"{REQUIRED}: {key} must be a list of test names, not empty and without repetition")
    skips = required.get("security_may_skip")
    if not (isinstance(skips, dict) and set(skips) <= set(BACKENDS) and all(isinstance(v, dict) for v in skips.values())):
        raise SuiteError(f"{REQUIRED}: security_may_skip must be an object per backend")
    if not all(isinstance(why, str) and why.strip() for v in skips.values() for why in v.values()):
        raise SuiteError(f"{REQUIRED}: security_may_skip must give a reason for each test")
    return required


def make(root: Path, efi: bytes, for_tests: bytes, disk_sha256: str, backend: str, results: dict[str, tuple[str, str]], looked: list[str]) -> dict:
    """`results` is {name: (result, reason or empty)} of one complete run, `looked` the tests that ran on the image for tests."""
    counts = {r: sum(got == r for got, _ in results.values()) for r in RESULTS}
    return {
        "schema": SCHEMA,
        "suite": "tests/security/run.py",
        "verified": bool(results) and counts["failed"] == 0 and set(results) == set(discover(root)),
        "efi_sha256": hashlib.sha256(efi).hexdigest(),
        "test_image_sha256": hashlib.sha256(for_tests).hexdigest(),
        "disk_sha256": disk_sha256,
        "sources_sha256": sources_sha256(root),
        "backend": backend,
        "counts": counts,
        "tests": {name: {"result": result, **({"image": "tests"} if name in looked else {}), **({"reason": why} if why else {})} for name, (result, why) in sorted(results.items())},
    }


def problems(root: Path, report: object, *, backend: str, efi_sha256: str, test_image_sha256: str | None, disk_sha256: str | None) -> list[str]:
    """Everything wrong with a security report for this image; an empty list is a pass. Counts are recomputed."""
    if not isinstance(report, dict) or report.get("schema") != SCHEMA or not isinstance(report.get("tests"), dict):
        return [f"the security suite has no readable report: run tests/security/run.py --backend {backend}"]
    out = []
    if report.get("backend") != backend:
        out.append(f"the security report is not of the {backend} backend")
    if report.get("efi_sha256") != efi_sha256:
        out.append("the security report is for another image")
    if test_image_sha256 is None or report.get("test_image_sha256") != test_image_sha256:
        out.append("the security report is for another image for tests")
    if disk_sha256 is not None and report.get("disk_sha256") != disk_sha256:
        out.append("the security report is for another disk image")
    if report.get("sources_sha256") != sources_sha256(root):
        out.append("the security tests or the simulator changed after the report was written")
    try:
        required = load_required(root)
        existing = discover(root)
    except (SuiteError, OSError, ValueError, SyntaxError) as exc:
        return [*out, str(exc)]
    tests = {name: (t.get("result") if isinstance(t, dict) else None) for name, t in report["tests"].items()}
    gone = sorted(set(required["security"]) - set(existing))
    unlisted = sorted(set(existing) - set(required["security"]))
    if gone:
        out.append(f"security tests on record no longer exist: {', '.join(gone[:5])}")
    if unlisted:
        out.append(f"security tests are not on record (tests/security/run.py --record): {', '.join(unlisted[:5])}")
    if set(tests) != set(existing):
        out.append(f"the security report covers {len(tests)} tests, the suite has {len(existing)}")
    failed = sorted(n for n, r in tests.items() if r not in ("passed", "skipped"))
    if failed:
        out.append(f"security tests failed: {', '.join(failed[:5])}")
    skipped = sorted(n for n, r in tests.items() if r == "skipped" and n not in required["security_may_skip"].get(backend, {}))
    if skipped:
        out.append(f"security tests were skipped without permission in {REQUIRED}: {', '.join(skipped[:5])}")
    if report.get("verified") is not True:
        out.append("the security report does not say verified")
    return out


def skipped(report: dict) -> dict[str, str]:
    return {n: t.get("reason", "") for n, t in report["tests"].items() if t.get("result") == "skipped"}


def passed_nowhere(reports: dict[str, dict]) -> list[str]:
    """Tests that no backend passed, over all reports given."""
    names = {n for r in reports.values() for n in r["tests"]}
    return sorted(n for n in names if not any((r["tests"].get(n) or {}).get("result") == "passed" for r in reports.values()))


def record(root: Path, results: dict[str, tuple[str, str]], backend: str) -> list[str]:
    """Add the tests of a complete, passing run to the record. Never removes a name. Returns the names added."""
    path = root / REQUIRED
    required = json.loads(path.read_text())
    if not results or any(r == "failed" for r, _ in results.values()):
        raise SuiteError("only a complete run without a failure is recorded")
    added = sorted(set(results) - set(required["security"]))
    required["security"] = sorted({*required["security"], *results})
    for name, (result, why) in results.items():
        if result == "skipped":
            required["security_may_skip"].setdefault(backend, {}).setdefault(name, why or "no reason given")
    path.write_text(json.dumps(required, indent=2) + "\n")
    return added
