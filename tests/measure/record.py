#!/usr/bin/env python3
"""The evidence for one state of this repository as one JSON object: what was built, what is proven of it, what was tested, how long calls take, and what is not shown.

    python tests/measure/record.py [--times FILE...] [--out FILE]

It only collects: proof/build_record.json (tools/build.py), the reports of the suites (tests/security/run.py), files of speed.py, and
evolution/evidence/statement.json, the part that somebody has to write: the smallest counterexample that is left, the limits and the decision.
A part that is missing or belongs to another build is named under `missing` and never filled in.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def git(*a: str) -> str:
    return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()


def assembly() -> dict:
    """Bytes of machine code that people wrote as assembly, by file, from the coverage that the build wrote"""
    out = {p.name: {"source_bytes": p.stat().st_size, "source_lines": len(p.read_text().splitlines())} for p in sorted((ROOT / "hal/arm64").glob("*.S")) if p.name != "default_site.S"}
    return {"files": out, "source_bytes": sum(v["source_bytes"] for v in out.values())}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--times", type=Path, nargs="*", default=[])
    ap.add_argument("--build", type=Path, default=ROOT / "target/adamant")
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    missing: list[str] = []
    built = json.loads((ROOT / "proof/build_record.json").read_text())
    image = a.build / "BOOTAA64.EFI"
    if not image.exists() or sha(image) != built["efi_sha256"]:
        missing.append("the image of proof/build_record.json is not in the build folder")
    suites = {}
    for backend in ("hvf", "unicorn"):
        f = a.build / f"security_report.{backend}.json"
        r = json.loads(f.read_text()) if f.exists() else None
        if not r or r.get("efi_sha256") != built["efi_sha256"]:
            missing.append(f"a complete run of the suites on {backend} for this image")
        else:
            suites[backend] = {"verified": r["verified"], **r["counts"], "on_the_image_for_tests": sum(t.get("image") == "tests" for t in r["tests"].values()), "sources_sha256": r["sources_sha256"]}
    keep = ("executable_bytes", "executable_bytes_proven", "executable_bytes_proven_and_reachable", "executable_bytes_trusted", "executable_bytes_supervisor", "executable_bytes_assembly", "executable_bytes_program", "assembly_functions_trusted", "data_bytes_trusted",
            "theorems_machine_code", "theorems_os_invariants", "theorems_bridge", "policy_functions", "functions", "functions_reachable")
    statement = ROOT / "evolution/evidence/statement.json"
    if not statement.exists():
        missing.append("evolution/evidence/statement.json")
    times = {}
    for f in a.times:
        times[f.stem] = json.loads(f.read_text())
        if isinstance(times[f.stem].get("build"), str):         # says which build, not where somebody keeps it
            at = Path(times[f.stem]["build"])
            times[f.stem]["build"] = str(at.relative_to(ROOT)) if at.is_relative_to(ROOT) else next((x for x in at.parts if x.startswith("adamant")), at.name)
    if not times:
        missing.append("measurements of speed")
    out = {
        "schema": "adamant.evidence.v1",
        "source": {"commit": git("rev-parse", "HEAD"), "changed_since": bool(git("status", "--porcelain", "--untracked-files=no"))},
        "compiler": {"sha256": built["guest_compiler_sha256"], "bytes": built["guest_compiler_bytes"], "what": "the guest compiler of BAIFAI 2.2.0; every deliverable is compiled with it"},
        "image": {k: built[k] for k in ("efi_bytes", "efi_sha256", "payload_bytes", "payload_sha256", "code_sha256", "program_sha256", "factory_volume_bytes", "factory_volume_root") if k in built},
        "bytes": {k: built[k] for k in keep if k in built},
        "assembly_left": assembly(),
        "suites": suites,
        "times": times,
        "statement": json.loads(statement.read_text()) if statement.exists() else None,
        "missing": missing,
    }
    text = json.dumps(out, indent=1, ensure_ascii=False) + "\n"
    if a.out:
        a.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
