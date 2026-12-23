#!/usr/bin/env python3
"""Kernel-check the committed Lean 4 proofs and bind them to the build they claim to describe.

`tools/build.py` proves the image it has just assembled (proof/prove.py writes and checks
target/adamant/AdamantVerified.lean). The two proof files that are committed and that the paper cites,
AdamantProof/Arm64Verified.lean and AdamantProof/OSInvariants.lean, were checked by no build step,
Makefile target or CI job. This script is that step. It also checks AdamantProof/Bridge.lean, which links
the two: it must be what proof/bridge.py generates from them, and Lean must accept it.

    python3 proof/check_committed.py                  # committed proofs only; needs Lean, not the BAIFAI toolchain
    python3 proof/check_committed.py --require-build  # and require them to be the proofs of target/adamant

It fails closed: a `lean` whose digest toolchain/lock.json does not list, a non-zero exit, any output other than axiom-audit records (Lean warns
about `sorry`/`admit` there), an axiom outside {propext, Classical.choice, Quot.sound}, a public theorem
without `#print axioms`, or (with --require-build) a build whose proof, offsets or EFI differ, all exit 1.
Nothing is written in the checkout (the bridge is checked from a temporary copy).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import tempfile

import bridge
import lean as checker
from lean import AXIOMS as ALLOWED_AXIOMS, ProofError as ProofCheckFailed, check_audit, check_source, require  # noqa: F401

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import toolchain as tools  # noqa: E402

PROOFS = ("AdamantProof/Arm64Verified.lean", "AdamantProof/OSInvariants.lean")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_toolchain() -> str:
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    lock = json.loads((ROOT / "toolchain/lock.json").read_text())
    require(
        toolchain == lock["lean_proof_model"]["toolchain"],
        f"lean-toolchain ({toolchain}) differs from toolchain/lock.json ({lock['lean_proof_model']['toolchain']})",
    )
    model = ROOT / lock["lean_proof_model"]["path"]
    require(sha256(model) == lock["lean_proof_model"]["sha256"], f"{model.name} does not match toolchain/lock.json")
    require(
        (ROOT / PROOFS[0]).read_bytes().startswith(model.read_bytes()),
        f"{PROOFS[0]} does not begin with the pinned proof model {lock['lean_proof_model']['path']}",
    )
    return toolchain


def check_bridge(lean: str) -> int:
    """Bridge.lean imports the two files above, so it needs their compiled modules: proof/bridge.py provides them."""
    offsets = json.loads((ROOT / "AdamantProof/offsets.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        try:
            report = bridge.gate(ROOT, ROOT / PROOFS[0], offsets, Path(tmp), lean)
        except ValueError as exc:
            raise ProofCheckFailed(str(exc)) from None
    return report["bridge_theorems"]


def check_build_binding(counts: dict[str, int], toolchain: str) -> dict:
    """The committed machine-code proof must be the one the last build generated for the image in target/."""
    out = ROOT / "target/adamant"
    manifest_path = out / "build_manifest.json"
    require(manifest_path.is_file(), "--require-build: target/adamant/build_manifest.json is missing; run `make build`")
    manifest = json.loads(manifest_path.read_text())
    proof = manifest.get("lean4_proof")
    require(manifest.get("total_proven") is True, "build manifest: total_proven is not true")
    require(isinstance(proof, dict) and not proof.get("skipped"), "build manifest: the Lean 4 proof was skipped (--skip-lean)")
    require(proof.get("lean") == toolchain, f"build manifest: proof checked with {proof.get('lean')}, not {toolchain}")
    committed = sha256(ROOT / PROOFS[0])
    require(
        proof.get("sha256") == committed,
        f"{PROOFS[0]} ({committed[:16]}...) is not the proof of this build ({str(proof.get('sha256'))[:16]}...); "
        "rerun tools/build.py with --update-proof and commit the refreshed AdamantProof/ files with the source change",
    )
    require(proof.get("theorems") == counts[PROOFS[0]], "build manifest: theorem count differs from the committed proof")
    offsets = json.loads((ROOT / "AdamantProof/offsets.json").read_text())
    require(
        (out / "offsets.json").is_file() and json.loads((out / "offsets.json").read_text()) == offsets,
        "AdamantProof/offsets.json differs from target/adamant/offsets.json",
    )
    require(
        proof.get("functions") == manifest.get("baifai_functions") == len(offsets),
        "build manifest: function count differs from AdamantProof/offsets.json",
    )
    efi = out / "BOOTAA64.EFI"
    require(
        efi.is_file() and sha256(efi) == manifest["pe_efi"]["efi_sha256"],
        "target/adamant/BOOTAA64.EFI is not the image described by build_manifest.json",
    )
    return {"efi_sha256": manifest["pe_efi"]["efi_sha256"], "lean4_proof_sha256": committed}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--require-build", action="store_true", help="also bind the committed proofs to target/adamant")
    ap.add_argument("--unpinned-lean", action="store_true", help="accept a Lean that toolchain/lock.json does not list; the result says so and no release uses it")
    args = ap.parse_args()
    try:
        toolchain = lean_toolchain()
        lean = tools.find("lean", unpinned=args.unpinned_lean)
        audited = {rel: check_source(rel, (ROOT / rel).read_text()) for rel in PROOFS}
        # Cheap binding checks first; the Lean runs below take about a minute.
        bound = check_build_binding({rel: len(names) for rel, names in audited.items()}, toolchain) if args.require_build else None
        counts = {rel: check_audit(rel, audited[rel], checker.run(lean.path, [rel], cwd=ROOT, rel=rel)) for rel in PROOFS}
        counts[bridge.COMMITTED] = check_bridge(lean.path)
        summary: dict = {
            "status": "checked",
            "lean": toolchain,
            "lean_pinned": lean.pinned,
            "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "audited_theorems": counts,
            "sha256": {rel: sha256(ROOT / rel) for rel in counts},
        }
        if bound is not None:
            summary["bound_to_build"] = bound
    except (ProofCheckFailed, tools.ToolchainError, RuntimeError) as exc:
        print(f"proof/check_committed.py: FAILED: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
