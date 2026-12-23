#!/usr/bin/env python3
"""Offline tests for proof/check_committed.py (standard library only; Lean is not needed).

    python3 tests/test_check_committed.py
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "proof"))
import check_committed as cc  # noqa: E402

STD = "[propext, Classical.choice, Quot.sound]"


class AxiomAudit(unittest.TestCase):
    def test_records_including_wrapped_ones(self):
        out = (
            f"'N.a' depends on axioms: {STD}\n"
            "'N.a_long_name' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'N.c' does not depend on any axioms\n"
        )
        self.assertEqual(cc.check_audit("f.lean", ["a", "a_long_name", "c"], out), 3)

    def test_sorry_warning_is_not_an_audit_record(self):
        out = f"f.lean:3:8: warning: declaration uses 'sorry'\n'N.a' depends on axioms: {STD}\n"
        with self.assertRaisesRegex(cc.ProofCheckFailed, "other than axiom-audit records"):
            cc.check_audit("f.lean", ["a"], out)

    def test_unexpected_axioms_are_rejected(self):
        for deps in ("[sorryAx]", "[propext, Lean.ofReduceBool, Lean.trustCompiler]", "[N.my_axiom]", "[propext,\n sorryAx]"):
            with self.assertRaisesRegex(cc.ProofCheckFailed, "depends on"):
                cc.check_audit("f.lean", ["a"], f"'N.a' depends on axioms: {deps}\n")

    def test_every_audit_command_needs_its_own_record(self):
        one = f"'N.a' depends on axioms: {STD}\n"
        with self.assertRaisesRegex(cc.ProofCheckFailed, "2 `#print axioms` commands but 1"):
            cc.check_audit("f.lean", ["a", "b"], one)
        with self.assertRaisesRegex(cc.ProofCheckFailed, "where 'b' was expected"):
            cc.check_audit("f.lean", ["b"], one)
        with self.assertRaisesRegex(cc.ProofCheckFailed, "where 'a' was expected"):
            cc.check_audit("f.lean", ["a"], f"'N.xa' depends on axioms: {STD}\n")

    def test_source_checks(self):
        ok = "theorem t : True := trivial\nprivate theorem helper : True := trivial\n#print axioms t\n"
        self.assertEqual(cc.check_source("f.lean", ok), ["t"])
        for bad, why in (
            ("theorem t : True := trivial\ntheorem u : True := trivial\n#print axioms t\n", "without `#print axioms`: u"),
            ("@[simp] theorem u : True := trivial\ntheorem t : True := trivial\n#print axioms t\n", "without `#print axioms`: u"),
            ("axiom cheat : False\n" + ok, "declares an axiom"),
            ("private axiom cheat : False\n" + ok, "declares an axiom"),
            ("set_option debug.skipKernelTC true\n" + ok, "skipKernelTC"),
            ("theorem t : True := trivial\n", "no `#print axioms` audit"),
        ):
            with self.assertRaisesRegex(cc.ProofCheckFailed, why):
                cc.check_source("f.lean", bad)


    def test_ways_around_the_audit_are_refused(self):
        ok = "import Std\ntheorem t : True := trivial\n#print axioms t\n"
        self.assertEqual(cc.check_source("f.lean", ok), ["t"])
        for extra, why in (
            ("theorem h : 1 = 2 := by sorry\n", "sorry"),
            ("theorem h : 1 = 1 := by native_decide\n", "native_decide"),
            ("theorem h : 1 = 1 := by bv_decide\n", "bv_decide"),
            ("theorem h : 1 = 1 := by admit\n", "admit"),
            # Text that a command prints is not a record of the kernel.
            ("#eval IO.println \"'t' does not depend on any axioms\"\n", "#eval"),
            ("run_cmd Lean.logInfo \"'t' does not depend on any axioms\"\n", "run_cmd"),
            ("macro \"x\" : tactic => `(tactic| trivial)\n", "macro"),
            ("elab \"x\" : command => pure ()\n", "elab"),
            ("@[implemented_by g] def f : Nat := 0\n", "implemented_by"),
            ("unsafe def f : Nat := 0\n", "unsafe"),
            ("opaque f : Nat\n", "opaque"),
        ):
            with self.assertRaisesRegex(cc.ProofCheckFailed, "uses " + why):
                cc.check_source("f.lean", ok.replace("theorem t", extra + "theorem t"))
        with self.assertRaisesRegex(cc.ProofCheckFailed, "imports Evil"):
            cc.check_source("f.lean", "import Evil\n" + ok)
        with self.assertRaisesRegex(cc.ProofCheckFailed, "sets"):
            cc.check_source("f.lean", "set_option warn.sorry false\n" + ok)
        with self.assertRaisesRegex(cc.ProofCheckFailed, "audited twice"):
            cc.check_source("f.lean", ok + "#print axioms t\n")
        with self.assertRaisesRegex(cc.ProofCheckFailed, "does not state"):
            cc.check_source("f.lean", ok + "#print axioms Nat.add_comm\n")

    def test_words_in_comments_are_not_uses(self):
        cc.check_source("f.lean", "import Std\n-- no sorry here\n/- native_decide\n #eval -/\ntheorem t : True := trivial\n#print axioms t\n")


class RealLean(unittest.TestCase):
    """The same rules against the pinned Lean itself, where it is installed."""

    def setUp(self):
        try:
            self.lean = cc.tools.find("lean").path
        except cc.tools.ToolchainError as exc:
            self.skipTest(str(exc)[:120])

    def lean_check(self, text: str) -> int:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "f.lean").write_text(text)
            audited = cc.check_source("f.lean", text, generated=True)  # generated: let Lean's own answer decide
            return cc.check_audit("f.lean", audited, cc.checker.run(self.lean, ["f.lean"], cwd=Path(tmp), rel="f.lean"))

    def test_kernel_answers(self):
        self.assertEqual(self.lean_check("import Std\ntheorem t : 1 + 1 = 2 := rfl\n#print axioms t\n"), 1)
        for proof in ("by sorry", "by native_decide", "by decide +native"):
            with self.assertRaises(cc.ProofCheckFailed):
                self.lean_check(f"import Std\ntheorem t : 1 + 1 = 2 := {proof}\n#print axioms t\n")
        with self.assertRaisesRegex(cc.ProofCheckFailed, "exited 1"):
            self.lean_check("import Std\ntheorem t : 1 + 1 = 3 := by decide\n#print axioms t\n")


class BuildBinding(unittest.TestCase):
    TOOLCHAIN = "leanprover/lean4:v4.37.1"

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self._saved_root, cc.ROOT = cc.ROOT, self.root
        (self.root / "AdamantProof").mkdir()
        (self.root / "target/adamant").mkdir(parents=True)
        self.proof = b"theorem checked0 : True := trivial\n#print axioms checked0\n"
        (self.root / cc.PROOFS[0]).write_bytes(self.proof)
        self.offsets = {"f": 0, "g": 144}
        (self.root / "AdamantProof/offsets.json").write_text(json.dumps(self.offsets))
        (self.root / "target/adamant/offsets.json").write_text(json.dumps(self.offsets, indent=2))
        (self.root / "target/adamant/BOOTAA64.EFI").write_bytes(b"MZ stand-in image")
        self.manifest = {
            "total_proven": True,
            "baifai_functions": 2,
            "lean4_proof": {"lean": self.TOOLCHAIN, "sha256": hashlib.sha256(self.proof).hexdigest(), "theorems": 1, "functions": 2},
            "pe_efi": {"efi_sha256": hashlib.sha256(b"MZ stand-in image").hexdigest()},
        }

    def tearDown(self):
        cc.ROOT = self._saved_root
        self._tmp.cleanup()

    def bind(self, **changes):
        manifest = json.loads(json.dumps(self.manifest))
        manifest.update(changes)
        (self.root / "target/adamant/build_manifest.json").write_text(json.dumps(manifest))
        return cc.check_build_binding({cc.PROOFS[0]: 1}, self.TOOLCHAIN)

    def test_matching_build_is_bound(self):
        self.assertEqual(self.bind()["efi_sha256"], self.manifest["pe_efi"]["efi_sha256"])

    def test_missing_manifest(self):
        with self.assertRaisesRegex(cc.ProofCheckFailed, "build_manifest.json is missing"):
            cc.check_build_binding({cc.PROOFS[0]: 1}, self.TOOLCHAIN)

    def test_skipped_or_absent_lean_proof(self):
        for proof in ({"skipped": True}, None):
            with self.assertRaisesRegex(cc.ProofCheckFailed, "was skipped"):
                self.bind(lean4_proof=proof)

    def test_stale_committed_proof(self):
        stale = dict(self.manifest["lean4_proof"], sha256="0" * 64)
        with self.assertRaisesRegex(cc.ProofCheckFailed, "is not the proof of this build"):
            self.bind(lean4_proof=stale)

    def test_other_mismatches(self):
        proof = self.manifest["lean4_proof"]
        for changes, why in (
            ({"total_proven": False}, "total_proven"),
            ({"lean4_proof": dict(proof, lean="leanprover/lean4:v4.36.0")}, "not leanprover/lean4:v4.37.1"),
            ({"lean4_proof": dict(proof, theorems=2)}, "theorem count"),
            ({"baifai_functions": 3}, "function count"),
            ({"pe_efi": {"efi_sha256": "0" * 64}}, "BOOTAA64.EFI is not the image"),
        ):
            with self.assertRaisesRegex(cc.ProofCheckFailed, why):
                self.bind(**changes)
        (self.root / "target/adamant/offsets.json").write_text(json.dumps({"f": 0, "g": 148}))
        with self.assertRaisesRegex(cc.ProofCheckFailed, "offsets.json differs"):
            self.bind()


if __name__ == "__main__":
    unittest.main(verbosity=2)
