#!/usr/bin/env python3
"""Offline tests for proof/bridge.py (standard library only; Lean is not needed).

    python3 tests/test_bridge.py
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "proof"))
import bridge  # noqa: E402

SPEC = "def rfork_namespace (parent_ns req_ns sandbox_worker : Word) : Word :="
END = "end AdamantProof.OSInvariants"


class BridgeCoversEverySpecification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.arm64 = (ROOT / "AdamantProof/Arm64Verified.lean").read_text()
        cls.specs = (ROOT / bridge.SPECS).read_text()
        cls.offsets = json.loads((ROOT / "AdamantProof/offsets.json").read_text())

    def generate(self, specs: str):
        return bridge.generate(self.arm64, specs, self.offsets)

    def edited(self, old: str, new: str) -> str:
        self.assertEqual(self.specs.count(old), 1)
        return self.specs.replace(old, new)

    def test_committed_bridge_is_current_and_complete(self):
        text, done = self.generate(self.specs)
        self.assertEqual(text, (ROOT / bridge.COMMITTED).read_text())
        defined = re.findall(r"^(?:def|abbrev) (\S+)", self.specs, re.M)
        self.assertEqual(sorted(done), sorted(set(defined) - set(bridge.HELPERS)))

    def test_a_specification_in_another_form_is_refused_not_skipped(self):
        for form in (
            "def rfork_namespace (parent_ns : Word) (req_ns sandbox_worker : Word) : Word :=",
            "def rfork_namespace (parent_ns req_ns sandbox_worker : BitVec 64) : Word :=",
            "def rfork_namespace (parent_ns req_ns sandbox_worker : Word) :\n    Word :=",
            "@[simp] " + SPEC,
            "noncomputable " + SPEC,
            "  " + SPEC,
            SPEC.replace("def", "abbrev"),
        ):
            with self.assertRaisesRegex(ValueError, "no bridge for rfork_namespace:"):
                self.generate(self.edited(SPEC, form))

    def test_an_additional_definition_is_refused(self):
        for extra, name in (
            ("def policy_v2 (x : Word) (y : Word) : Word := x + y", "policy_v2"),
            ("opaque hidden : Word", "hidden"),
            ("namespace Other\n  def ns_walk_decide (x : Word) : Word := x\nend Other", "ns_walk_decide"),
        ):
            with self.assertRaisesRegex(ValueError, f"no bridge for {name}:"):
                self.generate(self.edited(END, f"{extra}\n{END}"))

    def test_a_definition_named_in_a_comment_does_not_count(self):
        text = self.edited(END, f"-- def old (x : Word) : Word := x\n/- also\n  def older := 1 -/\n{END}")
        self.assertEqual(self.generate(text)[0], self.generate(self.specs)[0])

    def test_a_specification_without_a_compiled_function_is_refused(self):
        with self.assertRaisesRegex(ValueError, "no_such_function has no compiled BAIFAI function"):
            self.generate(self.edited(END, f"def no_such_function (x : Word) : Word := x\n{END}"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
