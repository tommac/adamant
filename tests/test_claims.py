#!/usr/bin/env python3
"""Offline tests for tools/claims.py: public numbers come from the build record, and no text claims more.

    python3 tests/test_claims.py
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import claims  # noqa: E402


class Repository(unittest.TestCase):
    def test_the_documents_and_the_paper_state_this_record(self):
        self.assertEqual(claims.problems(), [])


class Copy(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        for name in ("README.md", "TLDR.md", claims.PAPER, claims.NUMBERS, claims.RECORD):
            (self.root / name).parent.mkdir(exist_ok=True)
            shutil.copy(ROOT / name, self.root / name)
        self.assertEqual(claims.problems(self.root), [])

    def tearDown(self):
        self._tmp.cleanup()

    def found(self) -> str:
        return "; ".join(claims.problems(self.root))

    def append(self, name: str, text: str) -> None:
        with (self.root / name).open("a") as f:
            f.write(text)

    def test_another_record_makes_every_document_stale_and_write_repairs_it(self):
        path = self.root / claims.RECORD
        record = json.loads(path.read_text())
        record["functions"] += 1
        record["executable_bytes_proven"] += 4
        path.write_text(json.dumps(record))
        found = self.found()
        for name in ("README.md", "TLDR.md"):
            self.assertIn(name, found)
        # The paper keeps the numbers of the release it describes.
        self.assertNotIn(claims.NUMBERS, found)
        self.assertEqual(set(claims.write(self.root)), {"README.md", "TLDR.md"})
        self.assertEqual(self.found(), "")

    def test_a_number_edited_by_hand(self):
        path = self.root / "README.md"
        text = path.read_text()
        path.write_text(claims._NUMBER.sub("<!--n functions-->999<!--/n-->", text, count=1))
        self.assertIn("README.md states numbers of another build", self.found())
        path.write_text(text.replace("are tested, not proven", "are proven"))
        self.assertIn("README.md states numbers of another build", self.found())
        path.write_text(claims._COVERAGE.sub("", text))
        self.assertIn("does not say how much is proven", self.found())
        path.write_text(text + "<!--n theorems_everything-->1<!--/n-->")
        self.assertIn("no number is called theorems_everything", self.found())

    def test_counts_outside_the_marks(self):
        for text in (
            "It has 155 Lean 4 theorems.", "**136 machine-code equivalence theorems**", "All `121` BAIFAI functions are total.",
            "There are 9,879 AArch64 words.", "It passed 8 BAIFAI test suites.", "It has 19 `.bfc` modules.", "121 totality-proven functions",
        ):
            with self.subTest(text=text):
                self.assertTrue(claims.lint(text, "x"), text)
        for text in ("Lean 4 theorems", "TLS 1.3 channels. The policy functions", "Python 3.10 functions", "23 tools", "a 64-byte header", "Section 4 lists the policy functions"):
            with self.subTest(text=text):
                self.assertEqual([p for p in claims.lint(text, "x") if "Section" not in text], [], text)

    def test_claims_about_the_whole_system(self):
        for text in (
            "a fully verified kernel", "100% proven", "a formally verified operating system", "The entire OS is proven.", "Every instruction is verified.",
            "All executable bytes in the image are proven", "provably secure", "It is formally verified bare-metal OS code", "a 100% pure BAIFAI operating system",
        ):
            with self.subTest(text=text):
                self.assertTrue(claims.lint(text, "x"), text)
        for text in ("It is not a formally verified operating system.", "The assembly is tested but not fully verified", "no fully verified kernel here"):
            with self.subTest(text=text):
                self.assertEqual(claims.lint(text, "x"), [])

    def test_the_paper_cannot_have_its_own_numbers(self):
        for text, why in (("\nThis gives $136$ theorems.\n", "a count that does not come from"), ("\n\\renewcommand{\\numFunctions}{999}\n", "defines a"), ("\n\\def\\numWords{1}\n", "defines a")):
            before = (self.root / claims.PAPER).read_text()
            self.append(claims.PAPER, text)
            self.assertIn(why, self.found())
            (self.root / claims.PAPER).write_text(before)

    def test_the_paper_keeps_the_numbers_of_the_release_it_describes(self):
        """Neither command writes them: they are checked against the paper's commit (tests/test_paper_tree.py)."""
        before = (self.root / claims.NUMBERS).read_text()
        self.append(claims.NUMBERS, "\\renewcommand{\\numFunctions}{999}\n")
        changed = claims.write(self.root)
        self.assertNotIn(claims.NUMBERS, changed)
        self.assertNotEqual((self.root / claims.NUMBERS).read_text(), before)


if __name__ == "__main__":
    unittest.main(verbosity=2)
