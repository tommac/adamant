#!/usr/bin/env python3
"""The rules for the supervisor's sources (tools/metal.py): each of them is broken once in a copy, and has to be noticed."""
from __future__ import annotations

from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import build  # noqa: E402
import metal  # noqa: E402


class Rules(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("metal", "hal", "kernel", "net", "fs", "db", "crypto", "services"):
            shutil.copytree(ROOT / name, self.root / name)

    def noticed(self, file: str, edit, wanted: str) -> None:
        path = self.root / file
        before = path.read_text()
        after = edit(before)
        self.assertNotEqual(before, after, "the edit changed nothing")
        path.write_text(after)
        found = metal.wrong(build.MODULES, self.root)
        path.write_text(before)
        self.assertTrue(any(wanted in x for x in found), f"{file}: {found}")

    def test_the_sources_break_no_rule(self):
        self.assertEqual(metal.wrong(build.MODULES, self.root), [])

    def test_who_may_use_plain_addresses(self):
        for file, call in (("metal/exc.bfc", "raw.r8"), ("metal/uefi.bfc", "raw.w8"), ("metal/tcp.bfc", "fw.w8"), ("metal/program.bfc", "fw.w8"), ("metal/ena.bfc", "user.r8"), ("metal/uefi.bfc", "user.r8")):
            self.noticed(file, lambda s: f"{s}\nfn extra 1:(@{call} $0)\n", f"{call} belongs in metal/raw.bfc")
        self.assertEqual(metal.wrong(build.MODULES, self.root), [])
        path = self.root / "metal/tcp.bfc"
        path.write_text(path.read_text() + "\n; a comment may name @raw.r8\n")
        self.assertEqual(metal.wrong(build.MODULES, self.root), [])

    def test_numbers_files_and_policy_functions(self):
        self.noticed("hal/arm64/state.inc", lambda s: s.replace(".equ WS_STATE_OFF,", ".equ WS_STATE_OFF, 0x1000 + ", 1), "differs from hal/arm64/state.inc")
        (self.root / "metal/more.bfc").write_text("fn more 1:$0\n")
        self.assertIn("metal/more.bfc is not in tools/metal.py", metal.wrong(build.MODULES, self.root))
        (self.root / "metal/more.bfc").unlink()
        self.noticed("metal/checked.bfc", lambda s: s + "\nfn bf.nothing_of_the_kind 2:(+ $0 $1)\n", "bf.nothing_of_the_kind has 2 arguments, the policy function has None")


if __name__ == "__main__":
    unittest.main()
