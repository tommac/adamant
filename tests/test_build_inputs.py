#!/usr/bin/env python3
"""Offline tests for two build-input gates: the site loader (tools/default_fs.py) and the
test-suite gate (tools/build.py). Standard library only; nothing is built.

    python3 tests/test_build_inputs.py
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import build  # noqa: E402
import default_fs  # noqa: E402


class SiteLoader(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.work = Path(self._tmp.name).resolve()
        self.site = self.work / "site"
        (self.site / "assets").mkdir(parents=True)
        (self.site / "index.html").write_text("<h1>hi</h1>")
        (self.site / "assets/site.css").write_text("body{}")

    def tearDown(self):
        self._tmp.cleanup()

    def load(self) -> tuple[dict[str, bytes], list[str]]:
        hidden: list[str] = []
        return default_fs.load_site_files(self.site, hidden), hidden

    def test_plain_site(self):
        files, hidden = self.load()
        self.assertEqual(sorted(files), ["/assets/site.css", "/index.html"])
        self.assertEqual(hidden, [])
        self.assertEqual(default_fs.build_factory_cow_bytes(self.site)[:8], b"ADMNTCOW")

    def test_hidden_entries_are_never_published(self):
        (self.site / ".env").write_text("SECRET=marker-1")
        (self.site / ".git").mkdir()
        (self.site / ".git/config").write_text("marker-2")
        (self.site / "assets/.DS_Store").write_text("marker-3")
        (self.site / ".well-known").mkdir()
        (self.site / ".well-known/security.txt").write_text("Contact: mailto:security@example.org")
        files, hidden = self.load()
        self.assertEqual(sorted(files), ["/.well-known/security.txt", "/assets/site.css", "/index.html"])
        self.assertEqual(hidden, ["/.env", "/.git", "/assets/.DS_Store"])
        blob = default_fs.build_factory_cow_bytes(self.site)
        for marker in (b"marker-1", b"marker-2", b"marker-3"):
            self.assertNotIn(marker, blob)

    def test_symlink_out_of_the_site_is_refused(self):
        outside = self.work / "private.txt"
        outside.write_text("marker-4")
        os.symlink(outside, self.site / "leak.txt")
        with self.assertRaisesRegex(ValueError, "may resolve outside the site directory"):
            self.load()

    def test_symlink_inside_the_site_is_refused_too(self):
        os.symlink("index.html", self.site / "home.html")
        with self.assertRaisesRegex(ValueError, "symbolic link"):
            self.load()

    def test_overlong_path_is_refused(self):
        (self.site / ("b" * 119 + ".html")).write_text("fits: 125 bytes with the slash is one too many")
        with self.assertRaisesRegex(ValueError, "the limit is 124"):
            self.load()
        (self.site / ("b" * 119 + ".html")).rename(self.site / ("b" * 118 + ".html"))
        self.assertEqual(len(max(self.load()[0], key=len)), 124)

    def test_missing_directory(self):
        with self.assertRaisesRegex(ValueError, "does not exist"):
            default_fs.load_site_files(self.work / "nope")

    def test_inode_capacity_is_enforced_for_any_caller(self):
        original = default_fs.load_site_files
        default_fs.load_site_files = lambda site_dir=None, hidden=None: {"/" + "x" * 170: b"data"}
        try:
            with self.assertRaisesRegex(ValueError, "does not fit a CoW inode"):
                default_fs.build_factory_cow_bytes()
        finally:
            default_fs.load_site_files = original


class TestSuiteGate(unittest.TestCase):
    SOURCE = "fn inc 1:\n  (w+ $0 1)\n\ntest inc_works:\n  (do (assert (== (@inc 1) 2)))\n\ntest inc_wraps:\n  (do (assert (== (@inc 41) 42)))\n"

    @staticmethod
    def report(*names: str, success: bool = True, status: str = "passed") -> dict:
        return {"success": success, "tests": [{"name": n, "status": status} for n in names]}

    def test_all_declared_tests_passed(self):
        self.assertEqual(build.require_all_tests_ran(self.SOURCE, self.report("inc_works", "inc_wraps")), ["inc_works", "inc_wraps"])

    def test_empty_report_is_a_failure(self):
        with self.assertRaisesRegex(RuntimeError, "ran 0 of 2 declared tests"):
            build.require_all_tests_ran(self.SOURCE, {"success": True, "tests": []})
        with self.assertRaisesRegex(RuntimeError, "ran 0 of 2 declared tests"):
            build.require_all_tests_ran(self.SOURCE, {"success": True})

    def test_source_without_tests_is_a_failure(self):
        with self.assertRaisesRegex(RuntimeError, "declares no tests"):
            build.require_all_tests_ran("fn inc 1:\n  (w+ $0 1)\n", {"success": True, "tests": []})

    def test_a_missing_or_failed_test_is_a_failure(self):
        with self.assertRaisesRegex(RuntimeError, r"not run: \['inc_wraps'\]"):
            build.require_all_tests_ran(self.SOURCE, self.report("inc_works"))
        with self.assertRaisesRegex(RuntimeError, "test suite failed"):
            build.require_all_tests_ran(self.SOURCE, self.report("inc_works", "inc_wraps", status="failed"))
        with self.assertRaisesRegex(RuntimeError, "test suite failed"):
            build.require_all_tests_ran(self.SOURCE, self.report("inc_works", "inc_wraps", success=False))

    def test_the_repository_suite_declares_tests(self):
        source = (ROOT / "tests/adamant_tests.bfc").read_text()
        names = [line.split()[1].rstrip(":") for line in source.splitlines() if line.startswith("test ")]
        self.assertGreaterEqual(len(names), 8)
        self.assertEqual(build.require_all_tests_ran(source, self.report(*names)), sorted(names))


if __name__ == "__main__":
    unittest.main(verbosity=2)
