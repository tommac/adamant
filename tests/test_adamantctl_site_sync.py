#!/usr/bin/env python3
"""Offline test for what `adamantctl site-sync` selects for upload (standard library only, no network).

    python3 tests/test_adamantctl_site_sync.py
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import adamantctl  # noqa: E402


class SiteSyncSelection(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.work = Path(self._tmp.name).resolve()
        self.site = self.work / "site"
        (self.site / "assets").mkdir(parents=True)
        (self.site / "index.html").write_text("<h1>hi</h1>")
        (self.site / "assets/site.css").write_text("body{}")

    def tearDown(self):
        self._tmp.cleanup()

    def test_hidden_entries_are_left_out(self):
        (self.site / ".env").write_text("SECRET=1")
        (self.site / ".git").mkdir()
        (self.site / ".git/config").write_text("x")
        (self.site / ".well-known").mkdir()
        (self.site / ".well-known/security.txt").write_text("Contact: mailto:security@example.org")
        files, hidden = adamantctl.site_sync_files(self.site)
        self.assertEqual([rel for rel, _ in files], ["/.well-known/security.txt", "/assets/site.css", "/index.html"])
        self.assertEqual(hidden, ["/.env", "/.git"])

    def test_symlink_out_of_the_site_is_refused(self):
        (self.work / "private.txt").write_text("not for the web")
        os.symlink(self.work / "private.txt", self.site / "leak.txt")
        with self.assertRaisesRegex(ValueError, "symbolic link, which may resolve outside the site directory"):
            adamantctl.site_sync_files(self.site)

    def test_missing_directory(self):
        with self.assertRaisesRegex(ValueError, "does not exist"):
            adamantctl.site_sync_files(self.work / "nope")


if __name__ == "__main__":
    unittest.main(verbosity=2)
