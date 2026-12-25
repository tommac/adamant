#!/usr/bin/env python3
"""A corpus of hostile site trees for tools/site_files.py and the three programs that publish one (M-22).

    python3 tests/test_site_files.py
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import socket
import struct
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import adamantctl  # noqa: E402
import default_fs  # noqa: E402
import mcp_catalog  # noqa: E402
import site_files  # noqa: E402

READERS = {
    "site_files": lambda d: site_files.read_site(d).files,
    "site-sync": lambda d: dict(adamantctl.site_sync_files(d)[0]),
    "image": lambda d: default_fs.load_site_files(d),
}


class Corpus(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(dir="/tmp")  # a short path, for the socket below
        self.addCleanup(self._tmp.cleanup)
        self.work = Path(self._tmp.name).resolve()
        self.site = self.work / "site"
        (self.site / "assets").mkdir(parents=True)
        (self.site / "index.html").write_text("<h1>hi</h1>")
        (self.site / "assets/site.css").write_text("body{}")
        self.secret = self.work / "secret"
        self.secret.write_text("PRIVATE")

    def refused(self, why: str = "") -> None:
        for name, read in READERS.items():
            with self.subTest(reader=name):
                with self.assertRaisesRegex(ValueError, why):
                    read(self.site)

    def test_plain_tree(self):
        want = {"/assets/site.css": b"body{}", "/index.html": b"<h1>hi</h1>"}
        for name, read in READERS.items():
            self.assertEqual(read(self.site), want, name)

    def test_symlink_to_a_file_outside(self):
        os.symlink(self.secret, self.site / "leak.txt")
        self.refused("symbolic link")

    def test_symlink_to_a_directory_outside(self):
        (self.work / "private").mkdir()
        (self.work / "private/key.pem").write_text("PRIVATE")
        os.symlink(self.work / "private", self.site / "docs")
        self.refused("symbolic link")

    def test_symlinks_inside_dangling_relative_and_looping(self):
        for target in ("index.html", "nowhere", "../secret", "loop"):
            with self.subTest(target=target):
                os.symlink(target, self.site / "loop")
                self.refused("symbolic link")
                os.unlink(self.site / "loop")

    def test_hard_link_to_a_file_outside(self):
        os.link(self.secret, self.site / "leak.txt")
        self.refused("hard links")

    def test_special_files(self):
        os.mkfifo(self.site / "pipe")
        self.refused("a pipe")  # and it must not block
        os.unlink(self.site / "pipe")
        sock = socket.socket(socket.AF_UNIX)
        self.addCleanup(sock.close)
        sock.bind(str(self.site / "sock"))
        self.refused("a socket")

    def test_hidden_entries_are_left_out_even_when_they_are_links(self):
        os.symlink(self.secret, self.site / ".env")
        (self.site / "assets/.git").mkdir()
        (self.site / "assets/.git/config").write_text("x")
        (self.site / "assets/.well-known").mkdir()
        (self.site / "assets/.well-known/x").write_text("x")
        (self.site / ".well-known").mkdir()
        (self.site / ".well-known/security.txt").write_text("c")
        site = site_files.read_site(self.site)
        self.assertEqual(sorted(site.files), ["/.well-known/security.txt", "/assets/site.css", "/index.html"])
        self.assertEqual(site.hidden, ["/.env", "/assets/.git", "/assets/.well-known"])

    def test_names_the_machine_would_refuse(self):
        for name in ("a b", "x?y", "x#y", 'x"y', "x\\y", "x%2e", "naïve", "a..b", "tab\there", "new\nline"):
            with self.subTest(name=name):
                (self.site / name).write_text("x")
                self.refused("Site path")
                os.unlink(self.site / name)
        for name in ("mcp", "api", "_adamant", "_b"):
            with self.subTest(name=name):
                (self.site / name).mkdir()
                (self.site / name / "x").write_text("x")
                self.refused("reserved")
                os.unlink(self.site / name / "x")
                (self.site / name).rmdir()

    def test_bounds(self):
        name = "n" * (site_files.MAX_PATH - 1)
        (self.site / name).write_text("x")
        self.assertIn("/" + name, site_files.read_site(self.site).files)
        (self.site / (name + "n")).write_text("x")
        self.refused("the limit is 124")
        os.unlink(self.site / (name + "n"))
        os.unlink(self.site / name)
        for i in range(site_files.MAX_FILES - 2):
            (self.site / f"f{i}").write_text("")
        self.assertEqual(len(site_files.read_site(self.site).files), site_files.MAX_FILES)
        (self.site / "one-more").write_text("")
        self.refused("more than 128 files|exceeding COW_INODE_MAX")

    def test_sizes(self):
        with (self.site / "big").open("wb") as f:
            f.truncate(site_files.MAX_FILE_BYTES + 1)
        self.refused("the limit is|larger than")
        for name in ("big", "big2"):
            with (self.site / name).open("wb") as f:
                f.truncate(site_files.MAX_TOTAL_BYTES // 2 + 1)
        self.refused("larger than")

    def test_depth(self):
        deep = self.site.joinpath(*["d"] * (site_files.MAX_DEPTH + 1))
        deep.mkdir(parents=True)
        self.refused("levels deep")

    def test_a_file_swapped_for_a_link_between_the_checks(self):
        real_stat = os.stat
        victim = self.site / "index.html"

        def swap(path, *args, **kwargs):
            info = real_stat(path, *args, **kwargs)
            if path == "index.html" and victim.is_file() and not victim.is_symlink():
                victim.unlink()
                victim.symlink_to(self.secret)
            return info

        with mock.patch.object(site_files.os, "stat", swap):
            with self.assertRaisesRegex(site_files.SiteError, "symbolic link"):
                site_files.read_site(self.site)

    def test_a_directory_swapped_for_another_between_the_checks(self):
        real_stat = os.stat
        (self.work / "other").mkdir()

        def swap(path, *args, **kwargs):
            info = real_stat(path, *args, **kwargs)
            if path == "assets" and (self.work / "other").exists():
                (self.site / "assets").rename(self.work / "old")
                (self.work / "other").rename(self.site / "assets")
            return info

        with mock.patch.object(site_files.os, "stat", swap):
            with self.assertRaisesRegex(site_files.SiteError, "was replaced"):
                site_files.read_site(self.site)

    def test_a_file_that_grows_while_it_is_read(self):
        real_read = os.read

        def grow(fd, n):
            block = real_read(fd, n)
            if block.startswith(b"<h1>"):
                with (self.site / "index.html").open("ab") as f:
                    f.write(b"more")
            return block

        with mock.patch.object(site_files.os, "read", grow):
            with self.assertRaisesRegex(site_files.SiteError, "changed while"):
                site_files.read_site(self.site)

    def test_the_agent_catalogue_is_read_the_same_way(self):
        (self.site / "agents").mkdir()
        outside = self.work / "catalog.json"
        outside.write_text("[]")
        os.symlink(outside, self.site / "agents/catalog.json")
        with self.assertRaisesRegex(ValueError, "symbolic link"):
            mcp_catalog.emit_mcp_docs_asm(self.work / "docs.S", self.site)
        os.unlink(self.site / "agents/catalog.json")
        self.assertEqual(mcp_catalog.emit_mcp_docs_asm(self.work / "docs.S", self.site)["mcp_docs_count"], 0)

    def test_more_sections_than_the_search_can_score(self):
        with self.assertRaisesRegex(ValueError, "1025 documentation sections"):
            with mock.patch.object(mcp_catalog.site_files, "read_one", return_value=json.dumps([{"id": str(i)} for i in range(1025)]).encode()):
                mcp_catalog.emit_mcp_docs_asm(self.work / "docs.S", self.site)

    def test_question_words_have_no_scores(self):
        docs = [{"id": f"/{i}/", "title": t, "url": f"https://baifai.dev/{i}/", "text": x} for i, (t, x) in enumerate(
            [("Install", "how to install baifai"), ("Loops", "how do i do a loop in baifai, how do i stop it, what is a loop")])]
        out = self.work / "docs.S"
        with mock.patch.object(mcp_catalog.site_files, "read_one", return_value=json.dumps(docs).encode()):
            mcp_catalog.emit_mcp_docs_asm(out, self.site)
        tables = {}
        for part in re.split(r"^(?=\w+:$)", out.read_text(), flags=re.M)[1:]:
            name, body = part.split(":\n", 1)
            tables[name] = bytes(int(x, 16) for x in re.findall(r"0x([0-9a-f]{2})\b", body))
        blob, words = tables["mcp_docs_blob"], {}
        for off, length, _, count, stop, _ in struct.iter_unpack("<6I", tables["mcp_docs_words"]):
            words[blob[off:off + length].decode()] = (count, stop)
        self.assertEqual({w for w, (_, stop) in words.items() if stop}, mcp_catalog.STOP)
        self.assertEqual({w for w, (count, _) in words.items() if not count}, mcp_catalog.STOP)
        self.assertEqual((words["baifai"], words["install"], words["loop"]), ((2, 0), (1, 0), (1, 0)))
        self.assertEqual(len(tables["mcp_docs_postings"]), 8 * sum(count for count, _ in words.values()))

    def test_missing_directory(self):
        for read in READERS.values():
            with self.assertRaisesRegex(ValueError, "does not exist"):
                read(self.work / "nope")


if __name__ == "__main__":
    unittest.main(verbosity=2)
