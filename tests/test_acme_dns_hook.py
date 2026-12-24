#!/usr/bin/env python3
"""tools/acme_dns_cloudflare.py with a stand-in `cf` and `dig`; nothing leaves the machine. Run:
    python3 tests/test_acme_dns_hook.py
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
HOOK = ROOT / "tools/acme_dns_cloudflare.py"
NAME, VALUE, OTHER = "_acme-challenge.www.example.com", "A" * 43, "B" * 43

FAKE = r'''#!%s
import json, os, pathlib, sys
home = pathlib.Path(__file__).parent
db, args = home / "zone.json", sys.argv[1:]
records = json.loads(db.read_text())
with (home / "log").open("a") as log:
    print(pathlib.Path(sys.argv[0]).name, *args, file=log)
value_of = lambda flag: args[args.index(flag) + 1]
if pathlib.Path(sys.argv[0]).name == "dig":
    if "NS" in args:
        print("one.example.net.\ntwo.example.net.")
    else:
        late = home / "late"            # the second server is one question behind
        if args[-1] == "@two.example.net." and late.exists():
            late.unlink()
            sys.exit(9)
        for r in records:
            if r["type"] == "TXT" and r["name"] == args[-3]:
                print(r["content"])
    sys.exit()
assert args[:2] == ["dns", "records"] and value_of("--zone") == "example.com"
if (home / "signed-out").exists():
    sys.exit("not signed in")
if args[2] == "list":
    print(json.dumps([r for r in records if r["type"] == value_of("--type") and r["name"] == value_of("--name-exact")]))
elif args[2] == "create":
    db.write_text(json.dumps(records + [{"id": f"new{len(records)}", **json.loads(value_of("--body"))}]))
elif args[2] == "delete":
    assert "--force" in args
    db.write_text(json.dumps([r for r in records if r["id"] != args[3]]))
''' % sys.executable


class Hook(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        for name in ("cf", "dig"):
            (self.home / name).write_text(FAKE)
            (self.home / name).chmod(0o700)
        self.before = [{"id": "a", "type": "A", "name": "www.example.com", "content": "192.0.2.1"},
                       {"id": "t", "type": "TXT", "name": NAME, "content": f'"{OTHER}"'}]
        (self.home / "zone.json").write_text(json.dumps(self.before))

    def run_hook(self, *args: str, zone: str = "example.com") -> subprocess.CompletedProcess:
        env = {**os.environ, "PATH": f"{self.home}{os.pathsep}{os.environ['PATH']}"}
        return subprocess.run([sys.executable, "-B", str(HOOK), "--zone", zone, *args], env=env, capture_output=True, text=True, timeout=60)

    def zone(self) -> list[dict]:
        return json.loads((self.home / "zone.json").read_text())

    def test_adds_waits_for_every_server_and_removes_only_its_own(self):
        (self.home / "late").touch()
        p = self.run_hook("add", NAME, VALUE)
        self.assertEqual((p.returncode, p.stderr), (0, ""))
        self.assertFalse((self.home / "late").exists())
        self.assertEqual([r["content"] for r in self.zone() if r["type"] == "TXT"], [f'"{OTHER}"', f'"{VALUE}"'])
        self.assertEqual(self.run_hook("add", NAME, VALUE).returncode, 0)
        self.assertEqual(len(self.zone()), 3, "a second add made a second record")
        self.assertEqual(self.run_hook("remove", NAME, VALUE).returncode, 0)
        self.assertEqual(self.zone(), self.before)
        self.assertEqual(self.run_hook("remove", NAME, VALUE).returncode, 0, "nothing to remove is not an error")

    def test_refuses_everything_else(self):
        for name, value, zone in (("www.example.com", VALUE, "example.com"), ("_acme-challenge.example.org", VALUE, "example.com"), ("_acme-challenge.badexample.com", VALUE, "example.com"),
                                  (NAME, "short", "example.com"), (NAME, "v=spf1 " + "x" * 36, "example.com"), (NAME + "\n", VALUE, "example.com")):
            with self.subTest(name=name, value=value):
                for op in ("add", "remove"):
                    self.assertEqual(self.run_hook(op, name, value, zone=zone).returncode, 1)
        self.assertEqual(self.zone(), self.before)
        self.assertFalse((self.home / "log").exists(), "asked Cloudflare about a refused name")

    def test_says_when_cloudflare_refuses(self):
        (self.home / "signed-out").touch()
        p = self.run_hook("add", NAME, VALUE)
        self.assertEqual(p.returncode, 1)
        self.assertIn("not signed in", p.stderr)


if __name__ == "__main__":
    unittest.main()
