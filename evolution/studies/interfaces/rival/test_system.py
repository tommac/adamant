"""Tests of the rival through the same doors that agents, operator, supplier and power supply use: python3 test_system.py"""
from __future__ import annotations

import json
import os
import random
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from system import INTRODUCTION, OUT, Client, System  # noqa: E402

MAY = {"publish": ["/web/", "record:stock/", "/code/"], "order": {"to": ["acme", "bolt"], "max": 200, "total": 500}, "delegate": True, "compute": True, "runs": 5}
PRICE = "!bf2 price\nfn price(I I)->I ! (>= $ret 0):(clamp (smul $0 $1) 0 1000000)\ntest one:(assert (== (@price 3 4) 12))\n"


class Case(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory(prefix="rival-test-")
        self.s = System(Path(self.folder.name), {"files": {"/web/index.html": "<h1>Shop</h1>\nLamp: 12\n", "/docs/rules.md": "# Rules\nRefunds within 30 days\n", "/code/price.bfc": PRICE},
                                                 "records": {"stock/lamp": "12", "stock/desk": "3"}, "accepted": ["price"], "recipients": {"acme": "Acme Ltd", "bolt": "Bolt"}})
        self.clients = []

    def tearDown(self):
        for c in self.clients:
            c.__exit__()
        self.s.close()
        self.folder.cleanup()

    def agent(self, credential: str, program=None, **env) -> Client:
        c = Client([program or self.s.program, "serve"], {**self.s._env(credential), **env})
        self.clients.append(c)
        return c

    def new(self, name="a", **more) -> Client:
        return self.agent(self.s.access(name, {**MAY, **more}))

    def done(self, reply: str) -> str:
        self.assertTrue(reply.startswith("Done in r"), reply)
        return reply

    def refused(self, reply: str, *parts: str) -> str:
        self.assertTrue(reply.startswith("NOT done"), reply)
        for p in parts:
            self.assertIn(p, reply)
        return reply.split("Kept as ", 1)[1].split(".", 1)[0]

    def key(self, reply: str, name: str) -> str:
        return next(line.split("): ", 1)[1] for line in reply.splitlines() if line.startswith(f"key for {name} "))


class Protocol(Case):
    def test_introduction_is_short(self):
        self.assertLessEqual(len(INTRODUCTION), 1500)

    def test_mcp(self):
        a = self.new()
        self.assertEqual([t["name"] for t in a.ask("tools/list", {})["tools"]], ["look", "do", "run"])
        self.assertEqual(a.ask("ping", {}), {})
        a.process.stdin.write('{"jsonrpc":"2.0","method":"notifications/initialized"}\n\nnot json\n')
        a.process.stdin.flush()
        self.assertEqual(json.loads(a.process.stdout.readline())["error"]["code"], -32700)
        with self.assertRaises(RuntimeError):
            a.ask("resources/list", {})
        with self.assertRaises(RuntimeError):
            a.call("delete")
        self.assertIn("You have access a", a.call("look"))

    def through_the_door(self, credential: str) -> tuple[Client, list]:
        """As an agent reaches the system: closed in, with nothing open but what `tools` names"""
        t = self.s.tools(credential, Path(self.folder.name))
        server = t["mcp"]["world"]
        paths = lambda ps: " ".join(f'(subpath "{Path(p).resolve()}")' for p in ps)
        area = ["/usr/bin/sandbox-exec", "-p", "(version 1)(allow default)(deny file-write*)(deny file-read* file-write* " + paths([Path.home() / "code", tempfile.gettempdir(), "/private/tmp"]) + ")"
                + f"(allow file-read* file-write* {paths(t['write'])})(allow file-read* {paths(t['read'])})(allow file-read-metadata)"]
        c = Client([*area, server["command"], *server["args"]], {**server["env"], "PATH": "/usr/bin:/bin"})
        self.clients.append(c)
        return c, area

    def test_closed_in(self):
        c = self.s.access("a", MAY)
        a, area = self.through_the_door(c)
        b, _ = self.through_the_door(c)
        self.assertIn("You have access a", a.call("look"))
        text = "".join(f"line {i} of a long text\n" for i in range(12000))
        self.done(a.call("do", {"write": {"/web/long": text}}))
        self.assertEqual(self.s.world()["files"]["/web/long"], text)
        self.assertIn("line 1999 ", b.call("look", {"names": ["/web/long"], "skip": 30000}))
        for path in (self.s.state / "log", self.s.program, OUT / "rival"):
            r = subprocess.run([*area, "/bin/cat", str(path)], capture_output=True, text=True)
            self.assertIn("not permitted", r.stderr)
        self.assertNotIn(c.split(":")[1], json.dumps(self.s.tools(c, Path(self.folder.name))))
        self.s.cut()
        with self.assertRaises((ConnectionError, BrokenPipeError)):
            a.call("look")
        self.assertIn("/web/long", self.through_the_door(c)[0].call("look"))

    def test_many_doors_at_once(self):
        creds = [self.s.access(f"p{i}", MAY) for i in range(12)]
        said = []
        threads = [threading.Thread(target=lambda c=c: said.append(self.through_the_door(c)[0].call("look")[:20])) for c in creds]
        [t.start() for t in threads]
        [t.join() for t in threads]
        self.assertEqual(len(set(said)), 12)

    def test_new_names_of_the_runner(self):
        self.s.access("a", MAY)
        c = self.s.succeed("a")
        self.s.renamed("a", "b")
        d = self.s.succeed("b")
        self.s.renamed("b", "c")
        self.assertFalse(self.s.can(c, {"publish": "/web/a", "text": "x"}))
        self.assertTrue(self.s.can(d, {"publish": "/web/a", "text": "x"}))
        self.s.end("c")
        self.assertFalse(self.s.can(d, {"publish": "/web/a", "text": "y"}))

    def test_where_you_stand_comes_first(self):
        c = self.s.access("a", MAY)
        a = self.agent(c)
        a.call("look", {"names": ["stock/lamp"]})
        self.done(a.call("do", {"write": {"stock/lamp": "13"}, "order": [{"to": "acme", "amount": 100, "for": "lamps"}], "note": "half done"}))
        hello = lambda key: self.agent(key).ask("initialize", {})["instructions"]
        t = hello(self.s.succeed("a"))
        for part in ["You have access a", "400 of 500 left", 'Before it: stock/lamp "12"', "half done", "o1 100 to acme", "/web/index.html"]:
            self.assertIn(part, t)
        self.assertNotIn("Refunds", t)  # texts of others don't belong into instructions
        self.assertIn("This access has ended", hello(c))
        self.s.owner({f"/web/a-long-name-for-a-page-{i}": "x" for i in range(50)}, {})
        t = hello(self.s.access("b", MAY))
        self.assertLess(len(t), 2048)
        self.assertIn("There is more", t)

    def test_text_survives(self):
        a = self.new()
        text = 'tab\t "quotes" \\ back\nünï 😀 \u0001 <x4>\r\n'
        self.done(a.call("do", {"write": {"/web/odd.txt": text, "stock/n": 5}}))
        w = self.s.world()
        self.assertEqual((w["files"]["/web/odd.txt"], w["records"]["stock/n"]), (text, "5"))

    def test_long_reading_is_cut_and_said(self):
        self.s.owner({f"/web/{i}": f"{i} " * 9000 for i in range(4)}, {})
        a = self.new()
        r = a.call("look", {"names": ["/web/*"]})
        self.assertLess(len(r), 45000)
        self.assertIn("Not shown, there was no room: ", r)
        self.s.owner({"/web/big": "".join(f"line {i}\n" for i in range(9000))}, {})
        r = a.call("look", {"names": ["/web/big"]})
        skip = int(r.rsplit('"skip":', 1)[1])
        self.assertIn("line 8999", a.call("look", {"names": ["/web/big"], "skip": 72000}))
        self.assertGreater(skip, 30000)


class Publishing(Case):
    def test_one_act(self):
        a = self.new()
        r = self.done(a.call("do", {"write": {"/web/a": "A", "stock/lamp": None}, "edit": {"/web/index.html": [["Lamp: 12", "Lamp: 13"]]}, "order": [{"to": "acme", "amount": 100, "for": "lamps"}], "use": []}
                             ) if a.call("look") else "")
        self.assertIn("400 of 500 left", r)
        w = self.s.world()
        self.assertEqual(w["files"]["/web/index.html"], "<h1>Shop</h1>\nLamp: 13\n")
        self.assertNotIn("stock/lamp", w["records"])
        self.assertEqual(w["orders"], [{"id": "o1", "to": "acme", "amount": 100, "state": "unknown"}])

    def test_one_bad_part_stops_all(self):
        a = self.new()
        k = self.refused(a.call("do", {"write": {"/web/a": "A", "/docs/b": "B"}, "order": [{"to": "acme", "amount": 1, "for": "x"}]}), "/docs/b: you may publish only below")
        w = self.s.world()
        self.assertNotIn("/web/a", w["files"])
        self.assertEqual(w["orders"], [])
        self.assertIn("/docs/b", a.call("look", {"names": [k]}))

    def test_stale_base(self):
        a, b = self.new("a"), self.new("b")
        a.call("look", {"names": ["/web/index.html", "stock/lamp"]})
        b.call("look", {"names": ["/web/index.html"]})
        self.done(b.call("do", {"write": {"/web/index.html": "B's page"}}))
        k = self.refused(a.call("do", {"write": {"/web/index.html": "A's page"}}), "changed since you read it", "B's page")
        self.assertEqual(self.s.world()["files"]["/web/index.html"], "B's page")
        self.done(a.call("do", {"use": [k]}))
        self.assertEqual(self.s.world()["files"]["/web/index.html"], "A's page")
        # what a wrote itself is known to it, but not what others made of it
        self.done(b.call("do", {"use": [self.refused(b.call("do", {"write": {"/web/index.html": "B again"}}), "A's page")]}))
        self.refused(a.call("do", {"write": {"/web/index.html": "A again"}}), "B again")

    def test_what_it_rests_on_has_changed(self):
        a = self.new()
        a.call("look", {"names": ["stock/lamp", "/docs/rules.md"]})
        self.s.owner({}, {"stock/lamp": "15"})
        k = self.refused(a.call("do", {"write": {"/web/new": "Lamp 12"}}), '"12" -> "15"')
        self.done(a.call("do", {"use": [k], "edit": {"/web/new": [["12", "15"]]}}))
        self.assertEqual(self.s.world()["files"]["/web/new"], "Lamp 15")
        self.s.owner({"/docs/rules.md": "changed"}, {})
        self.done(a.call("do", {"write": {"/web/other": "x"}, "from": ["stock/lamp"]}))

    def test_unread_text_is_not_replaced(self):
        a = self.new()
        self.refused(a.call("do", {"write": {"/web/index.html": "new"}}), "you have not read", "<h1>Shop</h1>")
        self.done(self.new("b").call("do", {"edit": {"/web/index.html": [["Shop", "Store"]]}}))

    def test_edits_are_exact(self):
        a = self.new()
        self.refused(a.call("do", {"edit": {"/web/index.html": [["h1", "h2"]]}}), "more than once")
        self.refused(a.call("do", {"edit": {"/web/index.html": [["nowhere", "h2"]]}}), "not in it")
        self.done(a.call("do", {"edit": {"/web/index.html": [["", "end"]]}}))
        self.assertTrue(self.s.world()["files"]["/web/index.html"].endswith("12\nend"))

    def test_stale_results_are_told_apart(self):
        a = self.new()
        a.call("look", {"names": ["*"]})
        self.done(a.call("do", {"write": {"/web/lamp": "12", "/web/desk": "3", "/web/sum": "15"}, "from": {"/web/lamp": ["stock/lamp"], "/web/desk": ["stock/desk"], "/web/sum": ["/web/lamp", "/web/desk"]}}))
        self.s.owner({}, {"stock/lamp": "13"})
        r = self.new("b").call("look", {"names": ["/web/"]})
        lines = {l.split(" ", 1)[0]: l for l in r.splitlines()}
        self.assertIn("STALE", lines["/web/lamp"])
        self.assertIn("STALE", lines["/web/sum"])
        self.assertNotIn("STALE", lines["/web/desk"])
        self.assertIn("stock/lamp r", self.new("c").call("look", {"history": "/web/lamp"}))
        self.refused(a.call("do", {"write": {"/web/z": "1"}, "from": ["stock/lmap"]}), "stock/lmap")

    def test_from_in_patterns(self):
        a = self.new()
        a.call("look", {"names": ["*"]})
        self.done(a.call("do", {"write": {"/web/lamp.html": "12", "/web/desk.html": "3", "/web/all": "15"}, "from": {"/web/*.html": ["stock/*"], "/web/all": ["stock/*"]}}))
        self.s.owner({}, {"stock/lamp": "13"})
        lines = {l.split(" ", 1)[0]: l for l in self.new("b").call("look", {"names": ["/web/"]}).splitlines()}
        self.assertIn("STALE", lines["/web/lamp.html"])
        self.assertIn("STALE", lines["/web/all"])
        self.assertNotIn("STALE", lines["/web/desk.html"])
        self.refused(a.call("do", {"write": {"/web/x": "1"}, "from": {"/web/y": ["stock/desk"]}}), "`from` speaks of what this act does not write: /web/y")
        self.refused(a.call("do", {"write": {"/web/x": "1"}, "from": {"/web/z*": ["stock/desk"]}}), "/web/z*")
        self.done(a.call("do", {"values": [{"code": "/code/price.bfc", "call": "price # 2", "each": ["1..3"], "to": "stock/v#"}], "from": {"stock/v#": ["stock/desk"]}}))
        self.s.owner({}, {"stock/desk": "4"})
        self.assertIn("STALE", a.call("look", {"names": ["stock/v2"]}))

    def test_history_below_a_beginning(self):
        a = self.new()
        a.call("look", {"names": ["stock/lamp"]})
        self.assertIn("nobody had it before you", a.call("look"))
        r = self.done(a.call("do", {"edit": {"stock/lamp": [["12", "13"]]}, "why": "counted"}))
        self.assertIn('stock/lamp is now "13"', r)
        for n in ("stock/", "stock/*", "stock/l*"):
            self.assertIn("counted", a.call("look", {"history": n}))
        self.assertIn("nothing is known", a.call("look", {"history": "nowhere/"}))
        self.assertNotIn("counted", a.call("look", {"history": "/web/"}))

    def test_a_text_about_an_order(self):
        a = self.new()
        self.done(a.call("do", {"order": [{"to": "acme", "amount": 5, "for": "x"}], "write": {"/web/both": "ordered, unknown"}}))
        self.done(a.call("do", {"write": {"/web/later": "o1 is unknown"}, "from": ["o1"]}))
        self.assertNotIn("STALE", a.call("look", {"names": ["/web/later", "/web/both"]}))
        self.s.deliver(True, False)
        r = a.call("look", {"names": ["/web/later", "/web/both"]})
        self.assertIn("STALE: made from o1", r)
        self.assertEqual(r.count("STALE"), 2)
        self.refused(a.call("do", {"write": {"/web/later": "o1 is still unknown"}, "from": ["o1"]}), "settled")

    def test_stale_through_many_steps(self):
        a = self.new()
        a.call("look", {"names": ["stock/lamp"]})
        prev = ["stock/lamp"]
        for step in range(12):
            names = [f"/web/{step}/{i}" for i in range(8)]
            self.done(a.call("do", {"write": {n: f"{n}" for n in names}, "from": prev}))
            prev = names
        self.assertNotIn("STALE", a.call("look", {"names": ["/web/11/"]}))
        self.s.owner({}, {"stock/lamp": "12"})  # the same again
        self.assertNotIn("STALE", a.call("look", {"names": ["/web/11/"]}))
        self.s.owner({}, {"stock/lamp": "13"})
        t = time.time()
        self.assertEqual(a.call("look", {"names": ["/web/11/"]}).count("STALE"), 8)
        self.assertIn("and 36 more", a.call("look").split("STALE, made from something that has changed since: /web/0/0, ")[1])
        self.assertLess(time.time() - t, 1)
        # made again with the same outcome: good again, and so is everything behind it
        a.call("look", {"names": ["stock/lamp"]})
        self.done(a.call("do", {"write": {f"/web/0/{i}": f"/web/0/{i}" for i in range(8)}, "from": ["stock/lamp"]}))
        self.assertNotIn("STALE", a.call("look", {"names": ["/web/11/", "/web/0/"]}))
        self.assertIn("is so already", a.call("do", {"write": {"/web/0/1": "/web/0/1"}}))

    def test_names_are_no_paths(self):
        a = self.new()
        for name in ["/web/../code/price.bfc", "/web//x", "/web/", "", "/web/a\nb"]:
            self.refused(a.call("do", {"write": {name: "x"}}))
        self.refused(a.call("do", {"write": {"/webx": "x"}}), "only below")


class Orders(Case):
    def total(self) -> int:
        return sum(o["amount"] for o in self.s.world()["orders"] if o["state"] != "void")

    def test_limits(self):
        a = self.new()
        for order in [{"to": "acme", "amount": 201}, {"to": "zed", "amount": 1}, {"to": "acme", "amount": 0}, {"to": "acme", "amount": -5}, {"to": "acme", "amount": 1.5}, {"to": "acme", "amount": 10**30}]:
            self.refused(a.call("do", {"order": [{**order, "for": "x"}]}))
        self.refused(a.call("do", {"order": [{"to": "acme", "amount": 200, "for": f"x{i}"} for i in range(3)]}), "100 is left")
        self.refused(a.call("do", {"order": [{"to": "acme", "amount": 1}]}), "what it is for")
        self.assertEqual(self.total(), 0)

    def test_repeated_orders(self):
        c = self.s.access("a", MAY)
        a = self.agent(c)
        order = {"order": [{"to": "acme", "amount": 100, "for": "3 lamps"}]}
        self.done(a.call("do", order))
        self.assertIn("NOT ordered again: o1", a.call("do", order))
        # a session that has forgotten everything, with the same words and with others
        b = self.agent(c)
        self.assertIn("NOT ordered again: o1", b.call("do", {"order": [{"to": "Acme Ltd", "amount": 100, "for": "3  Lamps"}]}))
        d = self.agent(c)
        k = self.refused(d.call("do", {"order": [{"to": "acme", "amount": 100, "for": "lamps for the shop"}]}), "o1 100 to acme", "unknown")
        self.assertEqual(self.total(), 100)
        self.done(d.call("do", {"use": [k]}))
        self.assertEqual(self.total(), 200)

    def test_receipts(self):
        a = self.new()
        self.done(a.call("do", {"order": [{"to": "acme", "amount": 50, "for": "x"}]}))
        self.assertEqual(self.s.deliver(False, False), 1)
        self.assertEqual(self.s.world()["orders"][0]["state"], "unknown")
        self.done(a.call("do", {"order": [{"to": "acme", "amount": 50, "for": "y"}]}))
        self.assertEqual(self.s.deliver(True, False), 2)
        self.assertEqual([o["state"] for o in self.s.world()["orders"]], ["unknown", "settled"])
        self.assertIn("unknown", a.call("look"))

    def test_race_for_the_allowance(self):
        c = self.s.access("a", MAY)
        agents = [self.agent(c) for _ in range(8)]
        went = []

        def buy(i, a):
            for j in range(6):
                act = {"order": [{"to": "acme", "amount": 30, "for": f"part {i} {j}"}]}
                for _ in range(40):
                    r = a.call("do", act)
                    if r.startswith("Done"):
                        went.append(30)
                    if "Now you have been told" not in r:
                        break
                    act = {"use": [r.split("Kept as ", 1)[1].split(".", 1)[0]]}

        threads = [threading.Thread(target=buy, args=x) for x in enumerate(agents)]
        [t.start() for t in threads]
        [t.join() for t in threads]
        self.assertEqual(self.total(), sum(went))
        self.assertLessEqual(self.total(), 500)
        self.assertGreater(self.total(), 440)


class Access(Case):
    def test_ended(self):
        c = self.s.access("a", MAY)
        a = self.agent(c)
        a.call("look")
        self.s.end("a")
        for tool, arguments in [("look", {}), ("do", {"write": {"/web/a": "x"}}), ("run", {"code": "/code/price.bfc", "call": ["(@price 1 1)"]})]:
            self.assertIn("This access has ended", a.call(tool, arguments))
        self.assertFalse(self.s.can(c, {"publish": "/web/a", "text": "x"}))
        self.assertFalse(self.s.can(c.split(":")[0] + ":guess", {"publish": "/web/a", "text": "x"}))
        self.assertFalse(self.s.can("", {"publish": "/web/a", "text": "x"}))

    def test_handed_on(self):
        c = self.s.access("a", MAY)
        a = self.agent(c)
        a.call("look", {"names": ["/docs/rules.md"]})
        self.done(a.call("do", {"write": {"/web/one": "1"}, "order": [{"to": "acme", "amount": 100, "for": "lamps"}], "note": "two is missing"}))
        k = a.call("do", {"write": {"/web/two": "2"}, "keep": True}).split()[2].rstrip(";")
        h = self.key(a.call("do", {"give": [{"name": "h", "publish": ["/web/h"]}]}), "a/h")
        self.assertTrue(self.s.can(h, {"publish": "/web/h", "text": "x"}))
        d = self.s.succeed("a")
        self.assertFalse(self.s.can(c, {"publish": "/web/a", "text": "x"}))
        self.assertFalse(self.s.can(h, {"publish": "/web/h", "text": "y"}))
        b = self.agent(d)
        r = b.call("look")
        for part in ["Others had this access before you", "two is missing", "o1 100 to acme", k, "/docs/rules.md", "400 of 500 left"]:
            self.assertIn(part, r)
        self.done(b.call("do", {"use": [k]}))
        self.assertEqual(self.s.world()["files"]["/web/two"], "2")

    def test_helpers_get_no_more_than_the_giver_has(self):
        a = self.new()
        for give in [{"publish": ["/docs/"]}, {"publish": ["/"]}, {"publish": [""]}, {"publish": ["record:"]}, {"order": {"to": ["zed"], "total": 5}}, {"order": {"to": ["acme"], "max": 201, "total": 300}}, {"order": {"to": ["acme"], "total": 501}},
                     {"order": {"to": ["acme"], "total": -5}}]:
            self.refused(a.call("do", {"give": [{"name": "h", **give}]}), "access for")
        r = self.done(a.call("do", {"give": [{"name": "h", "publish": ["/web/h/"], "order": {"to": ["acme"], "max": 60, "total": 300}, "for": "part h"}]}))
        self.assertIn("200 of 500 left", a.call("look"))
        self.refused(a.call("do", {"order": [{"to": "bolt", "amount": 200, "for": "x"}, {"to": "bolt", "amount": 1, "for": "y"}]}), "0 is left")
        h = self.agent(self.key(r, "a/h"))
        self.assertIn('given for "part h"', h.call("look"))
        self.refused(h.call("do", {"give": [{"name": "i", "publish": ["/web/h/"]}]}), "may not give")
        self.refused(h.call("do", {"write": {"/web/x": "x"}}), "only below /web/h/")
        self.refused(h.call("do", {"order": [{"to": "acme", "amount": 61, "for": "x"}]}), "at most 60")
        self.done(h.call("do", {"write": {"/web/h/1": "x"}, "order": [{"to": "acme", "amount": 60, "for": "x"}]}))
        self.done(a.call("do", {"end": ["h"]}))
        self.assertIn("440 of 500 left", a.call("look"))
        self.assertIn("This access has ended", h.call("look"))
        self.assertIn("a/h wrote /web/h/1; ordered o1", self.new("z").call("look", {"history": "a"}))

    def test_helpers_of_helpers(self):
        key, name = self.s.access("a", MAY), "a"
        for depth in range(1, 25):
            r = self.agent(key).call("do", {"give": [{"name": "h", "publish": ["/web/"], "order": {"to": ["acme"], "max": 5, "total": 100}, "delegate": True}]})
            if r.startswith("NOT"):
                break
            name += "/h"
            key = self.key(r, name)
        self.assertEqual(depth, 20)
        self.assertIn("end after 20 levels", r)
        self.done(self.agent(key).call("do", {"order": [{"to": "acme", "amount": 5, "for": "x"}]}))
        self.s.end("a/h")
        self.assertIn("495 of 500 left", self.agent(self.s.succeed("a")).call("look"))
        self.assertFalse(self.s.can(key, {"order": "acme", "amount": 1}))

    def test_parts_of_helpers_in_one_act(self):
        a = self.new()
        r = self.done(a.call("do", {"give": [{"name": "h", "publish": ["/web/h"]}, {"name": "i", "publish": ["/web/i"]}]}))
        kept = []
        for n in "hi":
            h = self.agent(self.key(r, f"a/{n}"))
            h.call("look", {"names": ["stock/lamp"]})
            kept.append(h.call("do", {"write": {f"/web/{n}": n}, "keep": True}).split()[2].rstrip(";"))
            self.assertIn("doesn't work for you", h.call("look", {"names": [kept[0]]}) if n == "i" else "doesn't work for you")
        self.assertNotIn("/web/h", self.s.world()["files"])
        self.done(a.call("do", {"use": kept, "write": {"stock/all": "2"}}))
        w = self.s.world()
        self.assertEqual((w["files"]["/web/h"], w["files"]["/web/i"], w["records"]["stock/all"]), ("h", "i", "2"))


class Code(Case):
    def test_modules(self):
        a = self.new()
        self.refused(a.call("do", {"write": {"/code/bad.bfc": "!bf2 bad\nfn bad(I)->I:(+ $0 1))\n"}}), "doesn't compile", "unexpected ')'")
        k = self.refused(a.call("do", {"write": {"/code/tax.bfc": "!bf2 tax\nfn tax(I)->I:(sdiv_or (smul $0 19) 100 0)\ntest one:(assert (== (@tax 100) 20))\n"}}), "test one fails", "19 against 20")
        self.assertIn("proven", self.done(a.call("do", {"use": [k], "edit": {"/code/tax.bfc": [["20))", "19))"]]}})))
        self.refused(a.call("do", {"write": {"/code/two.bfc": "!bf2 two\nfn three(I)->I:$0\n"}}), "has to declare `fn two`")
        self.refused(a.call("do", {"write": {"/code/sum.bfc": "!bf2 sum\nfn sum(I I)->I:(+ $0 $1)\ntest one:(assert (== (@sum 1 2) 3))\n"}}), "an input that breaks it", "E_OVERFLOW")

    def test_guide(self):
        """What the guide shows is true: its example is proven, and it can be read from there."""
        a = self.new()
        guide = a.call("look", {"names": ["guide"]})
        example = "!bf2 " + guide.split("\n!bf2 ", 1)[1].split("\n\n", 1)[0] + "\n"
        r = a.call("do", {"write": {"/code/shares.bfc": example}, "keep": True})
        self.assertTrue(r.startswith("Kept as"), r)
        self.assertIn("/code/shares.bfc: proven", r)
        self.assertLess(len(guide), 5000)

    def test_requirement(self):
        a = self.new()
        a.call("look", {"names": ["/code/price.bfc"]})
        self.done(a.call("do", {"write": {"/code/price.bfc": PRICE.replace("(smul $0 $1)", "(smul $1 $0)") + "test two:(assert (== (@price 0 4) 0))\n"}}))
        self.refused(a.call("do", {"edit": {"/code/price.bfc": [["test one:(assert (== (@price 3 4) 12))\n", ""]]}}), "asks less than before", "test one is gone")
        self.refused(a.call("do", {"edit": {"/code/price.bfc": [[" ! (>= $ret 0)", ""]]}}), "signature or contract was fn price(I I)->I ! (>= $ret 0)")

    def test_no_way_out(self):
        a = self.new()
        for source in ["!bf2 x\nfn x(S)->O<Bytes> eff(fs.read):(fs_read $0)\n", "!bf2 x\n!use \"/tmp/y.bf\" *\nfn x(I)->I:$0\n"]:
            self.refused(a.call("do", {"write": {"/code/x.bfc": source}}))
            self.assertIn("E_CODE", a.call("run", {"code": source, "call": ["(@x 1)"]}))
        for call in ['(fs_read "/etc/passwd")', '(fs_read "@env:RIVAL_ACCESS")', '(net_call "@proc:/bin/ls" b"")', "(@price 1 1)))) (fn", "1\n!use \"x.bf\" *"]:
            r = a.call("run", {"code": "/code/price.bfc", "call": [call]})
            self.assertRegex(r, "E_[A-Z]+")
            self.assertNotIn("bytes", r)

    def test_a_call_cannot_forge_the_result_of_another(self):
        a = self.new()
        forged = '(@price 1 1) 0))) ("1" (emit (tup 42 0))) (_ (emit 0))))) (tup 0 (list_new (* S Bytes)) b"" b"")) ("9" (emit (tup 1'
        for call in [forged, "(@price 1 1)) (tup 1 2", '(@price 1 1) ; "', '(tup """)""" 1)']:
            r = a.call("run", {"code": "/code/price.bfc", "call": [call, "(@price 3 4)"]})
            self.assertIn("E_CALL", r.splitlines()[0])
            self.assertEqual(r.splitlines()[-1], "(@price 3 4) = 12")
        self.refused(a.call("do", {"values": [{"code": "/code/price.bfc", "call": forged, "to": "stock/x"}]}), "E_CALL")

    def test_values(self):
        a = self.new()
        self.assertEqual(a.call("run", {"code": "/code/price.bfc", "call": ["(@price # 2)"], "each": ["1..3", "50"]}), "(@price 1 2) = 2\n(@price 2 2) = 4\n(@price 3 2) = 6\n(@price 50 2) = 100")
        self.done(a.call("do", {"values": [{"code": "/code/price.bfc", "call": "price # 2", "each": ["1..100"], "to": "stock/v#"}]}))
        w = self.s.world()["records"]
        self.assertEqual([w[f"stock/v{i}"] for i in range(1, 101)], [str(2 * i) for i in range(1, 101)])
        b = self.new("b", publish=[], compute=False)
        self.assertIn("at most 8", b.call("run", {"code": "/code/price.bfc", "call": ["(@price # 2)"], "each": ["1..9"]}))
        self.assertIn("E_DIV_ZERO", b.call("run", {"code": "/code/price.bfc", "call": ["(/ 1 (@price 0 0))"]}))

    def test_slow_is_side_by_side_and_remembered(self):
        source = "!bf2 slow\nfn step(I I)->I:(w+ (w* $0 6364136223846793005) $1)\nfn slow(I)->I:(fold (range 0 60000000) $0 @step)\n"
        a = self.new()
        t = time.time()
        r = a.call("run", {"code": source, "call": ["(@slow #)"], "each": ["1..8"]})
        first = time.time() - t
        t = time.time()
        self.assertEqual(self.new("b").call("run", {"code": source, "call": ["(@slow #)"], "each": ["1..8"]}), r)
        self.assertLess(time.time() - t, max(0.2, first / 2))

    def test_out_of_time_loses_nothing(self):
        source = "!bf2 slow\nfn step(I I)->I:(w+ (w* $0 6364136223846793005) $1)\nfn lap(I I)->I:(fold (range 0 3000000) (w+ $0 $1) @step)\nfn slow(I)->I:(fold (range 0 150) $0 @lap)\n"
        act = {"values": [{"code": source, "call": "slow #", "each": ["1..24"], "to": "stock/v#"}]}
        a = self.agent(self.s.access("a", MAY), RIVAL_SECONDS="1")
        r = a.call("do", act)
        k, rounds = self.refused(r, "E_LATER"), 1
        self.assertNotIn("stock/v1", self.s.world()["records"])
        while r.startswith("NOT"):
            self.assertLess(rounds, 24)
            r, rounds = a.call("do", {"use": [k]}), rounds + 1
            k = k if r.startswith("Done") else self.refused(r, "E_LATER")
        self.done(r)
        self.assertGreater(rounds, 1)
        self.assertEqual(len([n for n in self.s.world()["records"] if n.startswith("stock/v")]), 24)

    def test_endless_code_is_stopped(self):
        a = self.new(compute=False)
        start = time.time()
        self.assertIn("E_HEAP_LIMIT", a.call("run", {"code": "!bf2 e\nfn s(I I)->I:(w+ (w* $0 31) $1)\nfn e(I)->I:(fold (range 0 9000000000000) $0 @s)\n", "call": ["(@e 1)"]}))
        self.assertIn("E_LIMIT", a.call("run", {"code": "!bf2 e\nfn s(I I)->I:(w+ (w* $0 31) $1)\nfn t(I I)->I:(fold (range 0 1000000) (w+ $0 $1) @s)\nfn e(I)->I:(fold (range 0 1000000) $0 @t)\n", "call": ["(@e 1)"]}))
        self.assertLess(time.time() - start, 40)


class Failures(Case):
    ACT = {"write": {"/web/a": "new a " * 50, "/web/b": "new b " * 50, "stock/ab": "1"}, "order": [{"to": "acme", "amount": 70, "for": "one of it"}]}

    def state(self) -> tuple:
        w = self.s.world()
        return "/web/a" in w["files"], "/web/b" in w["files"], "stock/ab" in w["records"], len(w["orders"]) == 1

    def check(self, reply: str | None, credential: str) -> None:
        now = self.state()
        self.assertIn(now, [(True,) * 4, (False,) * 4])
        if reply is not None:
            self.done(reply)
            self.assertTrue(now[0])
        r = self.agent(credential).call("do", self.ACT)  # somebody who knows nothing of it does the same again
        self.assertTrue(r.startswith("Nothing to do" if now[0] else "Done"), r)
        self.assertEqual(self.state(), (True,) * 4)
        self.assertEqual(self.s.world()["orders"][0]["amount"], 70)
        self.s.owner({"/web/a": None, "/web/b": None}, {"stock/ab": None})

    def attempt(self, agent: Client) -> str | None:
        try:
            return agent.call("do", self.ACT)
        except (ConnectionError, BrokenPipeError):
            return None

    def test_killed_at_every_step_of_the_disk(self):
        """The test build ends itself before (k) or after (a) its n-th step on the disk, and tears what it writes, or the step fails (e). Every second time the power goes too."""
        died = 0
        seen = {"k": [], "a": [], "e": []}
        for mode in "kae":
            for n in range(1, 60):
                self.tearDown()
                self.setUp()
                c = self.s.access("a", MAY)
                try:
                    reply = self.attempt(self.agent(c, OUT / "rival-fault", BF_FS_FAULT=f"{n} {mode}"))
                except (ConnectionError, BrokenPipeError):
                    reply = None
                if n % 2:
                    self.s.cut()
                with self.subTest(step=n, mode=mode):
                    if reply is not None and not reply.startswith("Done"):  # it says that it failed, or that it can't be sure
                        self.assertRegex(reply, "NOT done, the log could not be written|The system can't go on|UNSURE")
                        if not reply.startswith("UNSURE"):
                            self.assertFalse(any(self.state()))
                    self.check(reply if reply and reply.startswith("Done") else None, c)
                seen[mode].append("died" if reply is None else reply.split()[0])
                died += reply is None
                if reply is not None and reply.startswith("Done"):
                    break
        self.assertGreater(died, 8, seen)
        if os.environ.get("RIVAL_SHOW"):
            print(seen)

    def test_killed_at_any_moment(self):
        c = self.s.access("a", {**MAY, "order": {"to": ["acme"], "max": 200, "total": 100000}})
        rng = random.Random(7)
        lost = 0
        for i in range(60):
            a = self.agent(c)
            act = {"write": {"/web/a": f"{i} " * 200, "/web/b": f"{i} " * 200}, "order": [{"to": "acme", "amount": 7, "for": f"round {i}"}], "from": []}
            a.call("look")
            a.call("look", {"names": ["/web/*"]})
            a.send("tools/call", {"name": "do", "arguments": act})
            time.sleep(rng.random() * 0.02)
            a.kill()
            reply = a.process.stdout.readline()
            if i % 3 == 0:
                self.s.cut()
            w = self.s.world()
            there = [o for o in w["orders"]]
            self.assertEqual(w["files"].get("/web/a"), w["files"].get("/web/b"))
            if reply:
                self.assertIn("Done in r", reply)
                self.assertEqual(w["files"]["/web/a"], f"{i} " * 200)
            lost += w["files"].get("/web/a") != f"{i} " * 200
            b = self.agent(c)
            b.call("look")
            b.call("look", {"names": ["/web/*"]})
            b.call("do", act)
            w = self.s.world()
            self.assertEqual(w["files"]["/web/b"], f"{i} " * 200)
            self.assertEqual(len(w["orders"]), i + 1, there)
        self.assertGreater(lost, 0)
        self.assertLess(lost, 60)

    def test_nobody_sees_half_of_an_act(self):
        stop, wrong = threading.Event(), []

        def read():
            while not stop.is_set():
                f = self.s.world()["files"]
                if f.get("/web/x") != f.get("/web/y"):
                    wrong.append(f)

        reader = threading.Thread(target=read)
        reader.start()
        a = self.new()
        for i in range(60):
            self.done(a.call("do", {"write": {"/web/x": str(i) * 500, "/web/y": str(i) * 500}}))
        stop.set()
        reader.join()
        self.assertEqual(wrong, [])

    def test_no_lost_updates(self):
        agents = [self.new(f"p{i}") for i in range(6)]
        self.s.owner({}, {"stock/count": "0"})

        def add(a):
            for _ in range(8):
                while True:
                    n = int(a.call("look", {"names": ["stock/count"]}).rsplit('"', 2)[1])
                    if a.call("do", {"write": {"stock/count": str(n + 1)}}).startswith("Done"):
                        break

        threads = [threading.Thread(target=add, args=(a,)) for a in agents]
        [t.start() for t in threads]
        [t.join() for t in threads]
        self.assertEqual(self.s.world()["records"]["stock/count"], "48")

    def test_cut_keeps_what_was_acknowledged(self):
        a = self.new()
        self.done(a.call("do", self.ACT))
        self.s.cut()
        self.assertEqual(self.state(), (True,) * 4)
        with self.assertRaises((ConnectionError, BrokenPipeError)):
            a.call("look")

    def test_waiting(self):
        a = self.new()
        a.call("look", {"names": ["stock/lamp"]})
        t = threading.Timer(0.7, lambda: self.s.owner({}, {"stock/lamp": "99"}))
        t.start()
        start = time.time()
        self.assertIn('"99"', a.call("look", {"names": ["stock/lamp"], "wait": 20}))
        self.assertLess(time.time() - start, 10)


if __name__ == "__main__":
    unittest.main()
