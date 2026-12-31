"""The tools for agents (wasm/act.bfc): adamant_look, adamant_do and adamant_run. An act is done as a whole or not at all, it is held against what its
author has been shown, and nobody gets by it what the single calls would not give them."""
from __future__ import annotations

import json
import re

import box
from harness import check
from test_code import OWNER, Machine as Bench

ALL = {"ns_mask": 3, "rights": 11}
CENTS = """!bf2 cents
; Euros and cents as cents
fn cents(I I)->I ? (& (& (>= $0 0) (<= $0 1000000)) (& (>= $1 0) (< $1 100))) ! (>= $ret 0):(+ (* $0 100) $1)
test two_euros:(assert (== (@cents 2 5) 205))
"""


class Machine(Bench):
    def seal(self, *args, **more) -> str:
        if args:
            return super().seal(*args, **more)
        r = self.ask("factotum", more.pop("by", OWNER), op="mint_cap", **{**ALL, **more})
        check(r.get("ok"), f"no seal: {r}")
        self.last = r["id"]
        return r["token"]

    def text(self, tool: str, token: str, **args) -> str:
        r = self.ask(tool, token, **args)
        return r["text"] if set(r) == {"text"} else json.dumps(r)

    def look(self, token: str, *names, **more) -> str:
        return self.text("look", token, **({"names": list(names)} if names else {}), **more)

    def do(self, token: str, **act) -> str:
        return self.text("do", token, **act)

    def value(self, name: str) -> str | None:
        """What is published under that name"""
        r = self.ask("get_file", path=name) if name.startswith("/") else self.ask("kv_get", key=name)
        return r.get("content") if name.startswith("/") else r.get("value") if r.get("found", True) else None

    def generation(self) -> int:
        return self.ask("status")["generation"]


def done(r: str, *parts: str) -> str:
    check(r.startswith("Done") and all(p in r for p in parts), f"not done, or not said: {r}")
    return r


def refused(r: str, *parts: str) -> str:
    check(r.startswith("Nothing was done") and all(p in r for p in parts), f"done, or refused without {parts}: {r}")
    return r


def test_a01_look_shows_what_there_is_and_what_it_is_called():
    m = Machine()
    done(m.do(OWNER, write={"/shop/a.html": "one\ntwo\n", "/shop/b.html": "beta", "price/lamp": "30", "price/desk": "100", "/long": "x" * 9000 + "\n" + "é" * 20000}))
    s = m.seal(goal="Sell lamps")
    r = m.look(s)
    check('You are seal' in r and '"Sell lamps"' in r and 'price/lamp: "30"' in r and "/shop/a.html" in r and "bytes" in r, f"the beginning: {r[:1500]}")
    r = m.look(s, "/shop/a.html", "price/*", "/shop/", "nothing/here")
    f = re.search(r"<(\w{4}) /shop/a\.html>\none\ntwo\n</\1>", r)
    check(f and 'price/desk: "100"' in r and 'price/lamp: "30"' in r and '/shop/b.html: "beta"' in r and "nothing/here: nothing" in r, f"{r}")
    g = re.search(r"<(\w{4}) /shop/a\.html>", m.look(s, "/web/shop/a.html"))
    check(g and g[1] != f[1], "the mark is the same every time, so a text can hold it")
    check(m.look(s, "/kv/price/lamp") == 'price/lamp: "30"', "the long name of a record")
    a = m.look(s, "/long")
    cut = int(re.search(r'"skip": (\d+)', a)[1])
    b = m.look(s, "/long", skip=cut)
    whole = re.search(r">\n(.*)\n</", a, re.S)[1] + re.search(r">\n(.*)\n</", b, re.S)[1]
    check(whole == "x" * 9000 + "\n" + "é" * 20000 or '"skip"' in b, f"a long text in parts: {len(whole)}")
    r = m.look(s, find="TWO|bet")
    check("/shop/a.html:2: two" in r and "/shop/b.html:1: beta" in r and "price" not in r, f"finding: {r}")
    done(m.do(s, write={"seen/a": "1", "/seen.html": "1", "/long": None}))
    past = m.look(s, history=True)
    check("just now: published /long removed, /seen.html, seen/a" in past, f"history: {past}")
    done(m.do(s, write={f"many/{i:02}": "x" for i in range(20)}))
    check("published many/00, many/01" in m.look(s, history=True) and "..." in m.look(s, history=True), "a long list of names")
    check("rights" in m.look(s, about="rights") and "kv_put {" in m.look(s, about="calls"), "more about it")


def test_a02_everything_together_or_nothing():
    m = Machine()
    s = m.seal(write=["/kv/a/", "/web/a/"])
    g = m.generation()
    done(m.do(s, write={"/a/x": "one two\n", "a/n": "1"}, edit={"/a/x": [["two", "2"], ["", "three\n"]]}, note="half way"), "/a/x", "a/n", "one 2\nthree")
    check(m.value("/a/x") == "one 2\nthree\n" and m.value("a/n") == "1" and m.generation() == g + 1, f"one act is {m.generation() - g} commits")
    check("half way" in m.look(s), "the note")
    for bad, why in (({"write": {"a/n": "2", "b/n": "2"}}, "b/n"), ({"write": {"a/n": "2"}, "edit": {"/a/x": [["four", "4"]]}}, "not in it"), ({"write": {"a/n": "2"}, "edit": {"/a/none": [["", "4"]]}}, "nothing that you may read"),
                     ({"write": {"a/n": "2"}, "edit": {"/a/x": [["e", "E"]]}}, "more than once"), ({"write": {"a/n": "2", "/a/x": None, "/a/y": 7}}, "/a/y"), ({"write": {"a/n": "2"}, "order": [{"to": "a/shop", "amount": 1, "for": "x"}]}, "order"),
                     ({"write": {"a/n": "2"}, "give": [{"for": "more", "write": ["b/"]}]}, "access"), ({"write": {"a/n": "2"}, "end": [999]}, "999"), ({"write": {"a/n": "2"}, "from": ["a/typo"]}, "a/typo")):
        refused(m.do(s, **bad), why, "k")
        check(m.value("a/n") == "1" and m.value("/a/x") == "one 2\nthree\n" and m.value("b/n") is None and m.generation() == g + 1, f"a part of {bad} was done")
        check(not m.ask("list_files", s, source="staged").get("files") and not m.ask("kv_scan", s, source="staged").get("records"), f"a draft is left of {bad}")
    done(m.do(s, write={"/a/x": None, "a/n": "2"}), "/a/x removed")
    m.reboot()
    check(m.value("/a/x") is None and m.value("a/n") == "2", "not there after a power cut")
    check("unknown" in m.do(s, writes={"a/n": "3"}) and "alone" in m.do(s, write={"a/n": "3"}, calls=[{"do": "commit"}]), "arguments that are none")
    m.ask("kv_put", s, key="a/d", value="draft")
    check("drafts" in m.do(s, write={"a/n": "4"}) and m.value("a/n") == "2" and m.value("a/d") is None, "an act publishes older drafts too")


def test_a03_told_once_of_what_has_changed():
    m = Machine()
    m.do(OWNER, write={"a": "1", "b": "1", "c": "1", "secret": "1"})
    s, t = m.seal(), m.seal()
    m.look(s, "a", "b")
    r = m.do(s, write={"c": "2"})
    check(r.startswith("Nothing was done yet") and 'c: "1"' in r and "k1" in r and m.value("c") == "1", f"a text that was never read is replaced: {r}")
    done(m.do(t, edit={"a": [["1", "one"]]}))
    r = m.do(s, use=["k1"])
    check(r.startswith("Nothing was done yet") and 'a: "one"' in r and m.value("c") == "1", f"it rests on what has changed: {r}")
    done(m.do(s, use=["k2"]), "c")
    check(m.value("c") == "2" and "No act" in m.do(s, use=["k2"]), "done twice")
    # what it was not made from does not matter
    done(m.do(t, edit={"b": [["1", "two"]]}))
    done(m.do(s, write={"d": "made of a"}, **{"from": ["a"]}))
    r = m.do(s, write={"d": "again"})
    check(r.startswith("Nothing was done yet") and 'b: "two"' in r, f"without from everything counts: {r}")
    # corrected beside use
    done(m.do(s, use="k3" if "k3" in r else re.search(r"k\d+", r)[0], write={"e": "more"}), "d", "e")
    check(m.value("d") == "again" and m.value("e") == "more", "the kept act and its correction")
    # somebody else's kept act
    r = m.do(s, write={"c": "3"}, edit={"c": [["x", "y"]]})
    check("No act" in m.do(t, use=[re.search(r"Kept as (k\d+)", r)[1]]), "the act of another seal")


def test_a04_a_new_session_has_read_nothing():
    m = Machine()
    m.do(OWNER, write={"a": "1"})
    s = m.seal(goal="Count")
    m.look(s, "a")
    hello = lambda token: json.loads(m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}, token, True, {"Content-Type": "application/json"})[2])["result"]["instructions"]
    r = hello(s)
    check("Where you stand" in r and '"Count"' in r and "a" in r and len(r) <= 2048 and "drafts" not in r, f"{r}")
    check(m.do(s, write={"a": "2"}).startswith("Nothing was done yet"), "a new session replaces what it has not read")
    m.reboot()
    check(m.do(s, write={"a": "2"}).startswith("Nothing was done yet"), "a restart makes the machine forget what was shown, and it says nothing")
    check("owner" in hello(OWNER) and "Where you stand" not in hello(OWNER), "the owner")
    tools = json.loads(m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}, s, True, {"Content-Type": "application/json"})[2])["result"]["tools"]
    check([t["name"] for t in tools] == ["adamant_look", "adamant_do", "adamant_run"] and set(tools[1]["inputSchema"]["properties"]) == {"write", "edit", "from", "note", "use", "keep"}, f"{[(t['name'], list(t['inputSchema']['properties'])) for t in tools]}")
    size = len(json.dumps(tools))
    check(size < 5500, f"the list has {size} bytes")
    full = m.seal(budget={"seals": 2, "writes": 5, "bytes": 1000, "steps": 0})
    tools = json.loads(m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}, full, True, {"Content-Type": "application/json"})[2])["result"]["tools"]
    check([t["name"] for t in tools] == ["adamant_look", "adamant_do"] and "give" in tools[1]["inputSchema"]["properties"] and "calls" not in tools[1]["inputSchema"]["properties"], f"{tools}")


def buyer(m: Machine, **more) -> str:
    return m.seal(ns_mask=11, rights=267, write=["/web/", "/kv/note/"], order={"to": "/kv/shop/", "max": 60, "unit": "USD"}, budget={"writes": 40, "bytes": 100000, "orders": 8, "amount": 200, "seals": 3}, **more)


def test_a05_orders():
    m = Machine()
    m.do(OWNER, write={"shop/a": "shop a", "shop/b": "shop b"})
    s, t = buyer(m), buyer(m)
    done(m.do(s, order=[{"to": "shop/a", "amount": 50, "for": "ink"}], write={"note/s": "ordered ink"}), "50", "shop/a")
    left = lambda token: m.task("resume", token)["task"]["left"]["amount"]
    check(left(s) == 150, f"{left(s)} left of 200")
    refused(m.do(s, order=[{"to": "shop/a", "amount": 50, "for": "ink"}], write={"note/s": "again"}), "already")
    check(m.value("note/s") == "ordered ink" and left(s) == 150, "the same order twice")
    done(m.do(s, order=[{"to": "shop/a", "amount": 50, "for": "ink, a second box"}]))
    refused(m.do(s, order=[{"to": "shop/a", "amount": 61, "for": "paper"}, {"to": "shop/b", "amount": 1, "for": "pens"}]), "61")
    refused(m.do(s, order=[{"to": "shop/b", "amount": 60, "for": "pens"}, {"to": "shop/b", "amount": 60, "for": "paper"}]), "budget")
    check(left(s) == 100, f"orders of an act that was refused are held: {left(s)}")
    check("o1" in m.look(s) and "50" in m.look(s, "o1") and "to shop/a for" not in m.look(t), "who sees the orders of whom")
    # the owner sees both, and is told before ordering there too
    r = m.do(OWNER, order=[{"to": "shop/a", "amount": 5, "for": "tea"}])
    check(r.startswith("Nothing was done") and ("ink" in r or "order" in r), f"{r}")


def test_a06_helpers():
    m = Machine()
    m.do(OWNER, write={"shop/a": "shop a", "note/x": "1"})
    s = buyer(m)
    r = done(m.do(s, give=[{"for": "count pens", "write": ["note/pens/"], "hours": 2}, {"for": "buy pens", "write": ["note/buy"], "order": {"to": ["shop/"], "max": 20, "total": 30}}]), "key of seal", "count pens")
    keys = re.findall(r"nobody else: (\S+)", r)
    check(len(keys) == 2, f"{r}")
    a, b = keys
    check('"count pens"' in m.look(a) and "order nothing" in m.look(a) and "note/pens/" in m.look(a), f"what the helper is told: {m.look(a)[:600]}")
    done(m.do(a, write={"note/pens/n": "7"}))
    refused(m.do(a, write={"note/x": "7"}), "note/x")
    refused(m.do(a, order=[{"to": "shop/a", "amount": 1, "for": "x"}]))
    done(m.do(b, order=[{"to": "shop/a", "amount": 20, "for": "pens"}]))
    refused(m.do(b, order=[{"to": "shop/a", "amount": 20, "for": "more pens"}]), "budget")
    r = m.look(s)
    check("Helper: seal" in r and '"buy pens"' in r and "pens" in r, f"the maker sees nothing of it: {r[:1500]}")
    number = int(re.search(r'seal (\d+) for "buy pens"', r)[1])
    done(m.do(s, end=[number]))
    check(m.mcp("look", {}, b).http == 401, "it goes on to act")
    refused(m.do(s, give=[{"for": "all", "write": ["shop/"]}]))
    for more in ({}, {"compute": True}, {"write": ["note/"]}):
        k = re.search(r"nobody else: (\S+)", done(m.do(OWNER, give=[{"for": "x", **more}])))[1]
        check(re.search(r"compute \(600000 ms left\)", m.look(k)), f"a helper of the owner with {more} has no bound: {m.look(k)[:300]}")


def test_a07_what_was_made_from_what():
    m = Machine()
    m.do(OWNER, write={"price/a": "1", "price/b": "2", "word": "w"})
    s, t = m.seal(), m.seal(ns_mask=3, rights=11, write=["/kv/price/", "/kv/word"])
    m.look(s, "price/*")
    done(m.do(s, write={"sum": "3", "/sum.html": "three", "other": "x"}, **{"from": {"sum": ["price/*"], "/sum.html": ["sum"]}}))
    check("STALE" not in m.look(s), "nothing has changed yet")
    m.look(t, "price/*")
    done(m.do(t, write={"price/c": "4"}))
    r = m.look(s, "sum", "/sum.html", "other")
    check(re.search(r"sum, STALE: made from price/\*, changed since: \"3\"", r) and r.count("STALE") == 1, f"{r}")
    m.reboot()
    check("STALE" in m.look(s, "sum"), "a restart loses it")
    done(m.do(s, write={"sum": "7"}, **{"from": ["price/*"]}))
    r = m.look(s)
    check(re.search(r"/sum.html, STALE: made from sum, changed since", r) and r.count("STALE") == 1, f"{r}")
    # somebody who can't read the source learns nothing about it
    only = m.seal(ns_mask=1, rights=1)
    r = m.look(only, "/sum.html")
    check("STALE" in r and "something that you may not read" in r and "from sum" not in r, f"{r}")


def test_a08_code_and_what_it_promises():
    m = Machine()
    s = m.seal(rights=43, budget={"steps": 200000, "writes": 60, "bytes": 1000000})
    done(m.do(s, write={"/code/cents.bfc": CENTS, "/price.html": "2.05"}), "checked", "proven")
    check(m.text("run", s, module="cents", **{"with": [[1, 2], [3, 4], [0, 0]]}) == "cents(1, 2) = 102\ncents(3, 4) = 304\ncents(0, 0) = 0", "three results")
    wrong = CENTS.replace(":(+ (* $0 100) $1)", ":(+ (* $0 10) $1)")
    refused(m.do(s, write={"/code/cents.bfc": wrong, "/price.html": "wrong"}), "did not pass")
    weaker = CENTS.replace(" ! (>= $ret 0)", "").replace("(* $0 100)", "(* $0 10)").replace("test two_euros:(assert (== (@cents 2 5) 205))\n", "")
    r = refused(m.do(s, edit={"/code/cents.bfc": [[CENTS, weaker]], "/price.html": [["2.05", "0.25"]]}))
    check("You may change" not in r and m.value("/price.html") == "2.05" and "102" in m.text("run", s, module="cents", **{"with": [[1, 2]]}), f"a weaker promise: {r}")
    refused(m.do(s, use=[re.search(r"Kept as (k\d+)", r)[1]]))
    done(m.do(s, edit={"/code/cents.bfc": [[":(+ (* $0 100) $1)", ":(+ $1 (* 100 $0))"]]}))
    # whoever was given UPGRADE is told once what the module will not promise any more
    apart = m.seal(rights=171, write=["/web/code/other.bfc", "/kv/a"])
    m.look(apart, "/code/cents.bfc")
    r = refused(m.do(apart, write={"/code/cents.bfc": weaker}))
    check("You may change" not in r and "not_yours" in r or "publish" in r or "write" in r, f"a module that is not below its paths: {r}")
    u = m.seal(rights=171, write=["/web/code/", "/web/price.html", "/kv/a"], budget={"steps": 200000, "writes": 60, "bytes": 1000000})
    m.look(u, "/code/cents.bfc")
    r = refused(m.do(u, write={"/code/cents.bfc": weaker}), "You may change")
    done(m.do(u, use=[re.search(r"Kept as (k\d+)", r)[1]]))
    check(m.text("run", u, module="cents", each="1..3").startswith("cents(1)"), "each")
    r = m.text("run", u, module="cents", **{"with": [[1, 2]]})
    check(r == "cents(1, 2) = 12", f"the new edition: {r}")
    check("not_accepted" in m.text("run", u, module="nothing"), "a module that is not there")
    # what the prover can't settle is not accepted, but its text may be put there by whoever wants that
    r = refused(m.do(s, write={"/code/exact.bfc": CENTS.replace("cents", "exact").replace("(>= $ret 0)", "(== $ret (+ (* $0 100) $1))")}, **{"from": []}), "did not pass", "not accepted", "prover can't show")
    check(m.value("/code/exact.bfc") is None, "it was published")
    done(m.do(s, use=[re.search(r"Kept as (k\d+)", r)[1]]))
    check("not_accepted" in m.text("run", s, module="exact", **{"with": [[1, 2]]}) and "exact" in m.value("/code/exact.bfc"), "it runs without having been accepted")


def test_a09_what_an_act_can_not_do():
    m = Machine()
    m.do(OWNER, write={"/pub/a": "1", "/hid/b": "hidden", "k": "1"})
    r = m.ask("factotum", op="mint_cap", path="/web/pub/", rights=11, ns_mask=1)
    check(r.get("ok"), f"{r}")
    s = r["token"]
    for seen in (m.look(s), m.look(s, "/*"), m.look(s, "/hid/b"), m.look(s, find="hidden"), m.look(s, "k"), m.look(s, history=True)):
        check("hid/b:" not in seen.replace("/hid/b: nothing", "") and "hidden" not in seen, f"it sees what is outside of its path: {seen}")
    refused(m.do(s, write={"/hid/b": "2"}))
    refused(m.do(s, edit={"/hid/b": [["hidden", "2"]]}))
    refused(m.do(s, write={"/pub/a2": "2"}, **{"from": ["/hid/b"]}), "nothing that you may read")
    reader = m.seal(rights=1)
    refused(m.do(reader, write={"k": "2"}))
    drafts = m.seal(rights=3)
    refused(m.do(drafts, write={"n": "2"}))
    check(m.value("k") == "1" and m.value("n") is None and m.value("/hid/b") == "hidden", "something was written")
    for tool, args in (("do", {"write": {"k": "3"}}), ("look", {}), ("run", {"module": "x"})):
        r = m.mcp(tool, args, "nobody-at-all")
        check(r.http == 401 and r.error and m.value("k") == "1", f"without a credential: {r}")
    # a refusal stands in the records of the machine, whoever asks for it with an act
    before = m.ask("status", full=True)
    refused(m.do(reader, write={"k": "2"}))
    check("403" in json.dumps(m.ask("audit_logs")) and before, "a refused act leaves no trace")


def test_a10_only_to_see_what_it_would_do():
    m = Machine()
    m.do(OWNER, write={"a": "1"})
    s = m.seal()
    g = m.generation()
    m.look(s, "a")
    r = m.do(s, write={"a": "2"}, keep=True)
    check("This would be" in r and "Kept as k1" in r and m.value("a") == "1" and m.generation() == g, f"{r}")
    check('"a": "2"' in m.look(s, "k1") and "k1" in m.look(s), "the kept act can be looked at")
    done(m.do(s, use=["k1"]))
    check(m.value("a") == "2", "it was done")


def test_a11_in_a_branch():
    m = Machine()
    m.do(OWNER, write={"/a": "1", "n": "1"})
    s = m.seal(branch=True)
    m.look(s, "/a")
    r = m.do(s, write={"/a": "2", "m": "3"})
    check(r.startswith("Done in your branch") and m.value("/a") == "1" and m.value("m") is None and '"2"' in m.look(s, "/a"), f"{r}")
    seen = m.task("check", principal=m.last)
    r = m.task("adopt", principal=m.last, version=seen["branch"]["version"], generation=seen["branch"]["generation"])
    check(r.get("ok") and m.value("/a") == "2" and m.value("m") == "3", f"{seen} {r}")


def test_a12_as_many_names_as_the_machine_has_places():
    m = Machine()
    gone = {f"/{n}": None for n in (f["path"].strip("/") for f in m.ask("list_files")["files"])}
    r = refused(m.do(OWNER, write=gone))
    done(m.do(OWNER, use=[re.search(r"Kept as (k\d+)", r)[1]]))
    world = {**{f"/part/{i:03}.html": f"part {i}" for i in range(128)}, **{f"part/{i:03}": str(i) for i in range(64)}}
    done(m.do(OWNER, write=world))
    check(m.value("/part/127.html") == "part 127" and m.value("part/063") == "63", "all of them are there")
    s = m.seal()
    names = [n for n in world if n[-6] == "1" or n[-1] == "1"]
    m.look(s, *names)
    done(m.do(s, write={n: "new" for n in names}))
    check(all(m.value(n) == "new" for n in (names[0], names[-1])) and m.value("/part/000.html") == "part 0", f"an act with {len(names)} names")
    before = m.generation()
    r = m.do(OWNER, write={f"part/{i}": "x" for i in range(300)})
    check("Invalid JSON-RPC" in r and m.generation() == before, f"more names than a request can have: {r[:200]}")


def test_a13_nothing_is_left_out_in_silence():
    """An argument of the wrong kind, one that nobody knows, one that is missing: the act is refused as a whole, and what stands beside it is not published either."""
    m = Machine()
    done(m.do(OWNER, write={"t": "abc", "supplier/a": "ed25519:" + "0" * 64}))
    order, give = {"to": "supplier/a", "amount": 5, "for": "ink"}, {"for": "a helper"}
    wrong = {
        "order": [order, "ink", 5, True, [{**order, "amount": "5"}], [{**order, "for": 7}], [{**order, "to": ["supplier/a"]}], [{**order, "ttl": 3}], [order, {"to": "supplier/a", "amount": 5}], [None], ["ink"]],
        "give": [give, "x", [{**give, "write": "/a/"}], [{**give, "write": [7]}], [{**give, "reads": ["/a"]}], [{**give, "compute": "yes"}], [{**give, "hours": "2"}], [{"write": ["/a/"]}],
                 [{**give, "order": ["supplier/"]}], [{**give, "order": {"to": ["supplier/"], "max": 3}}], [{**give, "order": {"to": "supplier/", "total": 3}}], [None]],
        "edit": [["t"], "t", {"t": "abc"}, {"t": ["a", "b"]}, {"t": [["a"]]}, {"t": [["a", "b", "c"]]}, {"t": [["a", 7]]}, {"t": []}, {"t": None}],
        "from": [7, True, [7], [None], {"new": 7}, {"new": None}, {"other": ["t"]}],
        "end": [16, "16", ["16"], [None], [1.5]],
        "note": [7, ["x"], {"text": "x"}, True],
        "keep": ["yes", 1, ["true"]],
        "use": [1, {"k1": True}, "k9", ["k9"]],
        "go_on": ["yes"],
        "wrote": [{"a": "b"}]}
    seals, generation = len(m.ask("factotum", op="list_caps")["caps"]), m.generation()
    for name, values in wrong.items():
        for v in values:
            r = m.do(OWNER, write={"new": "1"}, **{name: v})
            check(not r.startswith("Done") and m.value("new") is None and m.value("t") == "abc", f"{name}: {v}: {r}")
    for v in (["a"], "a", {"a": 7}, {"a": ["b"]}):
        check("othing was done" in (r := m.do(OWNER, write=v)) and m.value("a") is None, f"write: {v}: {r}")
    check(m.generation() == generation and len(m.ask("factotum", op="list_caps")["caps"]) == seals, "something was done all the same")
    for v in ({"names": "t"}, {"names": [7]}, {"find": ["a"]}, {"history": "yes"}, {"skip": "5"}, {"skip": -1}, {"about": 1}, {"name": "t"}):
        check('"status": 400' in (r := m.look(OWNER, **v)), f"look {v}: {r[:300]}")
    done(m.do(OWNER, write={"new": "1"}, order=None, give=None, edit=None, note=None, keep=None, end=None, **{"from": None}))      # null is the same as not given
    check(m.value("new") == "1", "null stands for nothing")
