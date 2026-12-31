"""Parts of an allowance: a task that writes only below certain paths, and what it gives to others without the right ADMIN (kernel rows 35 and 64)."""
from __future__ import annotations

from harness import check
from test_code import OWNER, Machine

READ, WRITE, COMMIT, CONNECT, ADMIN, SIGN = 1, 2, 8, 32, 64, 256
WEB, KV, FACTOTUM, NET = 1, 2, 8, 16


def mint(m: Machine, token: str = OWNER, **more) -> dict:
    return m.ask("factotum", token, op="mint_cap", **more)


def put(m: Machine, token: str, name: str) -> dict:
    """Write and publish a file or a record"""
    if name.startswith("/kv/"):
        return m.ask("kv_put", token, key=name[4:], value="1", commit=True)
    return m.ask("put_file", token, path=name.removeprefix("/web"), content="x", commit=True)


def allowed(m: Machine, token: str, yes=(), no=()) -> None:
    for name in yes:
        r = put(m, token, name)
        check(r.get("ok") and r.get("durable"), f"{name} should be open: {r}")
    for name in no:
        before = m.ask("kv_scan" if name.startswith("/kv/") else "list_files")
        r = put(m, token, name)
        check(not r.get("ok") and r["status"] in (401, 403, 404) and m.ask("kv_scan" if name.startswith("/kv/") else "list_files") == before, f"{name} should be closed: {r}")


def lead(m: Machine, write, seals: int = 3, **more) -> tuple[str, int]:
    r = mint(m, **{"ns_mask": WEB | KV | FACTOTUM, "rights": READ | WRITE | COMMIT, "write": write, "budget": {"seals": seals, "writes": 100, "bytes": 100000}, **more})
    check(r.get("ok"), f"no lead: {r}")
    return r["token"], r["id"]


def test_r01_several_paths():
    m = Machine()
    t, n = lead(m, ["/web/prices/", "/kv/price/", "/kv/s*"])
    allowed(m, t, ("/web/prices/a.html", "/kv/price/a", "/kv/stock", "/kv/s"), ("/web/price.html", "/web/pricesx", "/kv/prices", "/kv/a", "/web/index.html", "/kv/x\nprice/a"))
    row = next(c for c in m.ask("factotum", op="list_caps")["caps"] if c["principal"] == n)
    check(row["write"] == ["/web/prices/", "/kv/price/", "/kv/s*"], f"what the table says: {row}")
    check(put(m, t, "/kv/a")["write"] == row["write"], "the refusal does not say where it may write")
    one, k = lead(m, "/kv/price/")
    check(next(c for c in m.ask("factotum", op="list_caps")["caps"] if c["principal"] == k)["write"] == "/kv/price/", "one path is a text")
    m.reboot()
    allowed(m, t, ("/web/prices/b.html", "/kv/stock"), ("/web/index.html", "/kv/a"))
    allowed(m, one, ("/kv/price/a",), ("/kv/stock", "/web/prices/b.html"))
    for bad in ([], [""], ["/kv/a", 5], ["/kv/a", "/dump/0/"], ["/kv/a", "web/x"], ["/kv/a\n/kv/b"], "/kv/a\n/kv/b", {"to": "/kv/a"}, 7, None, ["/kv/" + c * 30 for c in "abcd"], [["/kv/a"]]):
        r = mint(m, ns_mask=3, rights=11, write=bad)
        check(not r.get("ok"), f"write {bad!r} was accepted: {r}")
    for rights, ns in ((ADMIN | 11, 11), (4 | 11, 3), (16 | 11, 3), (128 | 11, 3 | 128), (11, 3 | 32), (11, 3 | 64), (11, 3 | 128)):
        check(mint(m, ns_mask=ns, rights=rights, write=["/kv/a", "/kv/b"])["error"] == "condition_without_effect", f"a right that goes around the paths: {rights} on {ns}")
    check(mint(m, ns_mask=WEB | KV | NET, rights=READ | WRITE | CONNECT, write="/kv/a").get("ok"), "work on other machines is no way around the paths")
    check(mint(m, ns_mask=3, rights=128 | 11, write=["/web/code/", "/kv/a"]).get("ok"), "what a module promises is below its path")


def test_r02_what_is_given_is_within_what_one_has():
    m = Machine()
    t, n = lead(m, ["/web/prices/", "/kv/price/"], seals=4)
    a = mint(m, t, ns_mask=KV, rights=READ | WRITE | COMMIT, write="/kv/price/eu/", budget={"writes": 3, "bytes": 900})
    b = mint(m, t, ns_mask=WEB | KV, rights=READ | WRITE | COMMIT, budget={"writes": 5, "bytes": 900})
    c = mint(m, t, path="/kv/price/us/", rights=READ | WRITE | COMMIT, budget={"writes": 5, "bytes": 900})
    check(a.get("ok") and b.get("ok") and c.get("ok"), f"a lead without ADMIN can't give parts: {a} {b} {c}")
    allowed(m, a["token"], ("/kv/price/eu/x",), ("/kv/price/x", "/kv/price/us/x", "/web/prices/x", "/kv/other"))
    allowed(m, b["token"], ("/kv/price/x", "/web/prices/x"), ("/kv/other", "/web/index.html"))        # names no paths, so it has those of its maker
    allowed(m, c["token"], ("/kv/price/us/x",), ("/kv/price/x", "/kv/other", "/web/prices/x"))
    for more in ({"write": "/kv/p*"}, {"write": "/kv/pric*"}, {"write": ["/kv/price/a", "/kv/other"]}, {"write": "/web/"}, {"write": ["/web/prices/", "/web/index.html"]}):
        r = mint(m, t, ns_mask=3, rights=11, budget={"writes": 1, "bytes": 90}, **more)
        check(r.get("error") == "condition_without_effect", f"more than its maker writes: {more} {r}")
    wide = mint(m, t, ns_mask=255, rights=511, budget={"writes": 1, "bytes": 90})
    check(wide.get("ok") and wide["rights"] == 11 and wide["ns_mask"] == 11, f"rights grow on the way down: {wide}")
    check(mint(m, t, ns_mask=3, rights=1)["error"] == "budget_spent", "more seals than its maker gave it")
    check(mint(m, a["token"], ns_mask=2, rights=1).get("error") and not mint(m, a["token"], ns_mask=2, rights=1).get("ok"), "a helper without places makes a seal")
    check(mint(m, t, ns_mask=2, rights=1, budget={"writes": 1000})["ok"] is False, "more writes than it has")


def test_r03_a_lead_ends_its_own_and_nothing_else():
    m = Machine()
    t, n = lead(m, "/kv/price/")
    other, o = lead(m, "/kv/stock/")
    a = mint(m, t, ns_mask=KV, rights=11, budget={"writes": 5, "bytes": 900})
    far = mint(m, other, ns_mask=KV, rights=11, budget={"writes": 5, "bytes": 900})
    ask = lambda token, **kw: m.ask("factotum", token, **kw)
    check([c["principal"] for c in ask(t, op="list_caps")["caps"]] == [n, a["id"]], "it sees others' seals")
    for number in (far["id"], o, 1, 15, 99):
        check(ask(t, op="revoke_cap", principal=number)["error"] == "no_such_task" and ask(t, op="give", principal=number, budget={"writes": 1})["error"] == "no_such_task", f"{number} is not one of its own")
    check(ask(t, op="give", principal=a["id"], budget={"writes": 2}).get("ok"), "it can't give more to its helper")
    for op in ({"op": "journal"}, {"op": "settle", "number": 1, "state": "void"}, {"op": "revoke_all"}):
        check(m.mcp("factotum", op, token=t).status == 403, f"{op} needs more than places for others")
    before = m.task("resume", t)["task"]["left"]
    check(ask(t, op="revoke_cap", principal=a["id"])["ended"] == 1 and m.mcp("kv_put", {"key": "price/x", "value": "1"}, token=a["token"]).status == 401, "an ended helper still acts")
    after = m.task("resume", t)["task"]["left"]
    check(after["seals"] == before["seals"] + 1 and after["writes"] > before["writes"], f"what it had left does not come back: {before} {after}")
    # without places, or limited to a path, nothing of this
    for more in ({"budget": {"writes": 5}}, {"budget": {"seals": 0}}, {"path": "/kv/price/", "budget": {"seals": 3}}):
        s = mint(m, **{"ns_mask": KV if "path" in more else 11, "rights": 11, **more})
        check(s.get("ok") and [m.mcp("factotum", {"op": op, "ns_mask": 2, "rights": 1, "principal": 1}, token=s["token"]).status for op in ("mint_cap", "list_caps", "revoke_cap", "give")] == [403] * 4, f"{more} can make seals")
    m.reboot()
    check(mint(m, t, ns_mask=KV, rights=11, budget={"writes": 5, "bytes": 900}).get("ok"), "gone with a restart")


def test_r04_an_order_and_its_recipients_stay_apart():
    m = Machine()
    m.ask("kv_put", key="to/a", value="shop a", commit=True)
    order = {"to": "/kv/to/", "max": 400, "unit": "USD"}
    base = {"ns_mask": 11, "rights": 11 | SIGN, "order": order, "budget": {"seals": 2, "writes": 50, "bytes": 9000, "orders": 3, "amount": 900}}
    for bad in (["/kv/notes/", "/kv/to/a"], ["/kv/t*"], ["/web/x", "/kv/to/"]):
        check(mint(m, **{**base, "write": bad})["error"] == "condition_without_effect", f"it writes its own recipients: {bad}")
    r = mint(m, **{**base, "write": ["/kv/notes/", "/web/shop/"]})
    check(r.get("ok"), f"apart from its recipients: {r}")
    t = r["token"]
    h = mint(m, t, **{**base, "order": {**order, "max": 300}, "budget": {"writes": 5, "bytes": 900, "orders": 1, "amount": 300}})
    check(h.get("ok") and h["order"]["max"] == 300, f"a part of its orders: {h}")
    buy = lambda token, name, amount: m.ask("factotum", token, op="order", id=name, to="/kv/to/a", amount=amount, what="pens")
    check(buy(h["token"], "x", 301)["error"] == "more_than_allowed" and buy(h["token"], "x", 300).get("new") and buy(h["token"], "y", 1)["error"] == "budget_spent", "a helper orders beyond its part")
    allowed(m, h["token"], ("/kv/notes/a",), ("/kv/to/a", "/kv/to/b"))
    check(mint(m, t, **{**base, "order": {**order, "max": 500}, "budget": {"writes": 5}}).get("error") == "condition_without_effect", "a larger order than its maker may place")
    check(buy(t, "z", 400).get("new") and buy(t, "zz", 201)["error"] == "budget_spent", "parts and rest come to more than the allowance")


def test_r05_a_lead_adopts_what_its_helper_tried():
    m = Machine()
    t, _ = lead(m, ["/web/shop/", "/kv/stock/"])
    h = mint(m, t, ns_mask=3, rights=3, branch=True, budget={"writes": 9, "bytes": 900},
             goal={"text": "One lamp less", "checks": [{"tool": "adamant_kv_get", "arguments": {"key": "stock/lamp"}, "has": '"value":"8"'}]})
    check(h.get("ok"), f"no helper with a branch: {h}")
    check(m.ask("kv_put", h["token"], key="stock/lamp", value="8")["branch"]["kept"] and m.ask("put_file", h["token"], path="/shop/lamp.html", content="8 left")["branch"]["kept"], "the branch")
    check(not m.ask("kv_put", h["token"], key="other", value="8").get("ok"), "a branch goes beyond the paths")
    seen = m.task("check", h["token"])
    b = seen["branch"]
    r = m.task("adopt", t, principal=h["id"], version=b["version"], generation=b["generation"])
    check(seen["passed"] and r.get("ok") and m.ask("kv_get", key="stock/lamp")["value"] == "8", f"not adopted: {seen} {r}")


def test_r07_nothing_is_adopted_beside_a_service_that_nobody_committed():
    """Adopting publishes the volume as it is, and a service that somebody has deployed and not committed is in it: it would be published without a check"""
    m = Machine()
    h = mint(m, OWNER, rights=3, ns_mask=3, branch=True, budget={"writes": 5, "bytes": 900})
    token, task = h["token"], h["id"]
    m.ask("kv_put", token, key="a", value="1")
    m.ask("configure", cache_mode=1)
    b = m.task("changes", principal=task)["branch"]
    adopt = lambda b: m.task("adopt", principal=task, version=b["version"], generation=b["generation"])
    check(adopt(b).get("error") == "uncommitted_changes" and m.ask("kv_get", key="a")["found"] is False, "it was adopted, and the setting with it")
    check(m.ask("rollback")["dropped"] == 0 and adopt(b).get("error") == "uncommitted_changes", "a rollback drops drafts, and a setting is none")
    m.ask("commit")
    m.task("rebase", token)
    b = m.task("changes", principal=task)["branch"]
    check(adopt(b).get("ok") and m.ask("kv_get", key="a")["value"] == "1", "committed, and still not adopted")


def test_r06_long_lists_of_paths():
    m = Machine()
    paths = [f"/kv/list{i}/" for i in range(10)] + ["/web/page/"]        # 120 bytes with the line ends
    check(len("\n".join(paths)) == 120, f"{len(chr(10).join(paths))}")
    check(mint(m, ns_mask=3, rights=11, write=[*paths, "/kv/"])["error"] == "no_such_condition", "more than 120 bytes")
    t, n = lead(m, paths)
    allowed(m, t, ("/kv/list0/a", "/kv/list9/a", "/web/page/x"), ("/kv/list/a", "/kv/listA/a", "/web/x"))
    h = mint(m, t, ns_mask=3, rights=11, write=[paths[9], paths[3]], budget={"writes": 5, "bytes": 900})
    allowed(m, h["token"], ("/kv/list3/a",), ("/kv/list4/a", "/web/page/x"))
    # orders for several recipients, and parts of those
    for k in ("a", "b", "c", "d"):
        m.ask("kv_put", key=f"to/{k}", value=f"shop {k}", commit=True)
    base = {"ns_mask": KV | FACTOTUM, "rights": READ | SIGN, "budget": {"orders": 9, "amount": 900, "seals": 2, "writes": 90, "bytes": 90000}}
    s = mint(m, **base, order={"to": ["/kv/to/a", "/kv/to/c"], "max": 100, "unit": "USD"})
    check(s.get("ok") and next(c for c in m.ask("factotum", op="list_caps")["caps"] if c["principal"] == s["id"])["order"]["to"] == ["/kv/to/a", "/kv/to/c"], f"several recipients: {s}")
    buy = lambda token, to: m.ask("factotum", token, op="order", id=f"x{to}", to=f"/kv/to/{to}", amount=10, what="pens")
    check([buy(s["token"], k).get("ok") for k in "abcd"] == [True, False, True, False], "recipients that are not on the list")
    small = {**base, "budget": {"orders": 1, "amount": 100, "writes": 9, "bytes": 900}}
    c = mint(m, s["token"], **small, order={"to": "/kv/to/c", "max": 50, "unit": "USD"})
    check(c.get("ok") and not buy(c["token"], "a").get("ok") and buy(c["token"], "c").get("ok"), f"one of them: {c}")
    check(mint(m, s["token"], **small, order={"to": ["/kv/to/c", "/kv/to/b"], "max": 50, "unit": "USD"})["error"] == "condition_without_effect", "a recipient that its maker may not order from")
    check(mint(m, **{**base, "ns_mask": 11, "rights": 11 | SIGN}, write="/kv/to/c", order={"to": ["/kv/to/a", "/kv/to/c"], "max": 1, "unit": "USD"})["error"] == "condition_without_effect", "it writes its second recipient")
    for bad in ([], ["/web/x"], ["/kv/to/a", "/web/x"], ["/kv/to/a", 1], "/web/x"):
        check(mint(m, **base, order={"to": bad, "max": 1, "unit": "USD"})["error"] == "no_such_condition", f"recipients {bad}")
    m.reboot()
    check(buy(s["token"], "c").get("ok") and not buy(s["token"], "b").get("ok"), "gone with a restart")
