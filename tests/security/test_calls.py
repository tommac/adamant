"""adamant_do (wasm/calls.bfc): several calls in one message are the same calls one after another, with the same rights, the same budget and
the same refusals, and nobody gets by it what the single calls would not give them. adamant_code op publish is here too."""
from __future__ import annotations

import json

from harness import check
from program import Machine as ProgramMachine
from test_code import ALLOCATE, BASKET, BASKET_SOURCE, OWNER, Machine as Bench, box

READ, WRITE, EXEC, COMMIT = 1, 2, 4, 8


class Machine(ProgramMachine):
    def __init__(self, **more):
        super().__init__(**more)
        self.claim(OWNER)

    def do(self, *calls, token: str = OWNER, **more):
        return self.mcp("do", {"calls": list(calls), **more}, token)

    def one(self, name: str, token: str = OWNER, /, **args):
        return self.mcp(name, args, token)

    def has(self, key: str, token: str = OWNER) -> bool:
        r = self.one("kv_get", token, key=key)
        check(not r.error, f"reading {key}: {r}")
        return r.data.get("found", True)


def call(name: str, **args) -> dict:
    return {"do": name, **args}


def same(a: dict, b: dict) -> bool:
    """Two answers without what differs from call to call"""
    skip = ("uptime_s", "issued_uptime_s", "expires_uptime_s")
    strip = lambda x: {k: strip(v) for k, v in x.items() if k not in skip} if isinstance(x, dict) else [strip(v) for v in x] if isinstance(x, list) else x
    return strip(a) == strip(b)


def test_e01_a_message_is_the_same_as_its_calls():
    """Two machines, one gets the calls by themselves, the other all of them in one message: the same answers, the same volume."""
    calls = [call("put_file", path="/a.txt", content="one\ntwo\n"), call("edit_file", path="/a.txt", old="two", new='"2" \\ é'), call("get_file", path="/a.txt", source="staged"),
             call("kv_put", key="k", value='{"a": [1, "}"], "do": "x"}'), call("kv_get", key="k"), call("commit"), call("kv_scan"), call("list_files", prefix="/a"), call("search", text="2", prefix="/a"),
             call("delete_file", path="/a.txt"), call("list_files", source="staged"), call("rollback"), call("ns_walk", path="/kv"), call("about", topic="adamant_kv_put"), call("snapshot_create")]
    a, b = Machine(), Machine()
    single = [a.one(c["do"], **{k: v for k, v in c.items() if k != "do"}) for c in calls]
    check(all(not r.error for r in single), f"refused: {[r for r in single if r.error]}")
    r = b.do(*calls)
    check(not r.error and r.data["ok"] and r.data["done"] == len(calls) and len(r.data["answers"]) == len(calls), f"{r}")
    for c, x, y in zip(calls, single, r.data["answers"]):
        check(same(x.data, y) if isinstance(x.data, dict) else x.data == y, f"{c['do']}: {x.data} by itself, {y} in a message")
    for ask in (("list_files", {"texts": 9000}), ("kv_scan", {}), ("list_files", {"source": "staged"}), ("kv_scan", {"source": "staged"}), ("ns_walk", {"path": "/dump/0/web/a.txt"})):
        x, y = a.one(ask[0], **ask[1]), b.one(ask[0], **ask[1])
        check(x.error == y.error and same(x.data, y.data), f"{ask}: {x.data} after the calls, {y.data} after the message")
    check(b.one("kv_get", key="k").data["value"] == '{"a": [1, "}"], "do": "x"}', "a value with the name of an argument")
    b.reboot()
    check(b.one("get_file", path="/a.txt").data["content"] == 'one\n"2" \\ é\n', "what a message has committed is gone after a power cut")


def test_e02_nothing_is_done_before_every_call_is_understood():
    m = Machine()
    put = call("put_file", path="/x.txt", content="x", commit=True)
    before, commits = m.digest(), m.state("ST_NVME_COMMITS", 8)
    for bad, says in ((call("nothing"), "unknown_call"), (call("do", calls=[]), "unknown_call"), (call("adamant_do"), "unknown_call"), ({"path": "/x.txt"}, "unknown_call"), (7, "unknown_call"), ([], "unknown_call"),
                      (call(""), "unknown_call"), (call("kv_get", key="a", dry_run=True), "unknown_argument"), (call("kv_get", Key="a"), "unknown_argument")):
        r = m.do(put, bad, put)
        check(r.error and r.data["done"] == 0 and r.data["answers"][0]["error"] == says and r.data["answers"][0]["call"] == 2, f"{bad}: {r.data}")
        check(m.do(put, bad, go_on=True).error, f"go_on lets {bad} through")
    check(m.do(*[put] * 33).data["answers"][0]["error"] == "too_many_calls", "33 calls")
    for args in ({"calls": {}}, {"calls": "x"}, {"calls": 1}, {"call": []}, {"calls": [], "commit": True}):
        r = m.mcp("do", args, OWNER)
        check(r.error, f"{args}: {r}")
    check(m.digest() == before and m.state("ST_NVME_COMMITS", 8) == commits, "a message that was not understood had an effect")
    r = m.do()
    check(not r.error and r.data == {"ok": True, "done": 0, "answers": []}, f"no calls: {r}")
    check(len(m.do(*[call("kv_get", key="a")] * 32, go_on=True).data["answers"]) == 32, "32 calls")


def test_e03_a_refusal_ends_the_message_unless_it_goes_on():
    m = Machine()
    calls = [call("kv_put", key="a", value="1"), call("get_file", path="/none"), call("kv_put", key="b", value="2")]
    r = m.do(*calls)
    check(r.error and r.data["done"] == 1 and len(r.data["answers"]) == 2 and not r.data["ok"], f"{r.data}")
    check(not m.has("b") and m.has("a"), "the wrong calls were made")
    r = m.do(*calls, go_on=True)
    check(not r.error and r.data["ok"] and len(r.data["answers"]) == 3 and m.has("b"), f"{r.data}")


def test_e04_a_message_opens_nothing():
    """What a seal may not do by itself it may not do in a message; the refusals are those of the calls, and nothing has changed."""
    m = Machine()
    check(not m.do(call("put_file", path="/s/x.txt", content="secret"), call("kv_put", key="secret", value="s"), call("commit")).error, "the owner")
    for ns, rights in ((1, READ), (2, READ), (1, READ | WRITE), (3, WRITE), (0, 511), (255, 0), (128, READ), (3, READ | WRITE | COMMIT)):
        seal = m.seal(ns, rights)
        before = m.digest()
        for c in (call("get_file", path="/s/x.txt"), call("kv_get", key="secret"), call("kv_scan"), call("list_files"), call("list_files", texts=9000), call("commit"), call("configure", cache_mode=1), call("snapshot_create"),
                  call("snapshot_restore", slot=0), call("audit_logs"), call("factotum", op="mint_cap", ns_mask=1, rights=1), call("factotum", op="revoke_all"), call("system_power", action="reboot"), call("search", text="secret"),
                  call("node", op="nodes"), call("rollback", principal=1), call("commit", principal=1), call("get_file", path="/s/x.txt", source="staged", principal=1)):
            args = {k: v for k, v in c.items() if k != "do"}
            x = m.one(c["do"], seal, **args)
            r = m.do(c, token=seal)
            y = r.data["answers"][0]
            check(x.error == r.error and (same(x.data, y) or not x.error), f"{ns} {rights} {c}: {x} by itself, {r} in a message")
        check(rights & COMMIT or m.digest() == before, f"{ns} {rights}: something has changed")
    for token in (None, "x" * 40):
        r = m.mcp("do", {"calls": [call("status")]}, token)
        check(r.error or r.status == 401, f"without a credential: {r}")
        check(m.mcp("do", {}, token).error, "the answer without calls")
    limited = m.one("factotum", op="mint_cap", rights=11, path="/web/s/").data["token"]
    r = m.do(call("get_file", path="/s/x.txt"), call("put_file", path="/t.txt", content="x"), token=limited)
    check(r.data["done"] == 1 and r.data["answers"][0]["content"] == "secret", f"a seal for one path: {r.data}")
    r = m.mcp("do", {}, limited).data
    check([f["path"] for f in r["files"]["files"]] == ["/s/x.txt"] and "records" not in r and "secret" in json.dumps(r["files"]), f"where a seal for one path stands: {r}")


def test_e05_a_message_ends_with_its_credential():
    m = Machine()
    put = call("kv_put", key="late", value="x")
    seal = m.seal(3, 11)
    r = m.do(call("kv_put", key="a", value="1"), call("task", op="handoff"), put, token=seal)
    check(r.data["done"] == 2 and len(r.data["answers"]) == 2 and "ended" in r.data["hint"], f"after a handoff: {r.data}")
    new = r.data["answers"][1]["seal"]
    check(m.one("kv_get", seal, key="a").status in (401, 403) or m.one("kv_get", seal, key="a").error, "the old seal still works")
    check(not m.has("late", new), "a call was made with a seal that had ended")
    lead = m.one("factotum", op="mint_cap", ns_mask=11, rights=75).data
    r = m.do(call("factotum", op="revoke_cap", principal=lead["id"]), put, token=OWNER)
    check(r.data["done"] == 2, f"the owner goes on: {r.data}")
    m.one("rollback")
    r = m.do(call("configure", rotate_token="n" * 40, rotate_token_confirm="n" * 40), call("commit"), put)
    check(r.data["done"] <= 2 and not m.has("late", "n" * 40), f"after the owner token was replaced: {r.data}")
    m = Machine()
    seal = m.seal(255, 511)
    r = m.do(call("factotum", op="revoke_all"), put)
    check(r.data["done"] == 2 and m.one("status", seal).data.get("you") is None, f"revoke_all by the owner: {r.data}")
    m.one("rollback")
    r = m.do(call("system_power", action="reboot"), put)
    check(r.data["done"] == 1 and "goes down" in r.data["hint"], f"after a restart was asked for: {r.data}")


def test_e06_each_call_is_paid_for():
    m = Machine()
    r = m.one("factotum", op="mint_cap", ns_mask=3, rights=11, budget={"writes": 3, "bytes": 5000}).data
    seal = r["token"]
    calls = [call("kv_put", key=f"k{i}", value=str(i), commit=True) for i in range(5)]
    r = m.do(*calls, token=seal)
    check(r.error and r.data["done"] == 3 and r.data["answers"][3]["status"] == 402, f"three writes: {r.data}")
    left = m.one("task", seal, op="resume").data["task"]["left"]
    check(left["writes"] == 0, f"{left}")
    check([m.has(f"k{i}") for i in range(5)] == [True] * 3 + [False] * 2, "the records")
    m.reboot()
    check([m.has(f"k{i}") for i in range(5)] == [True] * 3 + [False] * 2 and m.one("task", seal, op="resume").data["task"]["left"]["writes"] == 0, "after a power cut")


def test_e07_long_answers():
    m = Machine()
    big = "é\"\\\n" * 10000
    check(not m.one("put_file", path="/big.txt", content=big, commit=True).error, "a big file")
    r = m.do(*[call("get_file", path="/big.txt")] * 6, call("kv_put", key="a", value="1"))
    long = [a for a in r.data["answers"] if "too_long" in a]
    check(not r.error and r.data["done"] == 7 and 0 < len(long) < 6 and all(a["content"] == big for a in r.data["answers"] if "content" in a), f"{len(long)} of 6 were too long")
    plain = "x" * 120000
    check(not m.one("put_file", path="/plain.txt", content=plain, commit=True).error, "a plain file")
    r = m.do(*[call("get_file", path="/plain.txt")] * 32)
    check(r.data["done"] == 32 and sum(a.get("content") == plain for a in r.data["answers"]) == 29, f"{sum(a.get('content') == plain for a in r.data['answers'])} of 32 answers of 120000 bytes")


def test_e08_a_branch_in_a_message():
    m = Machine()
    r = m.one("factotum", op="mint_cap", ns_mask=3, rights=11, branch=True, budget={"writes": 50, "bytes": 50000}, goal={"text": "x"}).data
    token, task = r["token"], r["id"]
    r = m.do(call("put_file", path="/b.txt", content="b"), call("kv_put", key="b", value="1"), call("get_file", path="/b.txt"), call("task", op="checkpoint", note="half"), call("task", op="check"), token=token)
    check(not r.error and r.data["done"] == 5 and r.data["answers"][2]["content"] == "b", f"{r.data}")
    check(m.one("get_file", path="/b.txt").error and not m.has("b"), "a branch has published something")
    where = m.mcp("do", {}, token).data
    check("half" in json.dumps(where["task"]) and any(f["path"] == "/b.txt" for f in where["files"]["files"]) and "\"b\"" in json.dumps(where["records"]), f"where the branch stands: {where}")
    b = r.data["answers"][4]["branch"]
    r = m.do(call("task", op="adopt", principal=task, version=b["version"], generation=b["generation"]), call("get_file", path="/b.txt"), call("kv_get", key="b"))
    check(r.data["done"] == 3 and r.data["answers"][1]["content"] == "b", f"adopted in a message: {r.data}")
    r = m.one("factotum", op="mint_cap", ns_mask=3, rights=11, branch=True, budget={"writes": 50, "bytes": 50000}, goal={"text": "x"}).data
    r = m.one("task", r["token"], op="try", tool="adamant_do", arguments={"calls": [call("commit")]})
    check(r.error, f"a trial of a message: {r}")


def test_e09_snapshots_in_a_message():
    m = Machine()
    for i in range(3):
        check(m.do(call("put_file", path="/v.txt", content=str(i)), call("commit"), call("snapshot_create")).data["done"] == 3, f"snapshot {i}")
    m.reboot()                                        # from here on none of them is in memory
    r = m.do(call("kv_put", key="n", value="1", commit=True), call("snapshot_restore", slot=0), call("get_file", path="/v.txt"))
    check(r.data["done"] == 3 and r.data["answers"][2]["content"] == "0", f"restored in a message: {r.data}")
    r = m.do(call("snapshot_restore", slot=1), call("snapshot_restore", slot=2), go_on=True)
    check(r.data["answers"][-1].get("error") == "one_snapshot" or r.data["done"] == 2, f"two of them: {r.data}")
    m.reboot()
    check(m.one("get_file", path="/v.txt").data["content"] in ("1", "2"), "after a power cut")


def test_e10_the_workbench_in_a_message():
    m = Bench()
    m.accept(ALLOCATE, box.GOOD)
    run = lambda n, **more: call("code", op="run", module="allocate", arguments=[n, 4, 3], **more)
    r = m.mcp("do", {"calls": [call("kv_put", key="a", value="1", commit=True), run(10), call("kv_put", key="b", value="2", commit=True), run(5), call("commit")]}, OWNER)
    todo, answers = r.data, []
    calls = [run(5), call("commit")]
    check(todo["ok"], f"{todo}")
    while todo.get("state") == "working":              # as an agent would go on: the rest, from the call that is still at work
        done = todo["done"]
        check(len(todo["answers"]) == done + 1 and todo["answers"][-1]["state"] == "working", f"{todo}")
        answers += todo["answers"][:-1]
        rest = [call("kv_put", key="a", value="1", commit=True), run(10), call("kv_put", key="b", value="2", commit=True), run(5), call("commit")][len(answers):]
        m.sim.run_for(0.05)
        todo = m.mcp("do", {"calls": rest}, OWNER).data
    answers += todo["answers"]
    check(len(answers) == 5 and answers[1]["result"] == 4 and answers[3]["ok"], f"{answers}")
    check([m.mcp("kv_get", {"key": k}, OWNER).data["version"] for k in "ab"] == [answers[0]["version"], answers[2]["version"]] == [1, 1], f"a call was made twice: {answers}")
    r = m.mcp("status", {}, m.seal(1, 1)).data
    check("answers" not in json.dumps(r), "the next caller is told something else")
    r = m.mcp("do", {"calls": [call("code", op="run", module="allocate", arguments=[7, 4, 3]), call("status")]}, OWNER).data
    r2 = m.mcp("do", {"calls": [call("kv_get", key="a")]}, m.seal(2, 1)).data
    check(len(r2["answers"]) == 1 and r2["answers"][0]["value"] == "1", f"answers of another message: {r2}")


def test_e11_publish_puts_source_and_module_in_force():
    m = Bench()
    m.accept(ALLOCATE, box.GOOD)
    m.accept(BASKET, BASKET_SOURCE)
    etag = lambda: next(f["etag"] for f in m.ask("list_files", prefix="/code/")["files"] if f["path"] == "/code/allocate.bf")
    before = etag()
    worse = box.GOOD.replace("(if (<= $1 (@free $0 $2)) $1 0)", "$1")
    better = box.GOOD.replace("(if (<= $1 (@free $0 $2)) $1 0)", "(let ((f (@free $0 $2))) (if (> $1 f) 0 $1))")
    check(worse != box.GOOD and better != box.GOOD, "the sources")
    digest = m.digest()
    r = m.code("publish", module="allocate", source=worse)
    check(r["error"] == "checks_failed" and r["modules"][0]["passed"] is False and m.digest() == digest, f"a wrong one: {r}")
    check(m.code("publish", module="nothing", source=better)["error"] == "checks_failed" and m.digest() == digest, "a module without a requirement")
    r = m.code("publish", module="allocate", source=better)
    check(r.get("ok") and [x["module"] for x in r["modules"]] == ["allocate", "basket"] and all(x["passed"] for x in r["modules"]), f"a good one: {r}")
    check(m.ask("get_file", path="/code/allocate.bfc")["content"] == better and etag() != before, "the files")
    check(m.code("run", module="allocate", arguments=[10, 4, 3])["result"] == 4 and m.code("run", module="basket", arguments=[10, 4, 3]).get("ok"), "they run")
    m.reboot()
    check(m.code("run", module="allocate", arguments=[10, 4, 3])["result"] == 4, "after a power cut")
    # A draft of the source counts too, and goes out with it; the requirement on record does not change
    m.ask("put_file", path="/code/allocate.bfc", content=box.GOOD)
    m.ask("kv_put", key="note", value="with it")
    r = m.code("publish", module="allocate")
    check(r.get("ok") and m.ask("get_file", path="/code/allocate.bfc")["content"] == box.GOOD and m.ask("kv_get", key="note")["value"] == "with it", f"from a draft: {r}")
    weak = m.branch({"module": "allocate"})[0]
    check(m.code("publish", weak, module="allocate", source=better)["error"] == "in_a_branch", "a branch publishes")


def test_e12_publish_needs_what_its_steps_need():
    m = Bench()
    m.accept(ALLOCATE, box.GOOD)
    better = box.GOOD.replace("(if (<= $1 (@free $0 $2)) $1 0)", "(let ((f (@free $0 $2))) (if (> $1 f) 0 $1))")
    for ns, rights in ((1, READ | WRITE), (1, READ | COMMIT), (2, 511), (0, 511), (1, READ)):
        seal = m.seal(ns, rights)
        digest = m.digest()
        r = m.code("publish", seal, module="allocate", source=better)
        check(not r.get("ok") and m.digest() == digest, f"{ns} {rights}: {r}")
    for where in ("/web/code/basket.bfc", "/web/code/allocate.bf"):
        other = m.ask("factotum", op="mint_cap", rights=11, ns_mask=1, write=where)["token"]
        r = m.code("publish", other, module="allocate", source=better)
        check(not r.get("ok") and m.ask("get_file", path="/code/allocate.bfc")["content"] == box.GOOD, f"a seal that can't write the source: {r}")
        check(not m.code("publish", other, module="allocate").get("ok"), "the same without a source of its own")
    # Who may write and publish the source needs no more: what follows from it the machine writes. Its compiled file can't come from a draft.
    path = m.ask("factotum", op="mint_cap", rights=11, ns_mask=1, write="/web/code/allocate.bf*")["token"]
    m.ask("put_file", path, path="/web/code/allocate.bf", content="mine")
    r = m.code("publish", path, module="allocate", source=better)
    check(r["error"] == "compiled_file_drafted" and m.code("run", module="allocate", arguments=[10, 4, 3])["result"] == 4, f"a compiled file of somebody's own: {r}")
    m.ask("rollback", path)
    path = m.ask("factotum", op="mint_cap", rights=11, path="/web/code/allocate.bfc")["token"]
    r = m.code("publish", path, module="allocate", source=better)
    check(r.get("ok") and r["files"] == ["/code/allocate.bfc"] and m.code("run", module="allocate", arguments=[10, 4, 3])["result"] == 4, f"a seal for the source: {r}")
    check(m.code("publish", module="allocate", source=box.GOOD).get("ok"), "back again")
    lead = m.ask("factotum", op="mint_cap", ns_mask=1, rights=11, budget={"steps": 60000, "writes": 0, "bytes": 9})["token"]
    r = m.code("publish", lead, module="allocate", source=better)
    check(not r.get("ok") and m.ask("get_file", path="/code/allocate.bfc")["content"] == box.GOOD and m.code("run", module="allocate", arguments=[10, 4, 3])["result"] == 4, f"a task that can't pay: {r}")
    seal = m.seal(1, 11)
    r = m.code("publish", seal, module="allocate", source=better)
    check(r.get("ok"), f"READ, WRITE and COMMIT on /web are enough: {r}")
    drafts = m.ask("list_files", source="staged")
    check(not drafts.get("files") and not drafts.get("drafts"), f"drafts were left over: {drafts}")


def test_e14_a_file_has_the_name_that_the_namespace_gives_it():
    m = Machine()
    r = m.do(call("put_file", path="/web/a/x.txt", content="one two"), call("edit_file", path="/web/a/x.txt", old="one", new="1"), call("get_file", path="/a/x.txt", source="staged"), call("commit"), call("get_file", path="/web/a/x.txt"),
             call("list_files", prefix="/web/a/"), call("search", text="two", prefix="/web/a/"), call("ns_walk", path="/web/a/x.txt"), call("delete_file", path="/web/a/x.txt"), call("rollback", path="/web/a/x.txt"))
    check(not r.error, f"{r.data}")
    a = r.data["answers"]
    check(a[2]["content"] == a[4]["content"] == "1 two" and a[3]["files"] == ["/a/x.txt"] and a[5]["files"][0]["path"] == "/a/x.txt" and a[6]["count"] == 1, f"{a}")
    seal = m.one("factotum", op="mint_cap", rights=11, ns_mask=1, write="/web/a/").data["token"]
    check(not m.one("put_file", seal, path="/web/a/y.txt", content="y", commit=True).error and m.one("put_file", seal, path="/web/b.txt", content="y").error and m.one("put_file", seal, path="/web/web/a/y.txt", content="y").error, "a limit")
    check(m.http("GET", "/a/y.txt")[2] == b"y", "the published page")


def test_e15_one_module_is_checked_by_its_name():
    m = Bench()
    m.accept(ALLOCATE, box.GOOD)
    check(m.code("check", module="allocate")["passed"], "the published source against the requirement on record")
    m.ask("put_file", path="/code/allocate.bfc", content=box.GOOD.replace("(if (<= $1 (@free $0 $2)) $1 0)", "$1"))
    check(m.code("check", module="allocate")["passed"] is False, "the draft")
    check(m.code("check", module="allocate", source=box.GOOD)["passed"] and m.code("check", module="allocate", code=ALLOCATE)["passed"] is False, "a source, a requirement")
    for args, says in (({"module": "none"}, "nothing_to_check"), ({"module": "../x"}, None), ({"module": 7}, None), ({"module": "basket", "code": ALLOCATE}, None), ({}, "nothing_to_check")):
        r = m.code("check", **args)
        check(not r.get("ok") and (says is None or r["error"] == says), f"{args}: {r}")


def test_e16_a_goal_may_be_a_text_alone():
    m = Machine()
    for goal, is_ in (("Say \"yes\"", {"text": "Say \"yes\""}), ({"text": "two"}, {"text": "two"})):
        seal = m.one("factotum", op="mint_cap", ns_mask=2, rights=11, goal=goal).data["token"]
        check(m.one("task", seal, op="resume").data["goal"]["is"] == is_ and m.mcp("do", {}, seal).data["task"]["goal"]["is"] == is_, f"{goal}")
        check("inputs_sha256" not in m.mcp("do", {}, seal).data["task"], "the digest of no inputs")
    for goal in ("", "x" * 2001, 7, True, [], {"text": 7}):
        check(m.one("factotum", op="mint_cap", ns_mask=2, rights=11, goal=goal).error, f"{str(goal)[:20]}")


def test_e13_the_short_list_says_what_the_entries_say():
    """Every argument in a tool's entry is in its lines of the short list, and the other way round."""
    import re
    m = Machine()
    st, _, body = m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}, token=OWNER)
    full = {t["name"].removeprefix("adamant_"): t for t in json.loads(body)["result"]["tools"]}
    st, _, body = m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}, token=m.seal(255, 511))
    text = json.loads(body)["result"]["tools"][0]["description"].split("may be left out:\n")[1]
    lines: dict[str, str] = {}
    for line in text.split("\n"):
        lines[line.split()[0]] = lines.get(line.split()[0], "") + line + "\n"
    bad = []
    for name, tool in full.items():
        if name in ("do", "about"):
            continue
        takes = set(tool["inputSchema"]["properties"])
        said = set(re.findall(r"[a-z_0-9]+", lines.get(name, "")))
        if takes - said:
            bad.append(f"{name}: {sorted(takes - said)} missing")
        for args in re.findall(r"\{([^{}]*)\}", re.sub(r"(budget|write|order|goal|refs)\?: \{[^{}]*\}", r"\1?", lines.get(name, ""))):
            for word in re.findall(r"(?:^|, |\bor )([a-z_0-9]+)\??(?=[:,]|$| or )", args):
                if word not in takes and word not in said_values(tool):
                    bad.append(f"{name}: {word} is in the line and not in the entry")
    check(not bad, "\n".join(bad))
    for name, tool in full.items():
        check("do" not in tool["inputSchema"]["properties"], f"{name} has an argument with the name do")


def said_values(tool: dict) -> set[str]:
    """Values that an entry names for its arguments, and words of its description"""
    out = set()
    for p in tool["inputSchema"]["properties"].values():
        out |= {str(v) for v in p.get("enum", ())}
        out |= set(p.get("properties", {}))
    return out | set(tool["description"].replace(",", " ").replace(".", " ").replace(":", " ").split())
