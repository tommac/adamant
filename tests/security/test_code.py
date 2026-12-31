"""BAIFAI on the machine (wasm/code.bfc, bare/machine.bfc): find, check, run, adopt and rebuild over MCP, and what none of it may do.

The workbench by itself is tested by tests/bare/box.py, its walls by test_jobs.py.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import time

from harness import BUILD, ROOT, Skip, check, pick_backend
from program import Machine as ProgramMachine

sys.path[:0] = [str(ROOT / "tests/bare")]
import box  # noqa: E402

OWNER = "owner-token-for-the-suites-0001"
ALLOCATE = {"module": "allocate", "must": box.MUST, "open": ["allocate"], "cases": box.CASES, "hidden": box.HIDDEN}
BASKET = {"module": "basket", "open": ["basket"], "cases": [{"call": "basket", "with": [9, 9, 1], "gives": 9}],
          "must": "!bf2 basket\nfn basket(I I I)->I ? (& (>= $0 0) (& (>= $1 0) (>= $2 0))) ! (>= $ret 0):0\n"}
BASKET_SOURCE = BASKET["must"].replace(":0\n", ":(let ((a (@allocate $0 $1 0))) (+ a (@allocate (- $0 a) $2 0)))\n") + '!use "allocate.bf" (@allocate)\n'


class Machine(ProgramMachine):
    def __init__(self, jobs: int = 256, **more):
        if pick_backend() != "hvf":
            raise Skip("needs an interrupt controller")
        super().__init__(jobs=jobs, **more)
        self.claim(OWNER)

    def ask(self, tool: str, token: str = OWNER, wait: bool = True, **args):
        """The answer; while the workbench is at it, the same call again, as an agent would. Without `wait` what the machine says at once."""
        end = time.monotonic() + 90
        while True:
            self.sim.bye = not wait
            try:
                r = self.mcp(tool, args, token)
            finally:
                self.sim.bye = False
            if not wait or not isinstance(r.data, dict) or r.data.get("state") != "working":
                return r.data
            check(time.monotonic() < end, f"no answer to {tool} {args.get('op')}")
            self.sim.run_for(0.01)

    def code(self, op: str, token: str = OWNER, **args):
        return self.ask("code", token, op=op, **args)

    def task(self, op: str, token: str = OWNER, **args):
        return self.ask("task", token, op=op, **args)

    def branch(self, code: dict | None, steps: int = 60000, token: str = OWNER, **more) -> tuple[str, int]:
        """A task that works in a branch: its seal and its number"""
        goal = {"goal": {"text": "a module", **({"code": code} if code else {})}}
        r = self.ask("factotum", token, op="mint_cap", ns_mask=1, rights=11, branch=True, budget={"steps": steps, "writes": 200, "bytes": 1000000}, **goal, **more)
        check(r.get("ok"), f"no task: {r}")
        return r["token"], r["id"]

    def write(self, token: str, name: str, text: str) -> None:
        check(self.ask("put_file", token, path=f"/code/{name}", content=text).get("ok"), f"{name} was not written")

    def adopt(self, task: int, token: str):
        seen = self.task("check", token)
        b = seen["branch"]
        return seen, self.task("adopt", principal=task, version=b["version"], generation=b["generation"])

    def accept(self, code: dict, source: str) -> dict:
        token, task = self.branch(code)
        self.write(token, f"{code['module']}.bfc", source)
        seen, done = self.adopt(task, token)
        check(seen["passed"] and done.get("ok"), f"not accepted: {seen} {done}")
        return next(c for c in seen["checks"] if c.get("module") == code["module"])

    def steps_left(self, token: str) -> int:
        return self.task("resume", token)["task"]["left"]["steps"]


def test_d01_a_module_from_its_goal_to_its_use():
    m = Machine()
    token, task = m.branch(ALLOCATE)
    goal = m.task("resume", token)["goal"]["is"]["code"]
    check(goal["hidden"] == 2 and goal["cases"] == box.CASES, f"what a task sees of its hidden cases: {goal['hidden']}")
    check(m.code("check", token)["error"] == "nothing_to_check", "there is no source yet")
    m.write(token, "allocate.bfc", box.MUST)
    r = m.code("check", token)
    check(r["passed"] is False and r["stage"] == "tests" and r["why"]["alias"] == "enough" and r["why"]["operands"][1]["value"] == 3, f"no counterexample: {r}")
    seen, done = m.adopt(task, token)
    check(seen["passed"] is False and done["error"] == "checks_failed", f"adopted without passing: {done}")
    m.write(token, "allocate.bfc", box.GOOD)
    check(m.code("run", token, module="allocate", arguments=[10, 4, 3])["error"] == "not_accepted", "runs what nobody has checked")
    seen = m.task("check", token)
    check(seen["passed"] and seen["checks"][0]["proven"] == 2, f"the good one fails: {seen}")
    check(m.code("run", token, module="allocate", arguments=[10, 4, 3])["result"] == 4, "the branch cannot run what it has passed")
    check(m.code("run", module="allocate", arguments=[10, 4, 3])["error"] == "not_accepted", "others run what is only in a branch")
    _, done = m.adopt(task, token)
    check(done.get("ok") and done["adopted"]["task"] == task, f"not adopted: {done}")
    check(m.code("run", module="allocate", arguments=[10, 4, 3]) == {"ok": True, "result": 4, "steps": 12}, "the accepted module does not run")
    check(m.code("run", module="allocate", arguments=[-1, 4, 3])["refused"]["code"] == "E_PRECONDITION", "a condition was not asked")
    # and again after a restart: what was accepted is on the disk, with what it was accepted for
    m.reboot()
    check(m.code("run", module="allocate", arguments=[10, 4, 3])["result"] == 4, "gone with a restart")
    token, task = m.branch({"module": "allocate"})
    m.write(token, "allocate.bfc", box.GOOD.replace("(if (<= $1 (@free $0 $2)) $1 0)", "(let ((f (@free $0 $2))) (if (> $1 f) 0 $1))"))
    seen, done = m.adopt(task, token)
    check(seen["passed"] and done.get("ok"), f"the requirement on record: {seen}")


def test_d02_nobody_but_the_owner_changes_what_a_module_has_to_be():
    m = Machine()
    first = m.accept(ALLOCATE, box.GOOD)
    weak = {**ALLOCATE, "must": box.MUST.replace("(& (<= $ret $1) (& (>= $ret 0) (<= $ret $0)))", "(>= $ret 0)"), "cases": [], "hidden": []}
    r = m.ask("factotum", op="mint_cap", ns_mask=9, rights=75)
    lead = r["token"]
    source = weak["must"].replace(":0\ntest", ":(if (<= $1 (@free $0 $2)) $1 0)\ntest", 1)
    r = m.ask("factotum", lead, op="mint_cap", ns_mask=1, rights=11, branch=True, budget={"steps": 60000, "writes": 9, "bytes": 90000}, goal={"text": "weaker", "code": weak})
    check(r.get("ok"), f"no task below a task: {r}")
    m.write(r["token"], "allocate.bfc", source)
    seen = m.task("check", r["token"])
    check(seen["passed"] is False and seen["checks"][0]["stage"] == "requirement", f"a task has weakened a requirement: {seen}")
    b = seen["branch"]
    check(m.task("adopt", principal=r["id"], version=b["version"], generation=b["generation"])["error"] == "checks_failed", "adopted under a weaker requirement")
    token, task = m.branch(weak)
    m.write(token, "allocate.bfc", source)
    seen, done = m.adopt(task, token)
    check(seen["passed"] and done.get("ok") and seen["checks"][0]["policy_sha256"] != first["policy_sha256"], f"the owner can't change it: {seen}")


def test_d03_a_file_is_not_a_module_that_was_accepted():
    m = Machine()
    m.accept(ALLOCATE, box.GOOD)
    files = m.ask("get_file", path="/code/allocate.bf")
    m.ask("put_file", path="/code/other.bf", content="BF" * 40, commit=True)
    check(m.code("run", module="other", arguments=[])["error"] == "not_accepted", "a file that somebody wrote runs")
    m.ask("put_file", path="/code/allocate.bf", content="BF" * 40, commit=True)
    check(m.code("run", module="allocate", arguments=[1, 1, 1])["error"] == "not_accepted", "a changed module runs")
    token, task = m.branch(BASKET)
    m.write(token, "basket.bfc", BASKET_SOURCE)
    r = m.code("check", token)
    check(r["passed"] is False and r["stage"] == "build", f"a changed module was linked: {r}")
    for path in ("/code/allocate.bfc", "/code/allocate.bf", "/code/", "/code"):
        check(m.http("GET", path)[0] == 404, f"{path} is a page")
    check(files.get("path") == "/code/allocate.bf" or files.get("ok") is False or "content" in files, f"{files}")


def test_d04_who_links_a_module_is_checked_with_it():
    m = Machine()
    m.accept(ALLOCATE, box.GOOD)
    m.accept(BASKET, BASKET_SOURCE)
    check(m.code("run", module="basket", arguments=[10, 4, 5])["result"] == 9, "a linked module does not run")
    # allocate still meets its own requirement, and basket does not any more: 7 pieces or more are refused
    token, task = m.branch({"module": "allocate"})
    m.write(token, "allocate.bfc", box.GOOD.replace("(if (<= $1 (@free $0 $2)) $1 0)", "(if (== $1 9) 0 (if (<= $1 (@free $0 $2)) $1 0))"))
    seen, done = m.adopt(task, token)
    by = {c["module"]: c for c in seen["checks"]}
    check(by["allocate"]["passed"] and by["basket"]["passed"] is False and "case" not in json.dumps(by["basket"]) and done["error"] == "checks_failed", f"a module that breaks another one: {seen}")
    m.write(token, "allocate.bfc", box.GOOD.replace("(if (<= $1 (@free $0 $2)) $1 0)", "(let ((f (@free $0 $2))) (if (> $1 f) 0 $1))"))
    seen, done = m.adopt(task, token)
    by = {c["module"]: c for c in seen["checks"]}
    check(by["allocate"]["passed"] and by["basket"]["passed"] and done.get("ok"), f"a good change: {seen} {done}")
    check(m.code("run", module="basket", arguments=[10, 4, 5])["result"] == 9, "the linked one is gone")
    # the version before is still one that was accepted
    r = m.ask("factotum", op="journal")
    check(r["chain_ok"], "the journal")


def test_d05_time_is_paid_for_before_it_is_used():
    m = Machine()
    token, task = m.branch(ALLOCATE, steps=10500)
    m.write(token, "allocate.bfc", box.GOOD)
    check(m.code("check", token)["passed"], "the first check")
    left = m.steps_left(token)
    check(9000 < left < 10500, f"what comes back: {left}")
    check(m.code("check", token)["passed"] and m.steps_left(token) == left, "the same question costs twice")
    m.write(token, "allocate.bfc", box.MUST)
    r = m.code("check", token)
    check(left >= 10000 or r.get("error") == "budget_exceeded" or r.get("status") == 402, f"more than is left: {r}")
    # what takes its whole time costs all of it, and the answer to the same question stays
    slow = "!bf2 slow\nfn a(I I)->I:(w+ $0 1)\nfn b(I I)->I:(fold (range 0 1000) $0 @a)\nfn c(I I)->I:(fold (range 0 1000) $0 @b)\nfn slow(I)->I ? (& (>= $0 0) (<= $0 1000)):(fold (range 0 $0) 0 @c)\n"
    token, task = m.branch({"module": "slow", "must": slow}, steps=15000)
    m.write(token, "slow.bfc", slow)
    r = m.code("check", token)
    check(r["passed"], f"slow {r}")
    left = m.steps_left(token)
    for _ in range(2):
        r = m.code("run", token, module="slow", arguments=[1000], steps=100000000, ms=700)
        check(r["refused"] == {"stopped": "time", "code": 65} and m.steps_left(token) == left - 700, f"time that is used up: {r}, {left} {m.steps_left(token)}")
    r = m.code("run", token, module="slow", arguments=[1000], steps=1000, ms=700)
    check("STEP" in json.dumps(r["refused"]).upper(), f"steps: {r}")
    r = m.code("run", token, module="slow", arguments=[1000], ms=60000)
    check(r.get("status") == 402 or r.get("error") == "budget_exceeded", f"more time than there is budget for: {r}")
    check(m.ask("factotum", op="journal")["chain_ok"], "the journal")


def test_d06_the_workbench_has_a_queue_and_an_end():
    m = Machine()
    a, _ = m.branch(None, steps=500000)
    b, _ = m.branch(None, steps=500000)
    must = lambda n: {"module": "x", "must": f"!bf2 x\nfn x(I)->I:(w+ $0 {n})\n"}
    said = [m.code("check", a, wait=False, source=must(n)["must"], code=must(n)) for n in range(7)]
    check(all(s.get("passed") or s.get("state") == "working" or s.get("error") == "workbench_full" for s in said), f"{said}")
    check(m.code("check", b, source=must(100)["must"], code=must(100))["passed"], "another task waits for ever")
    for n in range(7):
        check(m.code("check", a, source=must(n)["must"], code=must(n))["passed"], f"question {n} got lost")


def test_d07_the_image_makes_itself_again():
    m = Machine(jobs=1024, blocks=1)
    order = {"ms": 120000, "kind": "development"}
    with m.sim.cpu.unmarked():              # the running image goes before the job when it starts, and that is when nothing stands before it any more
        for _ in range(100):
            if m.code("rebuild", wait=False, **order).get("before_it") == 0:
                break
    r = m.code("rebuild", **order)
    made = {n: x["sha256"] for n, x in r["made"].items()}
    check(len(made) > 10 and "running" in made, f"{list(made)}")
    if (BUILD / "units").exists():          # the image for tests has another program than the one its sources make
        check(r["same_as_running"] is False and made["box.img"] == hashlib.sha256((ROOT / "target/bare/box.img").read_bytes()).hexdigest(), f"another workbench: {made}")
    else:
        check(r["same_as_running"] is True, f"another image: {made}")
    lib = m.code("find", system=True, name="u8_of_nothing_there")
    check(lib["of"] == 0, "finds what is not there")
    found = m.code("find", system=True, name="cap_covers", module="kernel/")
    check(found["of"] >= 1 and found["found"][0]["module"].startswith("kernel/"), f"{found}")


STOCK = """!bf2 stock
; State: pieces that are free, pieces that are promised. Request: pieces wanted. Answer: pieces granted, all of them or none.
fn serve((* I I) I)->(* (* I I) I)
  ? (& (& (>= (.0 $0) 0) (>= (.1 $0) 0)) (& (& (<= (.0 $0) 1000000000000) (<= (.1 $0) 1000000000000)) (>= $1 0)))
  ! (& (& (== (.0 (.0 $ret)) (- (.0 $0) (.1 $ret))) (== (.1 (.0 $ret)) (+ (.1 $0) (.1 $ret))))
       (& (>= (.0 (.0 $ret)) 0) (== (.1 $ret) (if (<= $1 (.0 $0)) $1 0))))
  :BODY
"""
SERVE = STOCK.replace("BODY", "(if (<= $1 (.0 $0)) (tup (tup (- (.0 $0) $1) (+ (.1 $0) $1)) $1) (tup $0 0))")
SHELF = {"module": "stock", "must": STOCK.replace("BODY", "(tup $0 0)"), "open": ["serve"],
         "cases": [{"call": "serve", "with": [[5, 0], 0], "gives": [[5, 0], 0]}, {"call": "serve", "with": [[5, 0], 5], "gives": [[0, 5], 5]},
                   {"call": "serve", "with": [[5, 0], 6], "gives": [[5, 0], 0]}, {"call": "serve", "with": [[5, 0], -1], "refuses": "E_"}]}


def shelf(m: Machine, first: str = "[10,0]") -> tuple[int, str]:
    """The service with its state: its port and what a task needs to ask it"""
    sha = m.accept(SHELF, SERVE)["module_sha256"]
    check(m.ask("kv_put", key="stock/a", value=first, commit=True).get("ok"), "no state")
    r = m.ask("service_deploy", route="/api/stock", handler_op=8, module_sha256=sha, kv_key="stock/a", kv_read=True, kv_write=True, plumb=True, commit=True)
    check(r.get("ok"), f"not deployed: {r}")
    return 0, sha


def test_d08_a_service_keeps_its_state_by_the_rules_that_were_proven():
    m = Machine()
    port, sha = shelf(m)
    asker = m.ask("factotum", op="mint_cap", ns_mask=64, rights=2, budget={"steps": 100000, "writes": 100, "bytes": 100000})["token"]
    has = lambda: m.ask("kv_get", key="stock/a")["value"]
    say = lambda n, request, token=asker: m.ask("plumb", token, dst_port=port, request=request, **({"n": n} if n else {}))
    check(m.ask("kv_put", asker, key="stock/a", value="[99,0]").get("ok") is not True and has() == "[10,0]", "the asker writes the record itself")
    r = say(1, 0)
    check(r["answer"] == 0 and r["changed"] is False and has() == "[10,0]", f"nothing wanted: {r}")
    r = say(2, 4)
    check(r["answer"] == 4 and r["changed"] is True and r["repeated"] is False and has() == "[6,4]", f"a part: {r}")
    r = say(3, 7)
    check(r["answer"] == 0 and r["changed"] is False and has() == "[6,4]", f"more than there is: {r}")
    r = say(4, 6)
    check(r["answer"] == 6 and has() == "[0,10]", f"all there is: {r}")
    r = say(5, -1)
    check(r["error"] == "refused" and has() == "[0,10]", f"a request that the module does not take: {r}")
    check(say(5, [1, 2])["error"] == "refused" and say(5, "x")["error"] == "refused" and has() == "[0,10]", "a request of another type")
    # without a number it is a question, and changes nothing
    check(say(0, 1)["answer"] == 0, "a question")
    m.ask("kv_put", key="stock/a", value="[3,10]", commit=True)
    check(say(0, 1)["error"] == "changes_state" and has() == "[3,10]", "a question that changes the state")
    # the counters start again only for another task
    check(say(4, 1)["error"] == "number_used" and say(3, 1)["error"] == "number_used", "an old number")
    other = m.ask("factotum", op="mint_cap", ns_mask=64, rights=2)["token"]
    check(say(1, 1, other)["answer"] == 1 and has() == "[2,11]", "another task has numbers of its own")
    check(m.ask("plumb", asker, dst_port=port, param=1).get("ok") is not True, "a number is no request")
    check(m.http("GET", "/api/stock", token=OWNER)[0] == 422, "the plain route runs it")


def test_d09_an_answer_that_got_lost_is_given_again():
    m = Machine()
    port, _ = shelf(m)
    asker = m.ask("factotum", op="mint_cap", ns_mask=64, rights=2, budget={"steps": 100000, "writes": 100, "bytes": 100000})["token"]
    has = lambda: m.ask("kv_get", key="stock/a")["value"]
    first = m.ask("plumb", asker, dst_port=port, request=4, n=7)
    check(first["answer"] == 4 and first["changed"], f"{first}")
    left = m.ask("factotum", asker, op="whoami")
    # as if the answer had never come: the same message, now and after the power was gone
    for _ in range(2):
        again = m.ask("plumb", asker, dst_port=port, request=4, n=7)
        check(again["answer"] == 4 and again["repeated"] and has() == "[6,4]" and again["generation"] == first["generation"], f"applied twice: {again}")
        m.reboot()
    check(m.ask("plumb", asker, dst_port=port, request=5, n=7)["error"] == "number_used" and has() == "[6,4]", "another request with the same number")
    check(m.ask("plumb", asker, dst_port=port, request=4, n=8)["answer"] == 4 and has() == "[2,8]", "a new request")
    check(m.ask("factotum", op="journal")["chain_ok"], "the journal")
    check(left is not None, "whoami")


def test_d10_requests_at_the_same_time_never_promise_more_than_there_is():
    m = Machine()
    port, _ = shelf(m)
    asks = [m.ask("factotum", op="mint_cap", ns_mask=64, rights=2)["token"] for _ in range(4)]
    open_, got = {i: 3 for i in range(4)}, {}
    for turn in range(200):                 # each asks for 3 of 10, all of them before the first has an answer
        for i in list(open_):
            r = m.ask("plumb", asks[i], wait=False, dst_port=port, request=3, n=1)
            if r.get("state") != "working":
                check("answer" in r, f"{r}")
                got[i] = r["answer"]
                del open_[i]
        if not open_:
            break
        m.sim.run_for(0.002)
    check(sorted(got.values()) == [0, 3, 3, 3], f"three of four get theirs: {got}")
    check(m.ask("kv_get", key="stock/a")["value"] == "[1,9]", "what is left")
    # somebody else's draft stays one, and a setting that nobody has committed is not committed with it
    m.ask("kv_put", key="other", value="1")
    check(m.ask("plumb", asks[1], dst_port=port, request=1, n=2)["answer"] == 1 and m.ask("kv_scan", source="staged")["count"] == 1, "a draft stood in the way, or was published")
    m.ask("kv_put", key="stock/a", value="[1,9]", commit=True)
    m.ask("configure", cache_mode=1)
    r = m.ask("plumb", asks[0], dst_port=port, request=1, n=2)
    check(r["error"] == "uncommitted_changes" and m.ask("kv_get", key="stock/a")["value"] == "[1,9]", f"{r}")


def test_d11_a_service_runs_only_the_module_it_was_deployed_with():
    m = Machine()
    port, sha = shelf(m)
    dep = lambda token=OWNER, **more: m.ask("service_deploy", token, **{"route": "/api/two", "handler_op": 8, "module_sha256": sha, "kv_key": "stock/b", "kv_read": True, "kv_write": True, "plumb": True, **more})
    check(dep(module_sha256="00" * 32).get("ok") is not True, "a module that nobody accepted")
    for lack in ({"kv_write": False}, {"plumb": False}, {"kv_read": False}, {"public": True}):
        check(dep(**lack).get("ok") is not True, f"deployed with {lack}")
    low = m.ask("factotum", op="mint_cap", ns_mask=98, rights=7)["token"]
    check(dep(low).get("ok") is not True, "a task hands out the right to its record without being allowed to")
    check(m.ask("plumb", dst_port=1, request=1, n=1).get("ok") is not True, "no such service")
    # another version of the module: the service stops until somebody who may do so binds it again
    token, task = m.branch({"module": "stock"})
    m.write(token, "stock.bfc", SERVE.replace("(if (<= $1 (.0 $0)) (tup (tup (- (.0 $0) $1) (+ (.1 $0) $1)) $1) (tup $0 0))", "(if (> $1 (.0 $0)) (tup $0 0) (tup (tup (- (.0 $0) $1) (+ (.1 $0) $1)) $1))"))
    seen, done = m.adopt(task, token)
    check(done.get("ok"), f"{seen} {done}")
    r = m.ask("plumb", dst_port=port, request=1, n=1)
    check(r["error"] == "module_changed" and m.ask("kv_get", key="stock/a")["value"] == "[10,0]", f"it runs what it was not deployed with: {r}")
    new = next(c for c in seen["checks"] if c["module"] == "stock")["module_sha256"]
    check(new != sha and dep(route="/api/stock", kv_key="stock/a", module_sha256=new, commit=True).get("ok"), "the new one")
    check(m.ask("plumb", dst_port=port, request=1, n=1)["answer"] == 1, "the new one does not run")
    # a service in a branch: nothing leaves it
    token, _ = m.branch(None)
    check(m.ask("plumb", token, dst_port=port, request=1, n=1).get("ok") is not True and m.ask("kv_get", key="stock/a")["value"] == "[9,1]", "a branch has changed the record")


def test_d12_a_machine_without_a_workbench_says_so():
    m = Machine(jobs=0)
    r = m.code("check", source=box.GOOD, code=ALLOCATE)
    check(r["passed"] is False and r["why"]["stopped"] == "no_workbench", f"{r}")
    check(m.ask("status").get("ok") is not False, "the machine")


def test_d13_a_job_that_needs_too_much_hears_that_and_soon():
    """Close to the end of its memory a job could collect without end: 200,000 rounds took all the time that there was and ended as "time"."""
    m = Machine(jobs=256)
    must = "!bf2 rounds\nfn step(I I)->I:(band (w+ (w* $0 1103515245) (w+ $1 12345)) 1048575)\nfn rounds(I)->I:(fold (range 0 (clamp $0 0 100000000)) 1000 @step)\n"
    m.accept({"module": "rounds", "open": [], "cases": [], "must": must}, must)
    said = {}
    for n in (100000, 200000, 210000, 400000):
        begun = time.monotonic()
        r = m.code("run", module="rounds", arguments=[n], ms=60000)
        said[n] = (r.get("result") is not None, r.get("refused"), round(time.monotonic() - begun, 1))
    check(said[100000][0], f"a small one: {said}")
    for n in (200000, 210000, 400000):
        good, why, took = said[n]
        check((good or why == {"stopped": "memory", "code": 11}) and took < 30, f"{n} rounds: {said}")
    check(not said[400000][0], f"there is not enough for these: {said}")
