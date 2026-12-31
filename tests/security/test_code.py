"""BAIFAI on the machine (wasm/code.bfc, bare/machine.bfc): find, check, run, adopt and rebuild over MCP, and what none of it may do.

The workbench by itself is tested by tests/bare/box.py, its walls by test_jobs.py.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import time

from harness import BUILD, ROOT, Skip, check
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
        super().__init__(jobs=jobs, **more)
        if self.sim.backend != "hvf":
            raise Skip("needs an interrupt controller")
        self.claim(OWNER)

    def ask(self, tool: str, token: str = OWNER, wait: bool = True, **args):
        """The answer; while the workbench is at it, the same call again, as an agent would."""
        end = time.monotonic() + 90
        while True:
            r = self.mcp(tool, args, token)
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
    m = Machine(jobs=1024)
    r = m.code("rebuild", ms=120000, kind="development")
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


def test_d08_a_machine_without_a_workbench_says_so():
    m = Machine(jobs=0)
    r = m.code("check", source=box.GOOD, code=ALLOCATE)
    check(r["passed"] is False and r["why"]["stopped"] == "no_workbench", f"{r}")
    check(m.ask("status").get("ok") is not False, "the machine")
