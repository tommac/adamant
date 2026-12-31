"""Jobs on the other processors (metal/cores.bfc): each has a stack, a state and page tables of its own and runs one job at a time, while the first one serves the network.

The simulator checks the tables of every one of them at each start (tools/sim.py, _enforce_job_tables). Here the processors have to refuse what those refuse, and the machine has to go on
when one of them does not start, stops, or can't be trusted any more.
"""
from __future__ import annotations

import struct
import time

from harness import EQU as Q, WS_ALLOC_BASE, check
from test_arch import burn
from test_jobs import CLEAN, FAULT, READ, ROUNDS, SPIN, TIME, WRITE, Machine

LOST, SECOND = 68, 1_000_000


def task(op: int, a: int = 0, b: int = 0) -> bytes:
    return struct.pack("<QQQ", op, a, b)


def states(m: Machine) -> list[int]:
    return [p["state"] for p in m.places()]


def blocks(m: Machine) -> list[int]:
    got = m.sim.job_blocks()
    check(len(got) == 3 and len(set(got)) == 3, f"memory for {len(got)} processors")
    return got


def word(m: Machine, at: int, size: int = 8) -> int:
    return int.from_bytes(m.kernel_read(at, size), "little")


def all_end(m: Machine, limit: float = 60) -> list[dict]:
    end = time.monotonic() + limit
    while 1 in states(m):
        check(time.monotonic() < end, f"they do not end: {m.places()}")
        m.sim.run_for(0.01)
    return m.places()


def test_k01_as_many_jobs_as_processors_at_the_same_time():
    m = Machine()
    check(m.sim.started == [1, 2, 3] and "[JOBS] processors=3" in m.uart, f"{m.sim.started}")
    owner = m.claim()
    began = time.monotonic()
    check(all(m.start(task(SPIN), seconds=1) for _ in range(3)) and states(m) == [1, 1, 1], "three do not run")
    served = 0
    while 1 in states(m):
        check(not m.mcp("kv_put", {"key": "k", "value": str(served)}, token=owner).error, "a call beside three jobs")
        served += 1
        check(time.monotonic() - began < 30, "they do not end")
    took, at = time.monotonic() - began, m.places()
    check(all(p["why"] == TIME and SECOND <= p["us"] < 1.1 * SECOND for p in at), f"their time: {at}")
    check(took < 2.5, f"3 seconds of computing took {took:.2f} s")
    check(served > 3, f"{served} calls beside them")
    check(m.end() and states(m) == [0, 0, 0], "they are still there")
    # each has its own task, its own answer and its own number
    first = m.look()["jobs"]
    for n in (1000, 2000, 3000):
        check(m.start(task(ROUNDS, n)), "it does not start")
    at = sorted(all_end(m), key=lambda p: p["number"])
    check([p["number"] for p in at] == [first + 1, first + 2, first + 3], f"their numbers: {at}")
    for p, n in zip(at, (1000, 2000, 3000)):
        check(m.tell(b"Jt" + struct.pack("<QQQ", p["number"], 0, 8)) == struct.pack("<Q", n), f"number {p['number']} has another one's answer")
    for number in (0, first, first + 4, 1 << 40):
        check(m.tell(b"Jt" + struct.pack("<QQQ", number, 0, 1)) == b"no", f"there is an answer of number {number}")


def test_k02_a_job_reaches_nothing_of_the_others():
    m = Machine()
    three, places = blocks(m), [word(m, m.sim.state_at + Q["ST_JOB"] + Q["JOB_AT"] + 8 * i) for i in range(3)]
    check(places == [b + Q["JOB_CPU_OFF"] + Q["WS_STATE_OFF"] for b in three], "the places are not in that memory")
    check(m.start(task(SPIN), seconds=600) and m.start(task(SPIN), seconds=600), "two do not run")
    parts = {"the box": 0, "the guard below the stack": Q["JOB_STACK_OFF"] - 8, "the guard above it": Q["JOB_STACK_OFF"] + Q["JOB_STACK_BYTES"],
             **{f"{what} of its processor": Q["JOB_CPU_OFF"] + Q[off] for what, off in (("the stack", "WS_STACK_BASE"), ("the state", "WS_STATE_OFF"), ("the self-test", "WS_EL0_CODE_OFF"), ("the self-test's stack", "WS_EL0_STACK_OFF"))}}
    own = {**{f"{k} (its own)": three[2] + v for k, v in parts.items() if "self-test" not in k}}      # what the self-test ran stays readable for the one that ran it
    others = {f"{k} of place {i}": three[i] + v for i in (0, 1) for k, v in {**parts, "its stack": Q["JOB_STACK_OFF"], "its memory": Q["JOB_ARENA_OFF"], "the end of its memory": Q["JOB_ARENA_OFF"] + m.look()["arena"] - 8}.items()}
    first = {"the kernel's state": WS_ALLOC_BASE + Q["WS_STATE_OFF"], "the kernel's stack": WS_ALLOC_BASE + Q["WS_STACK_TOP"] - 8, "the page tables": WS_ALLOC_BASE + Q["WS_PTABLES_OFF"], "the program's memory": WS_ALLOC_BASE + Q["WS_ARENA_OFF"]}
    m.sim.run_for(0.2)                      # the memory of a job is cleared before it runs
    was = {b: m.kernel_read(b + Q["JOB_ARENA_OFF"], 4096) for b in three[:2]}
    for what, at in {**own, **others, **first}.items():
        for op in (READ, WRITE):
            why, got = m.probe(op, at, 0x5A5A)
            check(why == FAULT and got is None, f"a job reaches {what} at {at:#x}: {why}, {got}")
    check(m.job("JOB_BASE") == three[2] and states(m)[:2] == [1, 1], "that was not the third place, or the others ended")
    check(was == {b: m.kernel_read(b + Q["JOB_ARENA_OFF"], 4096) for b in three[:2]}, "something of the others changed")
    check(m.probe(WRITE, three[2] + Q["JOB_ARENA_OFF"], 77) == (0, 77), "its own memory")


def test_k03_the_other_processors_know_no_secret():
    m = Machine()
    owner = m.claim()
    m.mcp("factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 1}, token=owner)
    for _ in range(3):
        check(m.start(task(SPIN), seconds=600), "it does not start")
    m.sim.run_for(0.01)
    secrets = {name: m.state_bytes(name, 32) for name in ("ST_TLS_P256_PRIV", "ST_DRBG_KEY", "ST_NET_ISN_KEY")}
    check(all(len(set(s)) > 8 for s in secrets.values()), "there are no secrets to look for")
    known = [(Q["ST_CPU_PRIV"], 512), (Q["ST_JOB"], 0x600), *((Q[n], 8) for n in ("ST_WS_BASE", "ST_TIMER_HZ", "ST_MMU_WX_ACTIVE", "ST_TIMER_IRQS", "ST_TIMER_IRQ")), (Q["ST_VBAR_ACTIVE"], 4)]
    for b in blocks(m):
        own = m.kernel_read(b + Q["JOB_CPU_OFF"], Q["JOB_CPU_BYTES"])
        for name, s in secrets.items():
            check(s not in own and s[:16] not in own and s[16:] not in own, f"another processor has {name}")
        state = bytearray(own[Q["WS_STATE_OFF"] : Q["WS_NVME_OFF"]])
        for at, n in known:
            state[at : at + n] = bytes(n)
        left = [i for i in range(0, 0x7000, 8) if any(state[i : i + 8])]
        check(not left, f"its state has more than it needs: {[hex(i) for i in left[:8]]}")


def test_k04_one_ends_and_the_others_go_on():
    m = Machine()
    for _ in range(3):
        check(m.start(task(SPIN), seconds=600), "it does not start")
    numbers = [p["number"] for p in m.places()]
    check(numbers == [1, 2, 3] and not m.start(task(CLEAN)), f"{numbers}")
    check(not m.end(9) and states(m) == [1, 1, 1], "one that is not there")
    began = time.monotonic()
    check(m.end(2) and states(m) == [1, 0, 1] and time.monotonic() - began < 1, "number 2 does not end")
    check(m.start(task(ROUNDS, 5)) and m.look()["number"] == 4, "its place is not free")
    check(m.wait()["bytes"] == 8 and m.answer() == struct.pack("<Q", 5) and [p["number"] for p in m.places()] == [1, 4, 3], "the next one there")
    used = [p["us"] for p in m.places()]
    m.sim.run_for(0.05)
    now = [p["us"] for p in m.places()]
    check(now[0] > used[0] and now[2] > used[2] and now[1] == used[1], f"the others stand still: {used} {now}")


def test_k05_a_program_that_is_stopped_keeps_its_jobs_and_one_that_starts_again_has_none():
    m = Machine()
    owner = m.claim()
    for _ in range(2):
        check(m.start(task(SPIN), seconds=600), "it does not start")
    m.limit(0.05)
    check(burn(m, b"n", 1 << 40) is None, "it ended")
    m.ready()
    check(m.prg("PRG_LOST") == 0 and states(m) == [1, 1, 0], f"stopped in a message: {states(m)}")
    m.limit(0.2)
    check(burn(m, b"w", 1 << 40) is None, "it ended")
    m.ready()
    m.limit(300)
    m.http("GET", "/_adamant/status", token=owner)      # the first message after that may be told that the last one was stopped
    check(m.prg("PRG_LOST") == 1 and states(m) == [0, 0, 0], f"started again: {states(m)}")
    check(m.probe(CLEAN) == (0, 0) and all(m.start(task(SPIN)) for _ in range(3)), "no jobs after that")
    check(m.http("GET", "/_adamant/status", token=owner)[0] == 200, "no answer")


def test_k06_a_processor_that_does_not_start_is_not_used():
    refuses = Machine(psci=lambda core: -3 if core == 2 else None)
    check(refuses.sim.started == [1, 3] and refuses.look()["places"] == 2, f"one refuses: {refuses.places()}")
    check(all(refuses.start(task(SPIN)) for _ in range(2)) and not refuses.start(task(SPIN)), "two places")
    silent = Machine(psci=lambda core: 0 if core == 1 else None)      # PSCI says that it started, and nothing is ever heard of it
    check(silent.sim.started == [2, 3] and silent.look()["places"] == 2 and silent.probe(CLEAN) == (0, 0), f"one never comes: {silent.places()}")
    for answer in (-1, 0):
        m = Machine(psci=lambda core: answer)
        check(m.look()["places"] == 1 and "[JOBS]" not in m.uart, "there are none")
        check(m.probe(CLEAN) == (0, 0) and m.start(task(SPIN)) and not m.start(task(SPIN)), "the first processor runs no jobs without them")
        check(m.job("JOB_CPU") == 0 and m.place() == m.sim.state_at, "it runs somewhere else")


def test_k07_a_processor_that_stands_still_is_lost_and_the_others_are_not():
    m = Machine()
    cpu = m.sim.cpu
    for _ in range(3):
        check(m.start(task(SPIN), seconds=600), "it does not start")
    # all of them at once, as when the host moves the machine: none is lost
    for core in (1, 2, 3):
        check(cpu.core_freeze(core) == 1, "it does not run")
    time.sleep(10.5)
    for core in (1, 2, 3):
        cpu.core_freeze(core, False)
    check(states(m) == [1, 1, 1] and all(p["ready"] for p in m.places()), f"lost after a pause: {m.places()}")
    cpu.core_freeze(2)
    m.sim.run_for(3)
    check(states(m) == [1, 1, 1], f"given up after 3 seconds: {m.places()}")
    time.sleep(8)
    at = m.places()
    check([(p["state"], p["why"], p["ready"]) for p in at] == [(1, 0, 1), (2, LOST, 0), (1, 0, 1)], f"after 11 seconds: {at}")
    check(m.tell(b"Jt" + struct.pack("<QQQ", 2, 0, 0)) == b"no" and not m.start(task(CLEAN)), "a place that is lost has an answer or gets a job")
    began = time.monotonic()
    check(m.end() and time.monotonic() - began < 2 and m.probe(CLEAN) == (0, 0), "the others")
    check(all(m.start(task(SPIN)) for _ in range(2)) and not m.start(task(SPIN)), "two places are left")
    cpu.core_freeze(2, False)
    m.sim.run_for(0.1)
    check(m.places()[1]["ready"] == 0, "it is trusted again")
    m.alive()


def test_k08_when_the_code_on_another_processor_fails_the_machine_stops():
    m = Machine()
    m.alive()
    at = m.place() + Q["ST_JOB"] + Q["JOB_DIRT"]
    m.kernel_write(at, struct.pack("<Q", 0x7F0000000000))       # the kernel's own code there writes where nothing is
    m.sim.cpu.longest = 500_000             # nothing ends a run of a machine that has stopped, but this
    m.sim.run_for(0.5)
    said = bytes(m.sim.uart_out).decode(errors="replace")
    check("[PANIC] a processor for jobs esr=" in said and "far=00007f0000000000" in said.lower(), f"{said[-300:]}")
    check(m.sim.cpu.halted, "the machine goes on")


def test_k09_from_either_level_and_with_either_way_to_name_an_interrupt_controller():
    for more in ({"el": 2}, {"gic": "cpu"}, {"cores": 2}, {"cores": 8}, {"blocks": 1}):
        m = Machine(**more)
        want = {"cores": more.get("cores", 4) - 1}.get("cores") if "blocks" not in more else 1
        check(m.look()["places"] == want and len(m.sim.started) == want, f"{more}: {m.look()} {m.sim.started}")
        check(all(m.start(task(SPIN), seconds=1) for _ in range(want)) and not m.start(task(SPIN)), f"{more}: they do not start")
        check(all(p["why"] == TIME for p in all_end(m)) and m.end() and m.probe(CLEAN) == (0, 0), f"{more}: {m.places()}")


def test_k10_nothing_of_a_job_is_left_in_any_place():
    from test_jobs import FILL, SCAN
    m = Machine()
    for op, a in ((FILL, 0x5A5A5A5A5A5A5A5A), (SCAN, 0)):
        for _ in range(3):
            check(m.start(task(op, a)), "it does not start")
        at = all_end(m)
        if op == SCAN:
            check(all(p["why"] == 0 and m.tell(b"Jt" + struct.pack("<QQQ", p["number"], 0, 8)) == bytes(8) for p in at), f"something is left: {at}")
        check(m.end(), "they do not end")
