"""Jobs (metal/jobs.bfc): a second program at EL0 gets a task, a part of the memory and of the time, and nothing else, whatever it does.
On a machine with several processors each job has one of its own (metal/cores.bfc, test_cores.py), and the last test here does all of it once more on a machine with one.

The hostile job is tests/bare/probe.S, which only the image for tests has, as the last of its programs. The simulator checks the page tables of every machine
that starts (tools/sim.py, _enforce_job_tables); here the processor has to refuse what they refuse.
"""
from __future__ import annotations

import struct
import time

from harness import EQU as Q, Skip, WS_ALLOC_BASE, check
from program import Machine as ProgramMachine
import sim

TIME, FAULT = 65, 66
CLEAN, READ, WRITE, JUMP, SPIN, CALL, FILL, SCAN, STACK, CLOCK, TRAP, TWICE, AGAIN, ROUNDS, OTHER = range(15)


ALWAYS: dict = {}           # what every machine of these tests has


class Machine(ProgramMachine):
    def __init__(self, jobs: int = 128, **more):
        if sim.pick_backend() != "hvf":
            raise Skip("needs an interrupt controller")
        super().__init__(**{"jobs": jobs, **ALWAYS, **more})

    def look(self, us: int | None = None) -> dict:
        """What the job that started last is at, or the first place when none has started"""
        return max(self.places(us), key=lambda p: (p["number"] == p["jobs"], p["ready"], p["state"]))

    def places(self, us: int | None = None) -> list[dict]:
        s = self.tell(b"Jl" + (b"" if us is None else struct.pack("<I", us)))
        check(len(s) == 7 * 64, f"what the jobs are at: {s!r}")
        p = [dict(zip(("state", "why", "us", "bytes", "arena", "tool", "number", "left", "tools", "ready", "jobs", "places"), struct.unpack_from("<IIQQQIIQIIII", s, at))) for at in range(0, len(s), 64)]
        check(not any(s[64 * p[0]["places"] :]), "places that are not there have something to tell")
        return p[: max(1, p[0]["places"])]

    def start(self, task: bytes, tool: int | None = None, seconds: int = 20, before: int = 0) -> bool:
        tool = self.look()["tools"] - 1 if tool is None else tool
        return self.tell(b"Js" + bytes([tool]) + struct.pack("<I", seconds | before << 24) + task) == b"ok"

    def wait(self, limit: float = 60) -> dict:
        end = time.monotonic() + limit
        while (at := self.look())["state"] == 1:
            check(time.monotonic() < end, f"the job does not end: {at}")
            self.sim.run_for(0.01)
        return at

    def answer(self, start: int = 0, size: int | None = None) -> bytes:
        at = self.look()
        return self.tell(b"Jt" + struct.pack("<QQQ", at["jobs"], start, at["bytes"] if size is None else size))

    def end(self, number: int = 0) -> bool:
        return self.tell(b"Je" + struct.pack("<Q", number)) == b"ok"

    def probe(self, op: int, a: int = 0, b: int = 0, **more) -> tuple[int, int | None]:
        """(why it ended, what it got)"""
        check(self.start(struct.pack("<QQQ", op, a, b), **more), f"the job {op} did not start")
        at = self.wait()
        got = struct.unpack("<q", self.answer())[0] if at["bytes"] == 8 else None
        check(self.end(at["number"]), "its place is not free")       # so the next one runs in the same place
        return at["why"], got

    def job(self, name: str, size: int = 8) -> int:
        return int.from_bytes(self.kernel_read(self.place() + Q["ST_JOB"] + Q[name], size), "little")

    def place(self) -> int:
        """The STATE of the processor that has the job that started last"""
        at = self.sim.state_at + Q["ST_JOB"]
        n, last = (int.from_bytes(self.kernel_read(at + Q[k], 4), "little") for k in ("JOB_SLOTS", "JOB_STARTS"))
        places = struct.unpack(f"<{n}Q", self.kernel_read(at + Q["JOB_AT"], 8 * n))
        return next((p for p in places if int.from_bytes(self.kernel_read(p + Q["ST_JOB"] + Q["JOB_NUMBER"], 4), "little") == last), places[0])

    def alive(self) -> None:
        check(self.http("GET", "/health")[0] in (200, 404), "the machine does not answer")


def test_j01_a_job_starts_with_nothing_but_its_memory():
    m = Machine()
    for _ in range(2):
        check(m.probe(CLEAN) == (0, 0), "a register of the job had something in it")
    check(m.probe(SPIN, seconds=1)[0] == TIME and m.probe(CLEAN) == (0, 0), "a register of the last job is left")


def test_j02_a_job_reaches_its_memory_and_no_other():
    m = Machine()
    base, arena, image = m.job("JOB_BASE"), m.look()["arena"], sim.EFI_LOAD_BASE
    own, stack = base + Q["JOB_ARENA_OFF"], base + Q["JOB_STACK_OFF"]
    for at in (own, own + arena - 8, stack, stack + Q["JOB_STACK_BYTES"] - 8):
        check(m.probe(WRITE, at, 77) == (0, 77), f"its own memory at {at - base:#x} is out of reach")
    code = image + m.syms["jobs_begin"]
    check(m.probe(READ, code)[0] == 0, "the tools can't be read")
    ws = WS_ALLOC_BASE
    closed = {"its code (write)": (WRITE, code), "the box": (READ, base), "the box (write)": (WRITE, base + 4096), "the guard below its stack": (READ, stack - 8),
              "the guard above its stack": (READ, stack + Q["JOB_STACK_BYTES"]), "behind its memory": (READ, own + arena), "its data (run)": (JUMP, own + 4096),
              "the kernel's code (run)": (JUMP, image + 0x1000), "the kernel's code": (READ, image + 0x1000), "the program": (READ, image + m.syms["program_begin"]),
              "the program (run)": (JUMP, image + m.syms["program_begin"]), "address 0": (READ, 0), "the end of the addresses": (READ, 1 << 63),
              **{name: (READ, ws + Q[at]) for name, at in (("the kernel's stack", "WS_STACK_BASE"), ("the kernel's state", "WS_STATE_OFF"), ("the checked code", "WS_STAGE2_OFF"), ("the page tables", "WS_PTABLES_OFF"),
                 ("the program's checked code", "WS_EL0_CHECKED_OFF"), ("the worker's code", "WS_EL0_CODE_OFF"), ("requests", "WS_TCP_RX_OFF"), ("TLS sessions", "WS_TLS_SESS_OFF"), ("the disk's buffer", "WS_NVME_OFF"),
                 ("the program's stack", "WS_PRG_STACK_OFF"), ("the program's memory", "WS_ARENA_OFF"))},
              "the program's memory (write)": (WRITE, ws + Q["WS_ARENA_OFF"] + 4096), "the page tables (write)": (WRITE, m.job("PRG_TTBR")),
              "the console": (READ, sim.UART_MMIO), "the disk": (READ, sim.NVME_MMIO), "the network": (READ, sim.ENA_MMIO)}
    before = m.packed
    for name, (op, at) in closed.items():
        why, got = m.probe(op, at, 77)
        check(why == FAULT and got is None, f"a job reaches {name}: {why}, {got}")
    check(m.packed == before, "a job changed the program's state")
    m.alive()


def test_j03_a_job_can_ask_for_nothing():
    m = Machine()
    check(m.probe(CALL, 5) == (0, 0), "a job knows the time")
    for call in (0, *range(6, 10), *range(11, 25), 1 << 32, 2**64 - 1):
        check(m.probe(CALL, call, m.job("JOB_BASE") + Q["JOB_ARENA_OFF"] + 4096) == (0, -38), f"call {call} of a job is not refused")
    check(m.look()["jobs"] == 22, "a job started another one")
    check(m.probe(TWICE)[0] == FAULT and m.probe(AGAIN) == (0, -14), "a job got a second task")
    check(m.probe(OTHER)[0] == FAULT, "another SVC is a call")
    m.alive()


def test_j04_the_time_of_a_job_ends_and_the_network_is_served_meanwhile():
    m = Machine()
    m.claim()
    check(m.start(struct.pack("<QQQ", SPIN, 0, 0), seconds=2), "the job did not start")
    served, began = 0, time.monotonic()
    while m.look()["state"] == 1:
        r = m.mcp("kv_put", {"key": "job/calls", "value": str(served)}, token=m.token)
        check(not r.error, f"a call beside a job failed: {r}")
        served += 1
        m.sim.run_for(0.001)
        check(time.monotonic() - began < 90, "the job does not end")
    at = m.look()
    check(at["why"] == TIME and at["left"] == 0 and 2_000_000 <= at["us"] < 2_100_000, f"the time of the job: {at}")
    check(served > 3, f"only {served} calls were served beside a job")
    check(m.probe(ROUNDS, 1_000_000) == (0, 1_000_000), "the job after it")


def test_j05_nothing_of_a_job_is_left_for_the_next():
    m = Machine()
    check(m.probe(SCAN) == (0, 0), "the first job finds what the firmware left in the memory")
    for how, seconds in ((FILL, 20), (STACK, 20)):
        m.probe(how, 0x5A5A5A5A5A5A5A5A, seconds=seconds)
        why, got = m.probe(SCAN)
        check((why, got) == (0, 0), f"the next job finds what the last one wrote: {why}, {got}")
    check(m.start(struct.pack("<QQQ", FILL, 0x77, 0)), "the job did not start")
    m.sim.run_for(0.002)
    check(m.end() and m.look()["state"] == 0 and m.answer(size=1) == b"no", "a job that was given up is still there")
    check(m.probe(SCAN) == (0, 0), "the next job finds what one that was given up wrote")


def test_j06_a_job_that_fails_says_why_and_harms_nobody():
    m = Machine()
    check(m.probe(STACK)[0] == FAULT, "a stack without an end")
    for trap, why in ((1, 1), (11, 11), (64, 64), (65, FAULT), (0, FAULT), (2**63, FAULT)):
        check(m.probe(TRAP, trap)[0] == why, f"trap {trap}")
    m.alive()
    check(m.probe(CLEAN) == (0, 0), "the job after them")


def test_j07_what_starts_and_what_does_not():
    m = Machine()
    task, n = struct.pack("<QQQ", SPIN, 0, 0), m.look()["tools"]
    for what, ok in (("no task", m.start(b"")), ("a program that is not there", m.start(task, tool=n)), ("no time", m.start(task, seconds=0)), ("more than an hour", m.start(task, seconds=3601))):
        check(not ok, f"a job with {what} starts")
    places = m.look()["places"]
    check(m.look()["jobs"] == 0 and places == (1 if m.sim.cores == 1 else 3), f"{places} jobs at the same time")
    check(all(m.start(task, seconds=3600) for _ in range(places)) and not m.start(task) and m.look()["jobs"] == places, "more jobs run than there are places")
    check(m.answer(size=0) == b"no", "a job that runs has an answer")
    check(m.end() and m.start(struct.pack("<QQQ", CLEAN, 0, 0)), "no job starts after one that was given up")
    m.wait()
    check(m.answer(0, 8) == bytes(8) and m.answer(4, 4) == bytes(4) and m.answer(4, 5) == b"no" and m.answer(9, 0) == b"no" and m.answer(2**63, 1) == b"no", "parts of an answer")
    m.reboot()
    check(m.look()["state"] == 0 and m.look()["jobs"] == 0, "a job outlives its machine")
    for why, more in (("memory", {"jobs": 0}), ("a timer", {"gic": "none"})):
        k = ProgramMachine(**{"jobs": 128, **more})
        k.places, k.look, k.start = (getattr(Machine, name).__get__(k) for name in ("places", "look", "start"))
        check(k.look()["ready"] == 0 and not k.start(task, tool=0), f"a machine without {why} for jobs has them")
        Machine.alive(k)


def test_j09_a_look_can_wait_and_ends_with_the_job():
    m = Machine()
    check(m.look(200_000)["state"] == 0, "a look waits although there is no job")
    check(m.start(struct.pack("<QQQ", ROUNDS, 1000, 0)) and m.look(250_000)["state"] == 2 and m.end(), "a look ends before a short job does")
    check(m.start(struct.pack("<QQQ", SPIN, 0, 0)), "the job did not start")
    began = time.monotonic()
    at = m.look(2**32 - 1)
    check(at["state"] == 1 and 100_000 < at["us"] < 300_000 and time.monotonic() - began < 10, f"a look has no end: {at}")
    check(m.look(0)["us"] - at["us"] < 20_000, "a look that shall not wait does")
    check(m.end(), "the job goes on")
    m.alive()


def test_j10_the_sources_and_the_image_go_before_a_task():
    m = Machine()
    image = m.kernel_read(sim.EFI_LOAD_BASE + 0x1000, m.syms["image_data_end"] - 0x1000)
    sources = image[m.syms["sources_begin"] - 0x1000 : m.syms["sources_end"] - 0x1000]
    running = struct.pack("<I", 7) + b"running" + struct.pack("<I", len(image)) + image
    check(sources[:10] == struct.pack("<I", 6) + b"recipe", "the image has no sources")
    task = struct.pack("<QQQ", CLEAN, 0, 0)
    for before, want in ((0, task), (1, sources + task), (2, running + task), (3, sources + running + task)):
        for core in m.sim.started:                      # else the job is over before the test looks, and JOB_LEN is the length of its answer
            m.sim.cpu.core_freeze(core)
        check(m.start(task, before=before), f"no job starts with {before}")
        check(m.job("JOB_LEN") == len(want) and m.kernel_read(m.job("JOB_BASE"), len(want)) == want, f"what stands before the task with {before}")
        for core in m.sim.started:
            m.sim.cpu.core_freeze(core, False)
        check(m.end(), "it goes on")
    for before in (4, 255):
        check(not m.start(task, before=before), f"a job starts with {before}")
    m.alive()


def test_j08_the_most_memory_that_there_is():
    for mib in (128, 256, 512, 1024, 700):
        m = Machine(jobs=mib, blocks=1 if mib > 512 else 2)
        most = max(k for k in (128, 256, 512, 1024) if k <= mib)
        check(m.look()["arena"] == (most << 20) - Q["JOB_ARENA_OFF"], f"{mib} MiB: {m.look()}")
        check(m.probe(WRITE, m.job("JOB_BASE") + (most << 20) - 8, 5) == (0, 5), "its last bytes")
    check(ProgramMachine(jobs=100).sim.ready_reached, "a machine with little memory does not start")


def test_j11_a_machine_with_one_processor_does_it_all_as_well():
    ALWAYS["cores"] = 1
    for name, test in sorted(globals().items()):
        if name.startswith("test_j") and not name.startswith(("test_j08", "test_j11")):
            test()
            check(not Machine().sim.started, "there is no other processor to start")
