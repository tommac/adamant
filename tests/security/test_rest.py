"""Requests that wait for a job (metal/tcp.bfc, bare/machine.bfc): one that needs the workbench stays where it is while everybody else is served, and is answered when its job has ended.

So several clients can ask at the same time and each asks once. The time that a request may wait and the number of those that may are limited, and what a client that waits
says or does meanwhile must not hurt anybody.
"""
from __future__ import annotations

import json
import time

from harness import EQU as Q, Seg, Tcp, check
from test_arch import burn
from test_code import OWNER, Machine as CodeMachine
from test_jobs import Machine as JobMachine
from test_nodes import Key, SLOW
from test_tls import Client

SHORT = 100             # argument of slow: a job of about a quarter of a second


class Shared(Tcp):
    """One of several connections: what comes for another one goes there."""
    m: "Machine"

    def send(self, flags: int, data: bytes = b"", seq: int | None = None, ack: int | None = None, step: int = 30_000_000) -> list[Seg]:
        self.m.deal()
        self.sim.inject_rx_frame(self.frame(flags, data, seq, ack))
        self.sim.step_os(step)
        return self.take()

    def take(self) -> list[Seg]:
        return self.m.deal(self)


class Machine(CodeMachine, JobMachine):
    def __init__(self, jobs: int = 256, accepted: bool = True, **more):
        super().__init__(jobs, **more)
        if accepted:
            self.accept(SLOW, SLOW["must"])
        self.seeds = 100

    def accept(self, code: dict, source: str) -> dict:
        self.sim.waits_for_rest = True
        try:
            return super().accept(code, source)
        finally:
            self.sim.waits_for_rest = False     # the clients here come and go while others wait

    def run_job(self, n: int, ms: int = 20000) -> dict:
        return {"op": "run", "module": "slow", "function": "slow", "arguments": [n], "steps": 3_000_000, "ms": ms}

    def occupy(self) -> None:
        """Every processor for jobs has one and stands still, so what is asked for now waits. After ten seconds the machine would call them lost."""
        for core in (1, 2, 3):
            self.sim.cpu.core_freeze(core, True)
        for i in range(3):
            c = self.client().ask("code", flags=0x19, **self.run_job(SHORT + 500 + i))
            self.until(lambda: c.done, 3)
            check(c.said()["state"] == "working", f"{c.said()}")

    def go_on(self) -> None:
        for core in (1, 2, 3):
            self.sim.cpu.core_freeze(core, False)

    def client(self, src: int | None = None) -> "Asker":
        self.seeds += 1
        return Asker(self, self.seeds, src=src).open()

    def waiting(self) -> int:
        return len(self.sim.resting())

    def tcp(self, port: int = 80, sport: int | None = None, **kw) -> Shared:
        self.port += 1
        t = Shared(self.sim, sport or self.port, port, **kw)
        t.m = self
        return t

    def deal(self, me: Shared | None = None) -> list[Seg]:
        """Give each client what is for it, and return what is for `me`."""
        frames, self.sim.client_rx_frames[:] = list(self.sim.client_rx_frames), []
        out = []
        for f in frames:
            if len(f) >= 54 and f[12:14] == b"\x08\x00" and f[23] == 6:
                s = Seg(f)
                if me and (me.sport, me.src_ip) == (s.dport, s.dst):
                    out.append(s)
                    continue
                for c in Asker.all_:
                    if c.m is self and (c.tcp.sport, c.tcp.src_ip) == (s.dport, s.dst):
                        c.hear(s)
        return out

    def pump(self, seconds: float = 0.002, wake=None) -> None:
        """Let the machine work, until it has said something at most."""
        self.sim.wake = lambda: self.sim.client_rx_frames or (wake and wake())
        self.sim.run_for(seconds)
        self.sim.wake, self.sim.idle_until = None, 0.0
        self.deal()

    def until(self, what, limit: float = 30) -> float:
        began = time.monotonic()
        while not what():
            check(time.monotonic() - began < limit, "it does not happen")
            self.pump()
        return time.monotonic() - began


class Asker(Client):
    """A client that asks and goes on; what comes for it is given to it by Machine.pump."""
    all_: list["Asker"] = []

    def __init__(self, m, seed, src=None):
        super().__init__(m, seed, src=src)
        self.asked = self.when = 0.0
        Asker.all_.append(self)

    def forget(self) -> None:
        Asker.all_.remove(self)

    def hear(self, s: Seg) -> None:
        if s.data and s.seq == self.tcp.ack:
            self.wire += s.data
            self.tcp.ack = (self.tcp.ack + len(s.data)) & 0xFFFFFFFF
            self.m.sim.inject_rx_frame(self.tcp.frame(0x10))
        if s.flags & 5 and not self.closed:
            self.closed = True
            self.tcp.ack = (self.tcp.ack + 1) & 0xFFFFFFFF
            self.m.sim.inject_rx_frame(self.tcp.frame(0x11))
        self.parse()
        if self.data and not self.when:
            self.when = time.monotonic()

    def ask(self, tool: str, token: str = OWNER, flags: int = 0x18, stay: bool = False, **args) -> "Asker":
        """Send the call, and don't wait for its answer."""
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_" + tool, "arguments": args}}).encode()
        head = f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {token}\r\nContent-Type: application/json\r\nContent-Length: {len(body)}\r\n" + ("Connection: keep-alive\r\n" if stay else "")
        self.data, self.asked, self.when = b"", time.monotonic(), 0.0
        self.say(self.seal(23, head.encode() + b"\r\n" + body), flags)
        return self

    def say(self, data: bytes, flags: int = 0x18) -> None:
        parts = [data[i : i + 1400] for i in range(0, len(data), 1400)] or [b""]
        for i, x in enumerate(parts):
            f = flags if i == len(parts) - 1 else 0x18
            self.m.sim.inject_rx_frame(self.tcp.frame(f, x))
            self.tcp.seq = (self.tcp.seq + len(x) + (f & 1)) & 0xFFFFFFFF
        self.m.pump()

    @property
    def done(self) -> bool:
        head, _, body = self.data.partition(b"\r\n\r\n")
        return b"ontent-" in head and len(body) >= int(next(x for x in head.decode().split("\r\n") if x.lower().startswith("content-length")).split(":")[1])

    def said(self):
        """What the tool says"""
        check(self.done, f"no answer: {self.data[:80]!r}, alert {self.alert}, closed {self.closed}")
        text = json.loads(self.data.partition(b"\r\n\r\n")[2])["result"]["content"][0]["text"]
        return json.loads(text) if text[:1] == "{" else text


def test_r01_several_ask_at_the_same_time_and_each_asks_once():
    m = Machine()
    alone = m.client().ask("code", **m.run_job(SHORT))
    one = m.until(lambda: alone.done)
    check(alone.said()["ok"] and one > 0.05, f"a job that says something about time: {one:.3f} s, {alone.said()}")
    some = [m.client() for _ in range(7)]
    six, other = some[:6], some[6]
    began = time.monotonic()
    for i, c in enumerate(six):
        c.ask("code", **m.run_job(SHORT + 1 + i))
    check(m.waiting() == 6 and not any(c.data for c in six), f"{m.waiting()} wait")
    other.ask("kv_put", key="beside", value="1")
    quick = m.until(lambda: other.done)
    check(other.said().get("ok") and quick < one / 2 and m.waiting() >= 4, f"somebody else waits {quick:.3f} s for them")
    m.until(lambda: all(c.done for c in six))
    took = time.monotonic() - began
    check(all(c.said().get("ok") and "result" in c.said() for c in six), f"{[c.said() for c in six]}")
    check(took < 4 * one, f"six jobs of {one:.3f} s on three processors took {took:.3f} s")
    check(m.waiting() == 0 and all(c.alert == 0 and c.closed for c in six), "something is left")
    # each has the answer to its own question
    for i, c in enumerate(six):
        check(m.code("run", **{k: v for k, v in m.run_job(SHORT + 1 + i).items() if k != "op"})["result"] == c.said()["result"], f"question {i} got another answer")


def test_r02_the_wait_has_an_end_and_the_question_stays():
    m = Machine()
    m.occupy()
    c = m.client().ask("code", stay=True, **m.run_job(SHORT))
    check(m.waiting() == 1, "it does not wait")
    took = m.until(lambda: c.done)
    check(Q["REST_SECONDS"] <= took < Q["REST_SECONDS"] + 1 and c.said()["state"] == "working", f"after {took:.2f} s: {c.said()}")
    check(not c.closed and m.waiting() == 0, "the connection is gone")
    # the same question on the same connection finds what the first one asked for
    c.ask("code", stay=True, **m.run_job(SHORT))
    check(m.waiting() == 1 and not c.data, "the connection does not take another request")
    m.go_on()
    took = m.until(lambda: c.done)
    check("result" in c.said() and took < 5 and not c.closed, f"after {took:.2f} s: {c.said()}")
    c.ask("status")
    m.until(lambda: c.done, 2)
    check(c.said()["os"], "a third one")


def test_r03_a_client_that_goes_leaves_nothing():
    m = Machine()
    m.occupy()
    cs = [m.client() for _ in range(3)]
    for c in cs:
        c.ask("code", **m.run_job(SHORT))
    check(m.waiting() == 3, f"{m.waiting()} wait")
    m.sim.inject_rx_frame(cs[0].tcp.frame(0x04))        # reset
    m.pump()
    check(m.waiting() == 2, "one that was reset waits")
    cs[1].say(b"", 0x11)                                # the end of its side: whoever says that may not listen any more
    m.until(lambda: cs[1].done, 2)
    check(cs[1].said()["state"] == "working" and cs[1].closed and m.waiting() == 1, "one that ends its side hears nothing")
    cs[2].say(cs[2].seal(21, b"\1\0"))                  # the same in TLS
    m.until(lambda: cs[2].closed, 2)
    check(m.waiting() == 0, "one that said goodbye waits")
    one = m.client().ask("code", flags=0x19, **m.run_job(SHORT))
    m.until(lambda: one.done, 3)
    check(one.said()["state"] == "working", "the end of its side comes with the request")
    check(m.ask("status")["os"], "the machine is gone")


def test_r04_only_some_can_wait():
    m = Machine()
    tasks = [m.ask("factotum", op="mint_cap", ns_mask=1, rights=1, budget={"steps": 400000, "writes": 100, "bytes": 100000})["token"] for _ in range(4)]
    m.occupy()
    most = Q["REST_MOST"]
    cs = [m.client(0x0A000100 + i) for i in range(most + 4)]
    for i, c in enumerate(cs[:most]):
        c.ask("code", tasks[i // 3], **m.run_job(SHORT + i))
    check(m.waiting() == most, f"{m.waiting()} wait")
    late = cs[most].ask("code", tasks[3], **m.run_job(SHORT + 20))
    took = m.until(lambda: late.done)
    check(late.said()["state"] == "working" and took < 2.5 and m.waiting() == most, f"one more after {took:.2f} s: {late.said()}")
    beside = cs[most + 1].ask("status")
    check(m.until(lambda: beside.done) < 0.5, "somebody who does not need the workbench waits")
    # one that goes makes room for another one
    m.sim.inject_rx_frame(cs[1].tcp.frame(0x04))
    m.pump()
    check(m.waiting() == most - 1, "one that was reset waits")
    check(cs[most + 2].ask("code", tasks[3], **m.run_job(SHORT + 20)) and m.waiting() == most, "there is no room for another one")
    # more bytes behind a request that waits belong to nobody, and hurt nobody
    cs[0].say(cs[0].seal(23, b"x" * 1000))
    beside = cs[most + 3].ask("status")
    check(m.until(lambda: beside.done) < 0.5 and m.waiting() >= most - 1, "more bytes")
    m.go_on()
    m.until(lambda: all(c.done for c in cs[2:most]))
    check(all("result" in c.said() for c in cs[2:most]), f"{[c.said() for c in cs[2:most]]}")


def test_r05_a_list_of_arguments_is_worked_out_at_the_same_time():
    m = Machine()
    for core in (1, 2, 3):
        m.sim.cpu.core_freeze(core, True)           # none can finish before the others have begun
    c = m.client().ask("run", module="slow", **{"with": [SHORT + 1, SHORT + 2, SHORT + 3]})
    m.until(lambda: [p["state"] for p in m.places()][:3] == [1, 1, 1], 5)
    check(not c.done, f"an answer before any of them was worked out: {c.data!r}")
    m.go_on()
    m.until(lambda: c.done)
    lines = c.said().split("\n")
    check([x.split(" = ")[0] for x in lines] == [f"slow({SHORT + i})" for i in (1, 2, 3)] and all(x.split(" = ")[1].isdigit() for x in lines), f"{lines}")
    c = m.client().ask("run", module="slow", each=f"{SHORT + 1}..{SHORT + 5}")
    m.until(lambda: c.done)
    check(c.said().split("\n")[:3] == lines and len(c.said().split("\n")) == 5, f"{c.said()!r}")


def test_r06_a_wait_costs_what_one_call_costs():
    m = Machine()
    task = m.ask("factotum", op="mint_cap", ns_mask=1, rights=1, budget={"steps": 100000, "writes": 100, "bytes": 100000})["token"]

    def count() -> tuple[dict, int]:
        return m.mcp("status", {}, token=task).data["you"]["left"], m.state("ST_AUDIT_COUNT", 4)

    def spent(n: int, waits: bool) -> list[int]:
        """What the task pays for one question, and the lines in the log"""
        before, lines = count()
        c = m.client().ask("code", token=task, **m.run_job(n))
        check(m.waiting() == waits, "it waits, or it does not")
        m.until(lambda: c.done)
        check("result" in c.said(), f"{c.said()}")
        after, now = count()
        return [before[k] - after[k] for k in ("steps", "writes", "bytes")] + [now - lines]
    waited, there = spent(SHORT + 50, True), spent(SHORT + 50, False)
    check(waited[1:] == there[1:] and waited[0] > 0 == there[0], f"a wait costs more: {waited} and {there}")


def test_r07_the_program_stops_or_starts_again_while_somebody_waits():
    m = Machine()
    c = m.client()
    c.ask("code", **m.run_job(SHORT + 50))
    check(m.waiting() == 1, "it does not wait")
    m.limit(0.05)
    check(burn(m, b"n", 1 << 40) is None, "it ended")
    m.ready()
    m.limit(300)
    m.until(lambda: c.done)
    check(c.said().get("ok") and "result" in c.said(), f"stopped in somebody else's message: {c.data!r}")
    c = m.client().ask("code", **m.run_job(SHORT + 51))
    check(m.waiting() == 1, "it does not wait")
    m.limit(0.2)
    check(burn(m, b"w", 1 << 40) is None, "it ended")
    m.ready()
    m.limit(300)
    check(m.prg("PRG_LOST") == 1, "it did not start again")
    m.until(lambda: c.done, 20)
    check(b"HTTP/1.1 " == c.data[:9] and c.closed, f"started again: {c.data!r}")
    check(m.waiting() == 0 and (b"request_stopped" in c.data or b"result" in c.data), f"it is not told what happened: {c.data[-300:]!r}")
    said = m.ask("status")
    check(isinstance(said, dict) and said.get("os"), f"the machine is gone: {said}, {c.data[-300:]!r}")


def test_r08_without_other_processors_it_is_the_same():
    m = Machine(cores=1, blocks=1)
    cs = [m.client() for _ in range(3)]
    for i, c in enumerate(cs):
        c.ask("code", **m.run_job(SHORT // 4 + i))
    other = m.client().ask("status")
    m.until(lambda: other.done, 5)
    m.until(lambda: all(c.done for c in cs))
    check(all("result" in c.said() for c in cs), f"{[c.said() for c in cs]}")


def test_r09_the_machine_chooses_by_what_questions_took():
    m = Machine(cores=1, blocks=1)
    this = m.ask("node", op="nodes")["this"]
    r = m.ask("node", op="admit", name="far", public_key=Key("far").public, image_sha256=this["image_sha256"], roles=["works"], data=["/web/code/*", "arguments"], ms=60000, at_once=8)
    check(r.get("ok"), f"not admitted: {r}")

    def together(ms: int, *numbers: int) -> list[str]:
        """Where pieces are worked out that are asked for at the same time, each with the limit of `ms`"""
        cs = [m.client() for _ in numbers]
        for c, n in zip(cs, numbers):
            c.ask("node", op="place", module="slow", function="slow", arguments=[n], where="any", ms=ms, steps=3_000_000)
        m.until(lambda: all(c.done for c in cs))
        check(all("result" in c.said() or c.said().get("state") == "given" for c in cs), f"{[c.said() for c in cs]}")
        return [c.said().get("where", "here") for c in cs]
    # nothing is known about questions with this limit, so one that waits may take all of it, and the way to the other machine counts as a second
    check(together(30000, SHORT, SHORT + 1) == ["here", "far"], "the second one waits here for up to 30 seconds")
    # now it is known: a fraction of a second
    check(together(30000, SHORT + 2, SHORT + 3) == ["here", "here"], "the second one goes away, though it would have its turn here sooner")
    # that says nothing about questions of another kind. The other machine has a piece that may take 30 seconds: less than 40, more than 20
    check(together(40000, SHORT + 4, SHORT + 5) == ["here", "far"], "what other questions took is taken for these")
    check(together(20000, SHORT + 6, SHORT + 7) == ["here", "here"], "what waits at the other machine does not count")
