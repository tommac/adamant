#!/usr/bin/env python3
"""One task graph on one machine with one processor, on one with four, and on three machines (section 14 of the engineering plan): same module, same questions, same values, only the
place differs.

The graph is 12 leaves of equal weight, 3 nodes that join 4 of them, and a root. `here` works all of it out on the authority. `away` gives it to two other machines and
`any` lets the authority choose for each piece. Whatever is ready is asked for at the same time, each piece on a connection of its own, as an agent with its tools in parallel does.
Of four processors one serves the network and three run jobs.

Every machine is a virtual one of its own, in a process of its own, on the processor of this Mac; the courier between them is this file, on the same Mac, so the way between two
machines takes no time worth mentioning. A network adds its round trip twice to each piece.

    ADAMANT_SIM=hvf python tests/measure/graph.py [--weights 0,20000,100000] [--cores 1,4] [--runs 3] [--out FILE]
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
import json
import multiprocessing as mp
import os
from pathlib import Path
import random
import ssl
import statistics
import sys
import threading
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / p) for p in ("tests/security", "tests/bare", "tests", "tools")]

MODULE = {"module": "graph", "open": [], "cases": [], "must": """!bf2 graph
; $1 steps of work that begin with $0
fn graph(I I)->I ! (& (>= $ret 0) (< $ret 1048576)):(band (fold (range 0 (clamp $1 0 100000000)) $0 @step) 1048575)
fn step(I I)->I:(band (w+ (w* $0 1103515245) (w+ $1 12345)) 1048575)
; what four pieces come to
fn join(I I I I)->I ! (& (>= $ret 0) (< $ret 1048576)):(band (w+ (w* 31 (w+ (w* 31 (w+ (w* 31 $0) $1)) $2)) $3) 1048575)
"""}
LEAVES, WAYS = 12, ("here", "away", "any")


class Call:
    """One call on a TLS connection of its own, by OpenSSL. Everything after the first packet happens when something comes for it."""
    TLS = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    TLS.check_hostname, TLS.verify_mode = False, ssl.CERT_NONE

    def __init__(self, m, everybody: list, tool: str, **args):
        from test_code import OWNER
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_" + tool, "arguments": args}}).encode()
        self.request = (f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\nContent-Type: application/json\r\nContent-Length: {len(body)}\r\n\r\n").encode() + body
        self.m, self.tcp, self.data, self.closed, self.everybody = m, m.tcp(443), b"", False, everybody
        self.come, self.go = ssl.MemoryBIO(), ssl.MemoryBIO()
        self.tls = self.TLS.wrap_bio(self.come, self.go, server_hostname="adamant.local")
        self.tcp.connect()
        everybody.append(self)
        self.on()

    def forget(self) -> None:
        self.everybody.remove(self)

    def on(self) -> None:
        """What can be said and read now"""
        try:
            if self.request:
                self.tls.do_handshake()
                self.tls.write(self.request)
                self.request = b""
            while x := self.tls.read(65536):
                self.data += x
        except (ssl.SSLWantReadError, ssl.SSLZeroReturnError):
            pass
        while x := self.go.read(1400):
            self.m.sim.inject_rx_frame(self.tcp.frame(0x18, x))
            self.tcp.seq = (self.tcp.seq + len(x)) & 0xFFFFFFFF

    def hear(self, s) -> None:
        if s.data and s.seq == self.tcp.ack:
            self.come.write(s.data)
            self.tcp.ack = (self.tcp.ack + len(s.data)) & 0xFFFFFFFF
            self.m.sim.inject_rx_frame(self.tcp.frame(0x10))
        self.on()
        if s.flags & 5 and not self.closed:
            self.closed = True
            self.tcp.ack = (self.tcp.ack + 1) & 0xFFFFFFFF
            self.m.sim.inject_rx_frame(self.tcp.frame(0x11))

    def said(self) -> dict:
        head, _, body = self.data.partition(b"\r\n\r\n")
        if b"\r\n\r\n" not in self.data or b"200" not in head[:15]:
            raise RuntimeError(f"no answer: {self.data[:200]!r}")
        return json.loads(json.loads(body)["result"]["content"][0]["text"])


def machine(conn, cores: int, jobs: int) -> None:
    """A machine in a process of its own. Every call has a connection of its own, and the machine runs all the time."""
    from test_rest import Asker, Machine
    m = Machine(jobs, cores=cores, blocks=max(1, cores - 1), accepted=False)
    conn.send("up")
    out = {}
    while True:
        while conn.poll():
            try:
                call = conn.recv()
            except EOFError:
                call = None
            if call is None:
                return
            number, name, kw = call
            try:
                if name == "ask":
                    out[number] = Call(m, Asker.all_, **kw)
                else:
                    conn.send((number, "ok", getattr(m, name)(**kw)))
            except BaseException as e:      # noqa: BLE001 - whatever it is, the other side has to hear of it
                conn.send((number, "error", repr(e)))
        m.pump(0.05, conn.poll)
        for number, c in list(out.items()):
            if c.closed:
                try:
                    conn.send((number, "ok", c.said()))
                except RuntimeError as e:
                    conn.send((number, "error", repr(e)))
                del out[number]
                c.forget()


class Remote:
    def __init__(self, ctx, cores: int, jobs: int):
        self.conn, far = ctx.Pipe()
        self.process, self.lock, self.number, self.open = ctx.Process(target=machine, args=(far, cores, jobs), daemon=True), threading.Lock(), 0, {}
        self.process.start()
        assert self.conn.recv() == "up"
        threading.Thread(target=self.listen, daemon=True).start()

    def listen(self) -> None:
        while True:
            try:
                number, state, value = self.conn.recv()
            except (EOFError, OSError):
                for f in self.open.values():
                    f.set_exception(RuntimeError("the machine is gone"))
                return
            f = self.open.pop(number)
            f.set_result(value) if state == "ok" else f.set_exception(RuntimeError(value))

    def call(self, method: str, /, **kw):
        with self.lock:
            self.number += 1
            f = self.open[self.number] = Future()
            self.conn.send((self.number, method, kw))
        return f.result(120)

    def node(self, **kw):
        return self.call("ask", tool="node", **kw)

    def close(self) -> None:
        with self.lock:
            self.conn.send(None)
        self.process.join(5)
        self.process.kill()


class Net:
    def __init__(self, workers: int, cores: int, jobs: int):
        ctx = mp.get_context("spawn")
        self.lead, self.nodes = Remote(ctx, cores, jobs), {f"node{i + 1}": Remote(ctx, cores, jobs) for i in range(workers)}
        self.lead.call("accept", code=MODULE, source=MODULE["must"])
        me = self.lead.node(op="nodes")["this"]
        for name, r in self.nodes.items():
            this = r.node(op="nodes")["this"]
            assert self.lead.node(op="admit", name=name, public_key=this["public_key"], image_sha256=this["image_sha256"], roles=["works"], data=["/web/code/*", "arguments"], ms=60000, at_once=8).get("ok")
            assert r.node(op="admit", name="lead", public_key=me["public_key"], image_sha256=me["image_sha256"], roles=["gives"], ms=60000).get("ok")

    def close(self) -> None:
        for r in (self.lead, *self.nodes.values()):
            r.close()


def expected(seed: int, weight: int) -> int:
    def leaf(s: int) -> int:
        for i in range(min(max(weight, 0), 100000000)):
            s = (s * 1103515245 + i + 12345) & 1048575
        return s & 1048575

    def join(a: int, b: int, c: int, d: int) -> int:
        return (31 * (31 * (31 * a + b) + c) + d) & 1048575
    mid = [join(*(leaf(seed + 4 * j + i) for i in range(4))) for j in range(3)]
    return join(*mid, 7)


LATER = ("busy", "machine_busy", "too_many_pieces", "too_much_out", "nowhere_now", "workbench_full")


def run(net: Net, way: str, seed: int, weight: int) -> dict:
    """The graph once"""
    parts = {f"leaf{i}": ("graph", [seed + i, weight]) for i in range(LEAVES)}
    needs = {**{f"join{j}": [f"leaf{4 * j + i}" for i in range(4)] for j in range(3)}, "root": ["join0", "join1", "join2"]}
    seen = {"calls": 0, "moved_bytes": 0, "took_ms": 0, "away": 0, "later": 0}
    lock, ended = threading.Lock(), threading.Condition()

    def add(**kw) -> None:
        with lock:
            for k, v in kw.items():
                seen[k] += v

    def ask(who: Remote, **kw) -> dict:
        """The answer; the same question again while it is not there yet"""
        while True:
            r = who.node(**kw)
            add(calls=1)
            if r.get("state") not in ("working", "received") and r.get("error") not in LATER:
                return r
            add(later=1)
            if "error" in r:            # there is no room: there will be some when another piece has its answer
                with ended:
                    ended.wait(0.1)

    def piece(fn: str, args: list[int]) -> int:
        r = ask(net.lead, op="place", module="graph", function=fn, arguments=args, where=way, payload=True, ms=max(2000, min(60000, weight // 20)), steps=min(100_000_000, 1_000_000 + 40 * weight))
        if r.get("state") == "given":
            number = r["number"]
            for item in r["carry"]:
                reply = ask(net.nodes[item["to"]], op="carry", **{k: item[k] for k in ("text", "signature", "module", "arguments") if k in item})["reply"]
                add(moved_bytes=len(json.dumps(item)) + len(json.dumps(reply)))
                net.lead.node(op="carry", text=reply["text"], signature=reply["signature"])      # received, or done
                add(calls=1)
            r = ask(net.lead, op="work", number=number)
            add(away=1)
        if "result" not in r:
            raise RuntimeError(f"{fn} {args}: {r}")
        add(took_ms=r.get("took_ms", 0))
        with ended:
            ended.notify()
        return r["result"]
    done: dict[str, int] = {}
    started = time.perf_counter()
    with ThreadPoolExecutor(LEAVES + 4) as pool:
        out = {pool.submit(piece, *what): p for p, what in parts.items()}
        while "root" not in done:
            for f in wait(out, return_when=FIRST_COMPLETED).done:
                done[out.pop(f)] = f.result()
            for p in [p for p in needs if p not in done and p not in out.values() and all(x in done for x in needs[p])]:
                out[pool.submit(piece, "join", [done[x] for x in needs[p]] + [7] * (4 - len(needs[p])))] = p
        seconds = time.perf_counter() - started
    return {"value": done["root"], "seconds": seconds, **seen, "pieces": len(done)}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--weights", default="0,20000,100000")
    ap.add_argument("--cores", default="1,4")
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--jobs", type=int, default=256, help="MiB of memory for each job")
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    os.environ["ADAMANT_SIM"] = "hvf"
    rows, seed, cores, weights = [], 1000, [int(c) for c in a.cores.split(",")], [int(w) for w in a.weights.split(",")]
    for again in range(a.runs):             # each kind of machine in turn, so that what else this Mac does meets all of them
        for c in cores:
            net = Net(2, c, a.jobs)
            order = [(w, way) for w in weights for way in WAYS]
            random.Random(again).shuffle(order)
            try:
                run(net, "here", 1, 0)      # the first question of a machine compiles nothing, but its pages are new
                for weight, way in order:
                    seed += 100             # other questions each time, so that nothing is answered from before
                    r = run(net, way, seed, weight)
                    if r["value"] != expected(seed, weight):
                        raise SystemExit(f"{way}, weight {weight}: {r['value']} is not what the graph comes to")
                    rows.append({"weight": weight, "way": way, "cores": c, "seed": seed, "load": os.getloadavg()[0], **r})
                    print(f"{weight:>9} {c} processors {way:5} {r['seconds'] * 1000:9.1f} ms  computing {r['took_ms']:6} ms  away {r['away']:2}/{r['pieces']}  calls {r['calls']:5}  asked again {r['later']:4}  moved {r['moved_bytes']:7} bytes", flush=True)
            finally:
                net.close()
    print()
    for w in weights:
        med = {(c, way): statistics.median(r["seconds"] for r in rows if (r["weight"], r["cores"], r["way"]) == (w, c, way)) for c in cores for way in WAYS}
        for c in cores:
            print(f"{w:>9} steps a leaf, {c} processors: " + "  ".join(f"{way} {med[c, way] * 1000:.0f} ms" for way in WAYS))
    if a.out:
        a.out.write_text(json.dumps({"what": __doc__.split("\n\n")[0].replace("\n", " "), "host": os.uname().machine, "job_mib": a.jobs, "runs": rows}, indent=1) + "\n")


if __name__ == "__main__":
    main()
