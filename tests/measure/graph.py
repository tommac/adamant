#!/usr/bin/env python3
"""One task graph on one machine, and on three (section 14 of the engineering plan): same module, same questions, same values, only the place differs.

The graph is 12 leaves of equal weight, 3 nodes that join 4 of them, and a root. `here` works all of it out on the authority. `away` gives it to two other machines and
`any` lets the authority choose for each piece. Every machine is a virtual one of its own, in a process of its own, on the processor of this Mac; the courier between them
is this file, on the same Mac, so the way between two machines takes no time worth mentioning. A network adds its round trip twice to each piece.

    ADAMANT_SIM=hvf python tests/measure/graph.py [--weights 0,20000,100000,150000] [--runs 3] [--out FILE]
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
from pathlib import Path
import queue
import random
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


def machine(conn) -> None:
    """A machine in a process of its own, which answers one call after another"""
    from test_code import Machine
    m = Machine()
    conn.send("up")
    while (call := conn.recv()) is not None:
        name, kw = call
        try:
            conn.send(("ok", getattr(m, name)(**kw) if name != "accept" else m.accept(**kw)))
        except BaseException as e:      # noqa: BLE001 - whatever it is, the other side has to hear of it
            conn.send(("error", repr(e)))


class Remote:
    def __init__(self, ctx):
        self.conn, far = ctx.Pipe()
        self.process, self.lock, self.bytes = ctx.Process(target=machine, args=(far,), daemon=True), threading.Lock(), 0
        self.process.start()

    def call(self, method: str, /, **kw):
        with self.lock:
            self.conn.send((method, kw))
            state, value = self.conn.recv()
        if state != "ok":
            raise RuntimeError(value)
        return value

    def node(self, wait: bool = True, **kw):
        return self.call("ask", tool="node", wait=wait, **kw)


class Net:
    def __init__(self, workers: int):
        ctx = mp.get_context("spawn")
        self.lead, self.nodes = Remote(ctx), {f"node{i + 1}": Remote(ctx) for i in range(workers)}
        for r in (self.lead, *self.nodes.values()):
            assert r.conn.recv() == "up"
        self.lead.call("accept", code=MODULE, source=MODULE["must"])
        me = self.lead.node(op="nodes")["this"]
        for name, r in self.nodes.items():
            this = r.node(op="nodes")["this"]
            assert self.lead.node(op="admit", name=name, public_key=this["public_key"], image_sha256=this["image_sha256"], roles=["works"], data=["/web/code/*", "arguments"], ms=60000, at_once=8).get("ok")
            assert r.node(op="admit", name="lead", public_key=me["public_key"], image_sha256=me["image_sha256"], roles=["gives"], ms=60000).get("ok")

    def close(self) -> None:
        for r in (self.lead, *self.nodes.values()):
            r.conn.send(None)
            r.process.join(5)
            r.process.kill()


def expected(seed: int, weight: int) -> int:
    def leaf(s: int) -> int:
        for i in range(min(max(weight, 0), 100000000)):
            s = (s * 1103515245 + i + 12345) & 1048575
        return s & 1048575

    def join(a: int, b: int, c: int, d: int) -> int:
        return (31 * (31 * (31 * a + b) + c) + d) & 1048575
    mid = [join(*(leaf(seed + 4 * j + i) for i in range(4))) for j in range(3)]
    return join(*mid, 7)


def run(net: Net, way: str, seed: int, weight: int) -> dict:
    """The graph once. Everything that is ready is asked for at once, as an agent with its tools in parallel would."""
    done: dict[str, int] = {}
    parts = {f"leaf{i}": ("graph", [seed + i, weight]) for i in range(LEAVES)}
    needs = {**{f"join{j}": [f"leaf{4 * j + i}" for i in range(4)] for j in range(3)}, "root": ["join0", "join1", "join2"]}
    open_, here, places, calls, moved, took = {}, {}, {}, 0, 0, 0
    back: queue.Queue = queue.Queue()
    todo = {n: queue.Queue() for n in net.nodes}

    def courier(name: str) -> None:
        while (item := todo[name].get()) is not None:
            back.put(net.nodes[name].node(op="carry", **{k: item[k] for k in ("text", "signature", "module", "arguments") if k in item})["reply"])
    threads = [threading.Thread(target=courier, args=(n,), daemon=True) for n in net.nodes]
    for t in threads:
        t.start()
    started = time.perf_counter()
    while "root" not in done:
        moving = False
        ready = [p for p in (*parts, *needs) if p not in done and p not in open_ and all(x in done for x in needs.get(p, ()))]
        for p in ready:
            fn, args = parts.get(p) or ("join", [done[x] for x in needs[p]] + [7] * (4 - len(needs[p])))
            r = net.lead.node(wait=False, op="place", module="graph", function=fn, arguments=args, where=way, payload=True, ms=max(2000, min(60000, weight // 20)), steps=min(100_000_000, 1_000_000 + 40 * weight))
            calls += 1
            if r.get("state") == "given":
                open_[p], places[p] = r["number"], r["where"]
                for item in r["carry"]:
                    moved += len(json.dumps(item))
                    todo[item["to"]].put(item)
                moving = True
            elif "result" in r:
                if "--show" in sys.argv:
                    print(r)
                done[p], places[p] = r["result"], r.get("where", "here")
                took += r.get("took_ms", 0)
                moving = True
            elif r.get("state") == "working" or r.get("error") in ("busy", "machine_busy", "too_many_pieces", "too_much_out", "nowhere_now"):
                here[p] = r             # asked again later: 8 pieces of one task out at a time, one job at a time here
                if way == "here":
                    break               # one job at a time: the next question waits for this one
            else:
                raise RuntimeError(f"{p}: {r}")
        while not back.empty():
            reply = back.get()
            moved += len(json.dumps(reply))
            net.lead.node(wait=False, op="carry", text=reply["text"], signature=reply["signature"])
            calls += 1
            moving = True
        for p, number in list(open_.items()):
            r = net.lead.node(wait=False, op="work", number=number)
            calls += 1
            if r["state"] == "done":
                done[p] = r["result"]
                took += r["took_ms"]
                del open_[p]
                moving = True
            elif r["state"] not in ("given", "received"):
                raise RuntimeError(f"{p}: {r}")
        if not moving:
            time.sleep(0.001)
    seconds = time.perf_counter() - started
    for q in todo.values():
        q.put(None)
    for t in threads:
        t.join()
    return {"value": done["root"], "seconds": seconds, "calls": calls, "moved_bytes": moved, "took_ms": took,
            "away": sum(w != "here" for w in places.values()), "pieces": len(places)}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--weights", default="0,20000,100000,150000")
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    os.environ["ADAMANT_SIM"] = "hvf"
    net, rows, seed = Net(2), [], 1000
    order = [(int(w), way) for w in a.weights.split(",") for way in WAYS for _ in range(a.runs)]
    random.Random(1).shuffle(order)
    try:
        for weight, way in order:
            seed += 100                 # other questions each time, so that nothing is answered from before
            r = run(net, way, seed, weight)
            if weight <= 200000 and r["value"] != expected(seed, weight):
                raise SystemExit(f"{way}, weight {weight}: {r['value']} is not what the graph comes to")
            rows.append({"weight": weight, "way": way, "seed": seed, "load": os.getloadavg()[0], **r})
            print(f"{weight:>9} {way:5} {r['seconds'] * 1000:9.1f} ms  computing {r['took_ms']:6} ms  away {r['away']:2}/{r['pieces']}  calls {r['calls']:5}  moved {r['moved_bytes']:7} bytes", flush=True)
    finally:
        net.close()
    print()
    for w in sorted({r["weight"] for r in rows}):
        med = {way: statistics.median(r["seconds"] for r in rows if (r["weight"], r["way"]) == (w, way)) for way in WAYS}
        print(f"{w:>9} steps a leaf: " + "  ".join(f"{way} {med[way] * 1000:.0f} ms" for way in WAYS) + f"  one machine / three: {med['here'] / min(med['away'], med['any']):.2f}")
    if a.out:
        a.out.write_text(json.dumps({"what": __doc__.split("\n")[0], "host": os.uname().machine, "runs": rows}, indent=1) + "\n")


if __name__ == "__main__":
    main()
