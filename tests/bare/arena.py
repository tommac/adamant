#!/usr/bin/env python3
"""A freestanding image under stress: arena.py IMAGE sizes | exhaust | calls [N] | late | halves | cuts | speed"""
from __future__ import annotations

import os
import json
import sys
import time
from pathlib import Path

from unicorn import UC_HOOK_MEM_WRITE

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "tools"), str(Path(__file__).resolve().parent)]
from machine import ARENA, TRAPS, Cut, Disk, Late, Stopped  # noqa: E402
from signer import Arena  # noqa: E402

MB = 1 << 20


def call(tool: str, **args) -> bytes:
    return json.dumps({"jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": {"name": "adamant_" + tool, "arguments": args}}, separators=(",", ":")).encode()


def data(b: bytes) -> dict:
    return json.loads(json.loads(b)["result"]["content"][0]["text"])


def sizes(image: bytes) -> None:
    for mb in (12, 16, 20, 24, 32, 48, 64, 96, 128):
        m = Arena(image, Disk(), size=mb * MB)
        try:
            a = data(m.ask(call("kv_put", key="a", value="1", commit=True)))
            for i in range(20):
                a = data(m.ask(call("put_file", path="/f%d" % i, content="x" * 20000, commit=True)))
        except (Stopped, ValueError, KeyError) as e:
            a = repr(e)[:100]
        print(f"{mb:4} MiB: {'ok' if isinstance(a, dict) and a.get('durable') else a}, traps {[TRAPS.get(t, t) for t, _ in m.traps][:3]}, lost {m.lost}, "
              f"most alive {m.number(248)}, collections {m.number(240)}", flush=True)


def exhaust(image: bytes) -> None:
    """Calls that need more than there is, again and again: each ends by itself, and what was there before it is there after it, committed or not.
    32 MiB, because with 36 and more the volume is full before the memory is, and nothing ends."""
    m = Arena(image, Disk(), size=32 * MB)
    assert data(m.ask(call("kv_put", key="kept", value="committed", commit=True)))["durable"]
    assert data(m.ask(call("put_file", path="/draft", content="not committed")))["ok"]
    assert data(m.ask(call("kv_put", key="loose", value="not committed either")))["ok"]
    big, ended, again, seen, alive = "y" * 190000, 0, 0, 0, []
    for i in range(400):
        n = len(m.traps)
        a = m.ask(call("put_file", path="/big%d" % i, content=big))
        assert m.lost == 0
        if a:                       # also after a trap: the message was taken once more, with more collections, and that was enough
            assert data(a).get("ok") is not None and len(m.traps) - n < 2, a[:200]
            again += len(m.traps) > n
            continue
        assert len(m.traps) - n == 2, m.traps[n:]
        ended += 1
        assert data(m.ask(call("kv_get", key="kept")))["value"] == "committed"
        assert data(m.ask(call("kv_get", key="loose")))["value"] == "not committed either"
        d = data(m.ask(call("get_file", path="/draft", source="staged")))
        assert d["content"] == "not committed", d
        seen += 1
        alive.append(m.number(232))
        if ended == 12:
            break
    print(f"{again} of {i + 1} calls got their answer the second time, {ended} ended with {sorted({TRAPS[t] for t, _ in m.traps})}; the state was whole after each; alive after them {alive[0]} to {alive[-1]}, "
          f"traps survived {m.number(256)}")
    assert ended == 12 and again > 0 and alive[-1] == max(alive)
    a = data(m.ask(call("rollback")))
    a = data(m.ask(call("kv_put", key="after", value="1", commit=True)))
    print("after them:", a)
    assert a["durable"]


def calls(image: bytes) -> None:
    """N calls of every kind, and what is alive at each tenth. It is read after a commit and a collection, so that the same number of drafts is there every time. The log and the
    history have a fixed length, and are filled first."""
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 10000
    m = Arena(image, Disk(), size=64 * MB)
    m.ask(call("put_file", path="/p", content="page 0", commit=True))
    t, alive, filled = time.time(), [], 7000
    kinds = (lambda i: call("kv_put", key="k%d" % (i % 40), value=str(i)), lambda i: call("kv_get", key="k%d" % (i % 40)), lambda i: call("list_files"), lambda i: call("status"),
             lambda i: call("get_file", path="/p"), lambda i: call("put_file", path="/p", content="page %d" % i), lambda i: b'{"jsonrpc":"2.0","id":1,"method":"tools/list"}',
             lambda i: b"{ broken", lambda i: call("search", text="page"), lambda i: call("commit") if i % 20 == 9 else call("kv_scan", prefix="k1"))
    for i in range(filled + n):
        a = m.ask(kinds[i % 10](i))
        assert a, (i, m.traps)
        if i + 1 >= filled and (i + 1 - filled) % (n // 10) == 0:
            m.ask(call("commit"))
            g = m.number(240)
            while m.number(240) == g:        # up to the next collection
                m.ask(kinds[3](i))
            alive.append(m.number(232))
            print(f"{i + 1} calls: {alive[-1]} bytes alive, {m.number(240)} collections, {time.time() - t:.0f} s", flush=True)
    assert not m.traps and m.lost == 0
    alive = alive[1:]                        # the first reading leaves 6 KB behind, once
    print(f"alive during {n} calls after the first {filled}: {min(alive)} to {max(alive)} bytes")
    assert max(alive) - min(alive) < 1024, "memory grows"


def late(image: bytes) -> None:
    """A run that is ended from outside at any moment: the next one starts from the disk and has all that was answered as durable."""
    disk, kept, ended = Disk(), 0, 0
    m = Arena(image, disk, size=48 * MB)
    m.ask(call("kv_put", key="n", value="0", commit=True))
    for i in range(1, 200):
        m.cpu.close()
        m = Arena(image, disk, size=48 * MB, ms=0)
        assert (got := int(data(m.ask(call("kv_get", key="n")))["value"])) in (kept, i - 1), (got, kept, i)
        kept = got
        if i % 12 == 1:             # what a call takes now, on a computer that may have other work to do
            t = time.time()
            m.ask(call("kv_put", key="n", value=str(kept), commit=True))
            one = (time.time() - t) * 1000
        m.ms = max(1, round(one * (i % 12) / 5))
        try:
            for _ in range(3):
                m.ask(call("search", text="n"))
            assert data(m.ask(call("kv_put", key="n", value=str(i), commit=True)))["durable"]
            kept = i
        except Late:
            ended += 1
    print(f"{ended} of 199 runs ended from outside; every restart had the last value that was answered as durable, or the one that was being written")
    assert ended > 20 and ended < 199


def halves(image: bytes) -> None:
    """The collector moves the state from one half of the heap to the other. Whoever stops the program (kernel/program.bfc, prog_overtime) may do it whenever word 216 is not 1, so
    after every single write of these words the state has to be in the half that is in use, or 216 is 1."""
    os.environ["BARE_CPU"] = "soft"             # only Unicorn tells of single writes
    m = Arena(image, Disk(), size=48 * MB)
    m.ask(call("kv_put", key="a", value="1", commit=True))
    seen = {"writes": 0, "moves": 0}

    def wrote(uc, _access, at, _size, value, _user) -> None:
        w = {k: m.number(k) for k in (0, 8, 200, 216)} | {at - ARENA: value}
        seen["writes"] += 1
        seen["moves"] += at == ARENA
        assert w[216] == 1 or w[0] <= w[8] < w[0] + w[200], f"word {at - ARENA} is written while the collector may be stopped, and the state is not in the half in use: {w}"
    for at in (0, 8, 216):
        m.cpu.uc.hook_add(UC_HOOK_MEM_WRITE, wrote, begin=ARENA + at, end=ARENA + at + 7)
    for i in range(60):
        assert data(m.ask(call("put_file", path="/f%d" % (i % 4), content="x" * 60000)))["ok"]
    assert seen["moves"] > 10, seen
    print(f"{seen['moves']} collections, {seen['writes']} writes: the state was never outside the half in use while the program could be stopped")


def cuts(image: bytes) -> None:
    """The power goes at every step of the disk, with every way in which the drive may have kept what was not flushed."""
    first = Disk(blocks=2048)
    Arena(image, first, size=48 * MB).ask(call("kv_put", key="a", value="old", commit=True))
    first.power()
    ask = call("kv_put", key="a", value="new", commit=True)
    d = Disk(data=bytes(first.data))
    m = Arena(image, d, size=48 * MB)
    m.ask(call("status"))
    start = d.steps
    m.ask(ask)
    steps, tried, seen = d.steps - start, 0, {"old": 0, "new": 0}
    for k in range(1, steps + 1):
        for how in ("cut", "fail"):
            for keep in ("none", "all", "even", "odd"):
                d = Disk(data=bytes(first.data))
                m = Arena(image, d, size=48 * MB)
                m.ask(call("status"))
                d.plan[d.steps + k] = how
                said = ""
                try:
                    said = m.ask(ask).decode()
                except Cut:
                    pass
                m.cpu.close()
                d.power({b for b in d.cache if keep == "all" or keep == "even" and b % 2 == 0 or keep == "odd" and b % 2})
                m = Arena(image, d, size=48 * MB)
                a = data(m.ask(call("kv_get", key="a")))
                assert a.get("value") in seen, (k, how, keep, a)
                assert a["value"] == "new" or '\\"durable\\":true' not in said, (k, how, keep, said)
                assert data(m.ask(call("kv_put", key="b", value="1", commit=True)))["durable"], (k, how, keep)
                m.cpu.close()
                seen[a["value"]] += 1
                tried += 1
    print(f"{steps} disk steps in one commit, {tried} power cuts and errors: {seen['old']} times the old value, {seen['new']} times the new one, never anything else")


def speed(image: bytes) -> None:
    """Milliseconds for one call, median and 95th percentile. The harness's own share is that of `ping`, which needs three calls of the supervisor."""
    m = Arena(image, Disk(), size=64 * MB)
    m.ask(call("put_file", path="/p", content="page", commit=True))
    kinds = {"ping": lambda i: b'{"jsonrpc":"2.0","id":1,"method":"ping"}', "status": lambda i: call("status"), "kv_get": lambda i: call("kv_get", key="k1"),
             "kv_put": lambda i: call("kv_put", key="k1", value=str(i)), "commit": lambda i: call("kv_put", key="k1", value=str(i), commit=True)}
    for name, f in kinds.items():
        t = []
        for i in range(300):
            q = f(i)
            s = time.perf_counter()
            assert m.ask(q)
            t.append((time.perf_counter() - s) * 1000)
        t = sorted(t[50:])
        print(f"{name:7} {t[len(t) // 2]:.3f} {t[len(t) * 95 // 100]:.3f}")


if __name__ == "__main__":
    image = Path(sys.argv[1]).read_bytes()
    {"sizes": sizes, "exhaust": exhaust, "calls": calls, "late": late, "halves": halves, "cuts": cuts, "speed": speed}[sys.argv[2]](image)
