#!/usr/bin/env python3
"""The image's program and its disk: what lasts, what a power cut leaves, and which disks are refused.

  restarts.py IMAGE [NAME...]    IMAGE = the image's program as it is (target/bare/adamant.img)
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import struct
import sys

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "tools"), str(Path(__file__).resolve().parent)]
os.environ.setdefault("BARE_CPU", "hvf")
from machine import ARENA, BLOCK, Cut, Disk  # noqa: E402
from native import Kernel, boot_message  # noqa: E402

ROOT = bytes(range(32))
OWNER = "owner-token-for-the-disk-tests"
HEADS, RING, SNAPS = (20480, 28672), (16384, 24576), 32768
NEW = 1 << 62
WALL = 1_800_000_000_000
IMAGE = b""


class Broken(Exception):
    pass


class Box:
    """One machine: a disk, a floor kept apart from it, and the program. `start` is what the supervisor does when the processor starts."""

    ip = 0x0A000001             # who asks
    kind = 1                    # what the supervisor says about the disk
    root = ROOT

    def __init__(self, blocks: int = 50176, data: bytes = b"", floor: bytes = bytes(40), wall: int = WALL):
        self.disk, self.floor, self.wall, self.up, self.k = Disk(blocks, data), floor, wall, 0, None
        self.start()

    def start(self, off_ms: int = 0) -> str:
        """The power was off for so long"""
        if self.k:
            self.floor = self.k.floor
            self.k.cpu.close()
        self.disk.power()
        self.wall += self.up // 1000 + off_ms
        self.up = 1000
        self.k = Tripping(IMAGE, self.disk, self.floor)
        return self.boot()

    def boot(self) -> str:
        self.uart = self.k.ask(boot_message(self.up, self.wall, bytes(32), self.root, self.k.floor, b"i-disk", self.kind)).decode()
        if self.k.traps:
            raise Broken(f"trap {self.k.traps} {self.k.where}")
        return self.uart

    def http(self, method: str, path: str, body: bytes = b"", token: str = "") -> tuple[int, bytes]:
        self.up += 1000
        head = f"{method} {path} HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\nAccept: application/json, text/event-stream\r\nContent-Length: {len(body)}\r\n"
        head += f"Authorization: Bearer {token}\r\n" if token else ""
        out = self.k.ask(b"H\1" + struct.pack("<qI", self.up, self.ip) + (head + "\r\n").encode() + body)
        if not out:
            raise Broken("no answer")
        self.power, out = struct.unpack_from("<Q", out, 8)[0], out[64:]         # 2 = off, 3 = start again
        top, _, rest = out.partition(b"\r\n\r\n")
        return int(top.split()[1]), rest

    def __call__(self, tool: str, token: str = OWNER, **args) -> dict:
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_" + tool, "arguments": args}}).encode()
        status, out = self.http("POST", "/mcp", body, token)
        if status != 200:
            return {"status": status, **(json.loads(out) if out[:1] == b"{" else {})}
        text = json.loads(out)["result"]["content"][0]["text"]
        return json.loads(text) if text[:1] == "{" else {"text": text}

    def claim(self) -> "Box":
        boot = self.uart.split("token=")[1].split()[0]
        r = self("configure", token=boot, rotate_token=OWNER, rotate_token_confirm=OWNER, commit=True)
        assert r.get("durable"), r
        return self

    def copy(self) -> tuple[bytes, bytes, int]:
        return bytes(self.disk.data), self.k.floor, self.wall + self.up // 1000

    def close(self) -> None:
        self.k.cpu.close()


class Tripping(Kernel):
    """The disk's plan can also say "trap": the program runs out of memory right after that step."""

    def call(self, op, a):
        r = super().call(op, a)
        if op in (8, 9) and self.disk.plan.get(self.disk.steps) == "trap":
            self.cpu.write(ARENA + 208, struct.pack("<Q", self.cpu.heap()))
            self.traps.append((11, 0))
            self.enter(11)
            self.again = True
        return r



def again(saved: tuple[bytes, bytes, int]) -> Box:
    return Box(data=saved[0], floor=saved[1], wall=saved[2])


def storage(b: Box) -> tuple[str, int]:
    s = b("status", full=True)
    return s["storage"], s["storage_reason"]


def heads(b: Box) -> list[int]:
    """Numbers of the two heads on the disk"""
    return [struct.unpack_from("<Q", b.disk.data, h * BLOCK + 8)[0] if b.disk.data[h * BLOCK:h * BLOCK + 8] == b"ADMNTHD1" else 0 for h in HEADS]


def work(b: Box) -> dict[str, str]:
    """A bit of everything that lasts: a file, a record, a snapshot, a task with a branch, a child, an order"""
    b("kv_put", key="a", value="old")
    b("kv_put", key="to/shop", value="shop")
    b("put_file", path="/p.txt", content="page", commit=True)
    b("snapshot_create")
    one = b("factotum", op="mint_cap", rights=259, ns_mask=11, ttl_s=7200, branch=True, write="/kv/stock/", order={"to": "/kv/to/", "max": 5, "unit": "USD"},
            goal={"text": "Take 3"}, budget={"writes": 20, "bytes": 5000, "seals": 2, "orders": 2, "amount": 9})
    assert one.get("token"), one
    seals = {"one": one["token"]}
    r = b("kv_put", token=seals["one"], key="stock/a", value="7")
    assert r.get("ok") is not False, r
    return seals


def everything(b: Box, seals: dict[str, str]) -> tuple:
    log = b("audit_logs")
    return (b("kv_get", key="a").get("value"), b("get_file", path="/p.txt").get("content"), b("factotum", op="list_caps")["caps"], b("task", token=seals["one"], op="resume").get("goal", {}).get("is"),
            b("kv_get", token=seals["one"], key="stock/a").get("value"), b("status", full=True)["snapshot_mask"], log["chain_head"] != "")


def lasts() -> str:
    b = Box().claim()
    seals = work(b)
    before = everything(b, seals)
    assert before[0] == "old" and before[4] == "7" and before[3], before
    b.start()
    after = everything(b, seals)
    cut = lambda t: json.loads(json.dumps(t).replace('"expires_in_s"', '"x"'))  # noqa: E731
    drop = lambda caps: [{k: v for k, v in c.items() if "expire" not in k and "ttl" not in k and k != "x"} for c in caps]  # noqa: E731
    b1, a1 = cut(before), cut(after)
    b1[2], a1[2] = drop(b1[2]), drop(a1[2])
    assert b1 == a1, (b1, a1)
    # the time that the power was off counts where there is a clock
    b.start(off_ms=3 * 3600 * 1000)
    assert b("kv_get", token=seals["one"], key="a").get("status") == 401, "a seal of two hours works after three"
    assert b("kv_get", key="a")["value"] == "old"
    b.close()
    return "file, record, snapshot, task, branch, journal and expiry are there after a restart"


CUT_CALLS = {
    "a commit": lambda b, s: b("kv_put", key="a", value="new", commit=True),
    "a snapshot": lambda b, s: b("snapshot_create"),
    "a new task": lambda b, s: b("factotum", op="mint_cap", rights=1, ns_mask=1),
    "a write in a branch": lambda b, s: b("kv_put", token=s["one"], key="stock/a", value="6"),
    "a restore": lambda b, s: b("snapshot_restore", slot=0),
}


def told(b: Box, s: dict[str, str]) -> str:
    """All that the calls above can change, but for the clock and the log of who asked"""
    caps = [{k: v for k, v in c.items() if k in ("id", "parent", "rights", "ns_mask", "left", "spent")} for c in b("factotum", op="list_caps")["caps"]]
    full = b("status", full=True)
    return json.dumps([b("kv_get", key="a").get("value"), caps, b("kv_get", token=s["one"], key="stock/a").get("value"), full["generation"], full["snapshot_mask"]], sort_keys=True)


def cuts() -> str:
    """The power goes, a step fails, or the program runs out of memory, at every step of the disk. What follows is the state before or the state after."""
    b = Box().claim()
    s = work(b)
    first, tried, out = b.copy(), 0, []
    before = told(b, s)
    b.close()
    for name, f in CUT_CALLS.items():
        b = again(first)
        start = b.disk.steps
        done = f(b, s)
        assert done.get("ok") is not False and "status" not in done, (name, done)
        steps, after = b.disk.steps - start, told(b, s)
        b.close()
        assert after != before, name
        seen = {before: 0, after: 0}
        for k in range(1, steps + 1):
            for how in ("cut", "fail", "trap"):
                for keep in ("none", "all", "even", "odd") if how == "cut" else ("none", "all"):
                    b = again(first)
                    b.disk.plan[b.disk.steps + k] = how
                    said, lost = {}, b.k.lost
                    try:
                        said = f(b, s)
                    except (Cut, Broken):
                        pass
                    if how == "trap":
                        assert b.k.lost == lost + 1, (name, k, "the state in memory was kept after a trap in the middle of storing")
                    b.disk.power({x for x in b.disk.cache if keep == "all" or keep == "even" and x % 2 == 0 or keep == "odd" and x % 2})
                    b.start()
                    state = storage(b)
                    assert state == ("disk", 0), (name, k, how, keep, state)
                    now = told(b, s)
                    assert now in seen, (name, k, how, keep, now, before, after)
                    promised = said.get("ok") is not False and "status" not in said and said != {}
                    assert now == after or not promised, (name, k, how, keep, said)
                    last = b("kv_put", key="z", value=str(k), commit=True)
                    assert last.get("durable"), (name, k, how, keep, last)
                    b.start()
                    assert storage(b) == ("disk", 0) and b("kv_get", key="z")["value"] == str(k), (name, k, how, keep)
                    b.close()
                    seen[now] += 1
                    tried += 1
        out.append(f"{name}: {steps} steps, {seen[before]} before, {seen[after]} after")
    return f"{tried} cuts, errors and traps; " + "; ".join(out)


def refused(b: Box, what: str, reason: int) -> None:
    before, floor = bytes(b.disk.data), b.k.floor
    got = storage(b)
    assert got == ("rejected", reason), (what, got)
    for token in (OWNER, "A" * 43, ""):
        r = b("kv_put", token=token, key="x", value="1", commit=True)
        assert r.get("status") in (401, 403, 429), (what, token, r)
    assert "[BOOTSTRAP] token" not in b.uart, what
    b.disk.power(set(b.disk.cache))
    assert bytes(b.disk.data) == before and b.k.floor == floor, f"{what}: the refused disk was changed"
    b.close()


def damage() -> str:
    b = Box().claim()
    work(b)
    old = b.copy()
    b("kv_put", key="a", value="new", commit=True)
    good, now = b.copy(), max(range(2), key=lambda i: heads(b)[i])
    named = struct.unpack_from("<32s", good[0], HEADS[now] * BLOCK + 144)[0]
    ring = next(i for i in range(2) if good[0][RING[i] * BLOCK + 224:RING[i] * BLOCK + 256] == named)
    b.close()
    refused(again((old[0], good[1], good[2])), "an older disk", 2)
    refused(again((good[0], struct.pack("<Q", NEW | 1 << 40) + good[1][8:], good[2])), "a floor above the disk", 2)
    refused(again((good[0], good[1][:8] + bytes(32), good[2])), "another head with the number of the floor", 2)
    refused(again((bytes(len(good[0])), good[1], good[2])), "an empty disk where there was one", 2)

    def with_byte(at: int, mask: int = 1) -> tuple[bytes, bytes, int]:
        d = bytearray(good[0])
        d[at] ^= mask
        return bytes(d), good[1], good[2]
    n = struct.unpack_from("<Q", good[0], HEADS[now] * BLOCK + 16)[0]
    places = {"magic": 0, "number": 8, "length": 16, "clock": 24, "birth": 32, "zeros": 40, "MAC": 96, "head of the record": 128 + 20, "rows": 128 + 400, "last byte": 128 + n - 1}
    for what, at in places.items():
        refused(again(with_byte(HEADS[now] * BLOCK + at)), f"the newest head, {what}", 1)
        b = again(with_byte(HEADS[1 - now] * BLOCK + min(at, 500)))
        assert storage(b) == ("disk", 0) and b("kv_get", key="a")["value"] == "new", f"the older head, {what}"
        assert b("kv_put", key="a", value="newer", commit=True)["durable"] and min(heads(b)) > 0
        b.close()
    seen = set()
    for what, at in {"magic": 0, "header": 24, "digest": 230, "payload": 61696 + 5}.items():
        b = again(with_byte(RING[ring] * BLOCK + at))
        got = storage(b)
        assert got[0] == "rejected" and got[1] > 0, (what, got)
        seen.add(got[1])
        refused(b, f"the volume of the head, {what}", got[1])
        b = again(with_byte(RING[1 - ring] * BLOCK + at))
        assert storage(b) == ("disk", 0) and b("kv_get", key="a")["value"] == "new", f"the other volume of the ring, {what}"
        b.close()
    b = again(with_byte(SNAPS * BLOCK + 61696 + 5))
    assert storage(b) == ("disk", 0)
    r = b("snapshot_restore", slot=0)
    assert r.get("ok") is False or "status" in r, r
    assert b("kv_get", key="a")["value"] == "new"
    b.close()
    # without its key a disk opens nothing
    mine, Box.root = Box.root, bytes(range(32, 64))
    refused(again(good), "another machine's disk", 1)
    # with a floor of 0 this machine never had a commit: nothing on the disk is its own, so it starts as a new one and opens nothing of it
    b = again((good[0], bytes(40), good[2]))
    assert storage(b) == ("disk", 0) and "[BOOTSTRAP] token" in b.uart, (storage(b), b.uart)
    assert b("kv_get", token=OWNER, key="a").get("status") == 401
    b.claim()
    assert b("kv_get", key="a").get("value") is None
    b.close()
    Box.root = mine
    return f"4 rollbacks, {len(places)} places of each head, 4 of each volume and a snapshot; reasons for volumes {sorted(seen)}"


def upgrade() -> str:
    """A disk of version 1.2.1: volumes without heads, and a floor that names a volume. It is taken over, and from the first change on only with its head."""
    b = Box().claim()
    for i in range(3):
        b("kv_put", key="a", value=str(i), commit=True)
    b("snapshot_create")
    d, g = bytearray(b.disk.data), b("status", full=True)["generation"]
    b.close()
    # version 1.2.1 put volume n of the ring at place n
    number = struct.unpack_from("<Q", d, HEADS[max(range(2), key=lambda i: struct.unpack_from("<Q", d, HEADS[i] * BLOCK + 8)[0])] * BLOCK + 40)[0]
    whole = next(bytes(d[r * BLOCK:(r + 2048) * BLOCK]) for r in RING if struct.unpack_from("<Q", d, r * BLOCK + 24)[0] == g)
    vol = whole[:256]
    for h in (*HEADS, *RING):
        d[h * BLOCK:(h + 2048) * BLOCK] = bytes(2048 * BLOCK)
    d[RING[number] * BLOCK:(RING[number] + 2048) * BLOCK] = whole
    floor = struct.pack("<Q", g) + vol[-32:]
    for f, ok in ((floor, True), (struct.pack("<Q", g + 1) + vol[-32:], False)):
        b = again((bytes(d), f, WALL))
        if not ok:
            assert storage(b)[0] == "rejected"
            b.close()
            continue
        got = storage(b)
        assert got == ("disk", 0), got
        assert b("kv_get", key="a")["value"] == "2"
        assert b.k.floor[:8] == floor[:8] or struct.unpack("<Q", b.k.floor[:8])[0] & NEW
        assert b("kv_put", key="a", value="3", commit=True)["durable"]
        assert struct.unpack("<Q", b.k.floor[:8])[0] & NEW and max(heads(b)) == 1, heads(b)
        saved = b.copy()
        b.start()
        assert b("kv_get", key="a")["value"] == "3"
        b.close()
        refused(again((bytes(d), saved[1], WALL)), "the disk from before the change", 2)
    return "taken over with its contents; the disk from before the first change is refused afterwards"


def empty() -> str:
    """The first start, with the power going at every step until the owner's token lasts"""
    n = Box()
    boot = n.disk.steps
    n.claim()
    steps = n.disk.steps
    n.close()
    tried = 0
    for k in range(1, steps + 1):
        for keep in ("none", "all", "even", "odd"):
            b = Box.__new__(Box)
            b.disk, b.floor, b.wall, b.up, b.k = Disk(50176), bytes(40), WALL, 0, None
            b.disk.plan[k] = "cut"
            try:
                b.start()
                b.claim()
            except Cut:
                pass
            b.disk.power({x for x in b.disk.cache if keep == "all" or keep == "even" and x % 2 == 0 or keep == "odd" and x % 2})
            b.start()
            assert storage(b)[0] == "disk", (k, keep, storage(b))
            if "[BOOTSTRAP] token" in b.uart:
                b.claim()
            assert b("kv_put", key="a", value="1", commit=True)["durable"], (k, keep)
            b.start()
            assert b("kv_get", key="a")["value"] == "1", (k, keep)
            b.close()
            tried += 1
    return f"{boot} steps for the first start, {steps} until the owner has the machine, {tried} cuts"


def full() -> str:
    """A disk that stops taking anything: nothing is promised, and what was there stays readable"""
    b = Box().claim()
    b("kv_put", key="a", value="old", commit=True)
    b.k.broken = True
    r = b("kv_put", key="a", value="new", commit=True)
    assert not r.get("durable"), r
    b.k.broken = False
    b.start()
    assert b("kv_get", key="a")["value"] == "old"
    b.close()
    return f"answered {r.get('error', r.get('status'))}"


def facts(*seen: int) -> bytes:
    return struct.pack("<8Q", *seen)


def messages() -> str:
    """What the supervisor asks and tells: a request in pieces, facts for the status, the TLS identity, an instance id that comes later"""
    b = Box().claim()
    ask = lambda rq, flags=7, told=facts(*range(11, 19)): b.k.ask(b"H" + bytes([flags]) + struct.pack("<qI", b.up, b.ip) + told + rq)  # noqa: E731
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_kv_put", "arguments": {"key": "p", "value": "1"}}}).encode()
    head = f"POST /mcp HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\nAccept: application/json, text/event-stream\r\nContent-Length: {len(body)}\r\nAuthorization: Bearer {OWNER}\r\n\r\n".encode()
    whole, pieces, at = head + body, 0, 1
    while True:
        out = ask(whole[:at])
        need = struct.unpack_from("<Q", out, 48)[0]
        if len(out) > 64:
            break
        assert need == (at + 1 if at < len(head) else len(whole)), (at, need)
        at, pieces = need, pieces + 1
        assert b("kv_get", key="p").get("value") is None, "a part of a request was carried out"
    assert at == len(whole) and need == 0 and b" 200 " in out[64:90] and b("kv_get", key="p")["value"] == "1", (at, need, out[64:200])
    for wrong, status in ((b"GET / HTTP/1.1\n", b" 400 "), (b"GET / HTTP/1.1\r\nX: " + b"a" * 17000, b" 431 ")):
        assert status in ask(wrong)[64:90], (wrong[:30], ask(wrong)[:200])
    assert b" 403 " in ask(head, 6)[64:90], "a credential in clear text has to be refused before the rest of it comes"
    s = json.loads(ask(f"GET /_adamant/status HTTP/1.1\r\nHost: a\r\nAuthorization: Bearer {OWNER}\r\n\r\n".encode(), 15)[64:].partition(b"\r\n\r\n")[2])
    seen = [s[k] for k in ("mmu_wx", "wx_ptes", "smp_cores", "tls_handshakes", "fw_drops", "fault_isolations", "floor_pending") if k in s]
    old, tls = b.k.ask(b"T"), lambda t: (t[64:96], *struct.unpack_from("<IIQ", t, 96), t[112:])  # noqa: E731
    key, n, own, size, chain = tls(old)
    assert any(key) and (n, own, size, chain) == (0, 0, 0, b""), (n, own, size)
    assert struct.unpack_from("<Q", ask(whole), 40)[0] == 0
    b.k.ask(b"Ii-0123456789")
    assert b("status", full=True)["instance_id"] == "i-0123456789", b("status", full=True)
    b.start()
    assert tls(b.k.ask(b"T"))[0] == key, "the TLS key has to last"
    b.close()
    return f"{pieces} pieces, status {seen}"


def fresh() -> str:
    """A new machine on the disk of another one, with a power cut at every step until it has a commit; and disks that the supervisor refuses"""
    old = Box().claim()
    seals = work(old)
    assert seals
    saved = old.copy()[0]
    old.close()
    tried, k = 0, 0
    while True:
        k += 1
        b = Box.__new__(Box)
        b.disk, b.floor, b.wall, b.up, b.k, b.kind = Disk(data=saved), bytes(40), WALL, 0, None, 2
        b.root = bytes(range(32, 64))
        b.disk.plan[k] = "cut"
        done = False
        try:
            b.start()
            done = True
            b.claim()
        except Cut:
            b.disk.power()
        else:
            b.close()
            break
        b.kind = 1          # the firmware had stored the key before the first start touched the disk
        b.start()
        assert storage(b)[0] == "disk", (k, storage(b))
        if "[BOOTSTRAP] token" in b.uart:
            b.claim()
        assert b("kv_get", key="a").get("value") is None, "a record of the other machine"
        assert b("kv_put", key="a", value="1", commit=True)["durable"], k
        b.kind = 1
        b.start()
        assert b("kv_get", key="a")["value"] == "1", k
        b.close()
        tried += 1
    for why in (5, 6):
        b = Box.__new__(Box)
        b.disk, b.floor, b.wall, b.up, b.k, b.kind = Disk(data=saved), bytes(40), WALL, 0, None, 16 + why
        b.start()
        assert storage(b) == ("rejected", why) and "token=" not in b.uart, (storage(b), b.uart)
        assert bytes(b.disk.data) == saved, "a refused disk was written"
        b.close()
    return f"{tried} cuts"


TESTS = {f.__name__: f for f in (lasts, empty, damage, upgrade, full, cuts, messages, fresh)}

if __name__ == "__main__":
    IMAGE = Path(sys.argv[1]).read_bytes()
    bad = 0
    for name in sys.argv[2:] or TESTS:
        try:
            print("ok  ", name + ":", TESTS[name]())
        except (AssertionError, Broken, KeyError) as e:
            import traceback
            bad += 1
            print("FAIL", name + ":", type(e).__name__, str(e)[:1500], "at", traceback.extract_tb(e.__traceback__)[-1].lineno, [f.lineno for f in traceback.extract_tb(e.__traceback__)])
    sys.exit(bad > 0)
