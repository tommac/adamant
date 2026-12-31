#!/usr/bin/env python3
"""How long calls take (section 17 of the engineering plan): N clients at once, each with OpenSSL's TLS 1.3, each asking again as soon as it has its answer.

    ADAMANT_BUILD=DIR python tests/measure/speed.py [--tree ROOT] [--clients 1,4,8,16,24] [--calls 400] [--runs 3] [--stay | --close] [--call status|kv_get|commit]
                                                    [--full] [--rest] [--out FILE]

--tree     the repository that the image was built from, with the harness that knows it (another release has its own)
--stay     the clients ask for connections that stay open; without it every call has its own connection
--full     50 files of 110 kB and eight snapshots on the machine first
--rest     instead of calls: how much of its processor the machine uses when nobody asks it anything, how long it takes to start and to restart until its first
           answer, and how long the first call after a second of silence takes

The machine is a virtual one on the processor of this Mac (Hypervisor.framework); its disk and network card are models in this process, and the clients live here too. So `ms` is
the time from the first byte of a call to the last of its answer without any network, `machine` the part of it in which the machine computed, and the numbers compare builds on one
Mac. They say nothing about a server on a network. Run one build after the other in processes of their own, in turns: macOS keeps a process on one kind of core.
"""
from __future__ import annotations

import argparse
import ctypes
import json
import os
from pathlib import Path
import ssl
import statistics
import struct
import sys
import time

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("--tree", type=Path, default=Path(__file__).resolve().parents[2])
ap.add_argument("--clients", default="1,4,8,16,24")
ap.add_argument("--calls", type=int, default=400)
ap.add_argument("--runs", type=int, default=3)
ap.add_argument("--stay", action="store_true")
ap.add_argument("--call", default="status", choices=("status", "kv_get", "commit"))
ap.add_argument("--full", action="store_true")
ap.add_argument("--rest", action="store_true")
ap.add_argument("--sources", type=int, default=0, help="how many addresses the clients come from; 0 = each from its own")
ap.add_argument("--out", type=Path)
A = ap.parse_args()
ROOT = A.tree.resolve()
sys.dont_write_bytecode = True
sys.path[:0] = [str(ROOT / p) for p in ("tests/security", "tests/bare", "tests", "tools")]
from harness import Machine, Seg  # noqa: E402

TOKEN = "owner-token-for-the-suites-0001"
M32 = 0xFFFFFFFF
CONTEXT = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
CONTEXT.check_hostname, CONTEXT.verify_mode = False, ssl.CERT_NONE
CONTEXT.minimum_version = ssl.TLSVersion.TLSv1_3


def request(i: int) -> bytes:
    name, args = {"status": ("adamant_status", {}), "kv_get": ("adamant_kv_get", {"key": "n"}), "commit": ("adamant_kv_put", {"key": "n", "value": str(i), "commit": True})}[A.call]
    body = json.dumps({"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": name, "arguments": args}}).encode()
    stay = "keep-alive" if A.stay else "close"
    return (f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {TOKEN}\r\nContent-Type: application/json\r\nConnection: {stay}\r\n"
            f"Content-Length: {len(body)}\r\n\r\n").encode() + body


class Client:
    """One client: a connection when it needs one, then a call after the other"""

    def __init__(self, m: Machine, n: int, src: int):
        self.m, self.n, self.src, self.tcp = m, n, src, None
        self.handshakes = self.failed = self.resent = 0
        self.ms: list[float] = []
        self.wire: list[bytes] = []
        self.ending: dict = {}
        self.calls = 0

    def begin(self) -> list[bytes]:
        """The next call"""
        self.at, self.calls, self.got = time.perf_counter(), self.calls + 1, b""
        self.ask = request(self.calls)
        if self.tcp is None:
            return self.dial()
        self.tls.write(self.ask)
        return self.data()

    def dial(self) -> list[bytes]:
        self.tcp = self.m.tcp(443, src_ip=self.src)
        self.into, self.outof = ssl.MemoryBIO(), ssl.MemoryBIO()
        self.tls = CONTEXT.wrap_bio(self.into, self.outof, server_hostname="adamant.local")
        self.stage = "syn"
        return self.keep([self.tcp.frame(2, ack=0)])

    def keep(self, frames: list[bytes]) -> list[bytes]:
        self.wire, self.sent_at = frames, time.perf_counter()
        return frames

    def data(self) -> list[bytes]:
        """What TLS wants to send, as segments"""
        out, frames = self.outof.read(), []
        for i in range(0, len(out), 1200):
            frames.append(self.tcp.frame(0x18, out[i : i + 1200]))
            self.tcp.seq = (self.tcp.seq + len(out[i : i + 1200])) & M32
        return self.keep(frames) if frames else []

    def hear(self, segs: list[Seg]) -> list[bytes]:
        """What the machine sent to this client -> what the client sends now"""
        fresh = fin = False
        for s in segs:
            if s.flags & 4:
                self.failed += 1
                self.tcp = None
                return self.begin()
            if self.stage == "syn":
                if s.flags & 0x12 != 0x12:
                    continue
                self.tcp.seq, self.tcp.ack = (self.tcp.seq + 1) & M32, (s.seq + 1) & M32
                self.stage = "tls"
                try:
                    self.tls.do_handshake()
                except ssl.SSLWantReadError:
                    pass
                return self.data()
            if s.seq == self.tcp.ack and (s.data or s.flags & 1):
                self.into.write(s.data)
                self.tcp.ack = (self.tcp.ack + len(s.data) + (s.flags & 1)) & M32
                fresh, fin = True, fin or bool(s.flags & 1)
        if not fresh:
            return []
        self.wire = []
        if self.stage == "tls":
            try:
                self.tls.do_handshake()
            except ssl.SSLWantReadError:
                return [self.tcp.frame(0x10)]
            self.stage, self.handshakes = "open", self.handshakes + 1
            self.tls.write(self.ask)
            return self.data()
        try:
            while part := self.tls.read(65536):
                self.got += part
        except (ssl.SSLWantReadError, ssl.SSLZeroReturnError):
            pass
        head, _, body = self.got.partition(b"\r\n\r\n")
        size = next((int(x.split(b":")[1]) for x in head.split(b"\r\n") if x.lower().startswith(b"content-length:")), None)
        if size is None or len(body) < size:
            return [self.tcp.frame(0x10)]
        self.ms.append((time.perf_counter() - self.at) * 1e3)
        if b" 200 " not in head[:16] or b'"isError":true' in body:
            self.failed += 1
        last = [self.tcp.frame(0x11 if fin else 0x10)]
        if fin or not A.stay or b"connection: close" in head.lower():
            if not fin:
                self.ending[self.tcp.sport] = self.tcp
            self.tcp = None
        return last

    def end(self, sport: int, segs: list[Seg]) -> list[bytes]:
        """The machine says goodbye on a connection whose answer is complete"""
        tcp = self.ending.get(sport)
        for s in segs if tcp else ():
            if s.seq == tcp.ack:
                tcp.ack = (tcp.ack + len(s.data) + (s.flags & 1)) & M32
                if s.flags & 1:
                    del self.ending[sport]
                    return [tcp.frame(0x11)]
        return []

    def late(self, now: float) -> list[bytes]:
        """Nothing came for a second: send it again, as TCP does"""
        if self.wire and now - self.sent_at > 1:
            self.resent += 1
            return self.keep(self.wire)
        return []


def step(m: Machine, frames: list[bytes]) -> tuple[dict[tuple[int, int], list[Seg]], float]:
    """Give the machine these frames and let it work until it has nothing left to do"""
    m.sim.client_rx_frames.clear()
    for f in frames:
        m.sim.inject_rx_frame(f)
    a = time.perf_counter()
    m.sim.step_os(150_000_000)
    spent = time.perf_counter() - a
    out: dict[tuple[int, int], list[Seg]] = {}
    for f in list(m.sim.client_rx_frames):
        if len(f) >= 54 and f[12:14] == b"\x08\x00" and f[23] == 6:
            s = Seg(f)
            out.setdefault((s.dst, s.dport), []).append(s)
    m.sim.client_rx_frames.clear()
    return out, spent


def run(m: Machine, clients: int, calls: int) -> dict:
    """`calls` calls in all, by so many clients at once"""
    m.poke_state("ST_FW_SYN_TOKENS", struct.pack("<I", 256))
    cs = [Client(m, n, 0x0A000100 + (n % A.sources if A.sources else n)) for n in range(clients)]
    out = [f for c in cs for f in c.begin()]
    left, spent, begun = calls - clients, 0.0, time.perf_counter()
    while sum(len(c.ms) for c in cs) < calls:
        heard, s = step(m, out[:24])
        spent, out = spent + s, out[24:]
        now = time.perf_counter()
        for c in cs:
            for (dst, port), segs in heard.items():
                if dst == c.src and port in c.ending:
                    out += c.end(port, segs)
            if c.tcp is not None and (segs := heard.get((c.src, c.tcp.sport))):
                had = len(c.ms)
                out += c.hear(segs)
                if len(c.ms) > had and left > 0:
                    left -= 1
                    out += c.begin()
            elif c.tcp is not None:
                out += c.late(now)
        if time.perf_counter() - begun > 300:
            break
    took = time.perf_counter() - begun
    for _ in range(50):             # those who were still asking get their answers, so that nothing of this round is left for the next one
        if not any(c.tcp is not None for c in cs) and not out:
            break
        for c in cs:
            if c.tcp is not None and not out and not c.wire:
                out.append(c.tcp.frame(0x14))
                c.tcp = None
        heard, _ = step(m, out[:24])
        out = out[24:]
        for c in cs:
            if c.tcp is not None:
                had = len(c.ms)
                out += c.hear(heard.get((c.src, c.tcp.sport), []))
                if len(c.ms) > had:
                    del c.ms[had:]
                    if c.tcp is not None:
                        out.append(c.tcp.frame(0x14))
                        c.tcp = None
    ms = sorted(x for c in cs for x in c.ms)
    q = lambda p: round(ms[min(len(ms) - 1, int(p * len(ms)))], 3) if ms else None  # noqa: E731
    return {"clients": clients, "calls": len(ms), "median": q(0.5), "p95": q(0.95), "p99": q(0.99) if len(ms) >= 300 else None, "max": round(ms[-1], 3), "calls_per_s": round(len(ms) / took, 1),
            "machine_ms_per_call": round(spent * 1e3 / len(ms), 3), "handshakes": sum(c.handshakes for c in cs), "sent_again": sum(c.resent for c in cs), "failed": sum(c.failed for c in cs)}


def processor(pid: int) -> float:
    """Seconds of processor time of a process: that of the virtual processor and of the hypervisor's work for it."""
    lib, info = ctypes.CDLL("/usr/lib/libproc.dylib"), (ctypes.c_uint64 * 64)()
    assert lib.proc_pid_rusage(pid, 0, ctypes.byref(info)) == 0
    base = (ctypes.c_uint32 * 2)()
    ctypes.CDLL(None).mach_timebase_info(ctypes.byref(base))
    return (info[2] + info[3]) * base[0] / base[1] / 1e9


def alone(m: Machine, seconds: float) -> float:
    """The part of one processor that the machine uses in `seconds` without a packet. This program sees nothing of it meanwhile: its two hooks in the idle loop are out."""
    cpu = m.sim.cpu
    hooks = {a: bytes(cpu.mem_read(a, 4)) for a in cpu.patched}
    for a, insn in cpu.patched.items():
        cpu.mem_write(a, struct.pack("<I", insn))
    a, b = processor(cpu.proc.pid), time.perf_counter()
    cpu.emu_start(cpu.regs[33], 0, timeout=int(seconds * 1e6))
    used, took = processor(cpu.proc.pid) - a, time.perf_counter() - b
    for a, insn in hooks.items():
        cpu.mem_write(a, insn)
    assert took > 0.9 * seconds, cpu.last_exit
    return used / took


def rest(m: Machine, start: float) -> dict:
    q = lambda v: round(statistics.median(v), 4)  # noqa: E731
    said = {"start_s": round(start, 3), "idle_share": [round(alone(m, 4), 4) for _ in range(A.runs)]}
    first = []
    for _ in range(4 * A.runs):
        m.sim.run_for(1.1)
        first.append(run(m, 1, 1)["median"])
    again = []
    for _ in range(A.runs):
        a = time.perf_counter()
        m.reboot()
        assert not m.mcp("status", {}, TOKEN).error
        again.append(time.perf_counter() - a)
    return {**said, "first_call_ms": q(first), "restart_s": q(again)}


def main() -> None:
    a = time.perf_counter()
    m = Machine()
    start = time.perf_counter() - a
    m.claim(TOKEN) if m.claim.__defaults__ else m.claim()
    assert not m.mcp("kv_put", {"key": "n", "value": "1", "commit": True}, TOKEN).error
    if A.full:
        for i in range(50):
            m.mcp("put_file", {"path": f"/f{i}", "content": chr(97 + i % 26) * 110000}, TOKEN)
        m.mcp("commit", {}, TOKEN)
        for _ in range(8):
            assert not m.mcp("snapshot_create", {}, TOKEN).error
    said = {"build": os.environ.get("ADAMANT_BUILD", str(ROOT / "target/adamant")), "call": A.call, "stay": A.stay, "full": A.full, "sources": A.sources, "load": os.getloadavg(), "start_s": round(start, 3), "runs": []}
    run(m, 1, 30)
    if A.rest:
        said["rest"] = rest(m, start)
        print(json.dumps(said["rest"]), flush=True)
    for _ in range(0 if A.rest else A.runs):
        for n in map(int, A.clients.split(",")):
            said["runs"].append(run(m, n, max(A.calls, 10 * n)))
            print(json.dumps(said["runs"][-1]), flush=True)
    if A.out:
        A.out.write_text(json.dumps(said, indent=1) + "\n")


if __name__ == "__main__":
    main()
