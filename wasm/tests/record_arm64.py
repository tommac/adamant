"""Run one scenario on the emulated ARM64 build and record every raw exchange as JSON.

usage: record_arm64.py ARM64_TREE SCENARIO[:PART] OUT.json SECONDS
"""
import base64
import json
import os
from pathlib import Path
import struct
import sys
import time

TREE = Path(sys.argv[1])
sys.dont_write_bytecode = True
sys.path[:0] = [str(TREE / "tools"), str(Path(__file__).parent)]
import check_emulation as E  # noqa: E402
import scenarios  # noqa: E402
from unicorn.arm64_const import UC_ARM64_REG_X21  # noqa: E402

STATE, LIVE, STAGED = (E.WS_ALLOC_BASE + o for o in (0xC0000, 0x1200000, 0x1800000))


class Sim(E.AdamantGravitonSimulator):
    def raw(self, req: bytes, sport: int, seg: int = 1200) -> bytes:
        """http_exchange() of the emulator, returning unparsed bytes."""
        self.client_rx_frames.clear()
        seq = 0x100000 + sport * 19

        def tcp(ack, flags, data=b""):
            self.inject_rx_frame(E.build_tcp_pkt(E.GW_MAC, E.OUR_MAC, E.CLIENT_IP, E.OUR_IP, sport, 80, seq, ack, flags, data))

        tcp(0, 0x02)
        self.step_os(400_000)
        syn = self.client_rx_frames.pop(0)
        nxt = (struct.unpack_from(">I", syn, 14 + (syn[14] & 15) * 4 + 4)[0] + 1) & 0xFFFFFFFF
        seq += 1
        for off in range(0, len(req), seg):
            tcp(nxt, 0x18, req[off:off + seg])
            seq += len(req[off:off + seg])
            self.step_os(300_000_000)
        buf, fin = bytearray(), False
        while True:
            got = False
            while self.client_rx_frames:
                pkt = self.client_rx_frames.pop(0)
                t = pkt[14 + (pkt[14] & 15) * 4:14 + struct.unpack_from(">H", pkt, 16)[0]]
                data = t[(t[12] >> 4) * 4:]
                buf += data
                got |= bool(data)
                fin |= bool(t[13] & 1)
                nxt = (nxt + len(data) + (t[13] & 1)) & 0xFFFFFFFF
            if fin or not got:
                break
            tcp(nxt, 0x10)
            self.step_os(30_000_000)
        if fin and buf:
            tcp(nxt, 0x10)
            self.step_os(400_000)
        return bytes(buf)

    def mem(self, base: int, n: int) -> bytes:
        return bytes(self.cpu.mem_read(base, n))

    def last_tick(self) -> int:
        n = struct.unpack("<I", self.mem(STATE + 0x344, 4))[0]
        return struct.unpack("<Q", self.mem(LIVE + 45312 + ((n - 1) & 63) * 128 + 8, 8))[0]


def extents(v: bytes) -> list:
    out = []
    for base, stride, slots, name_len in ((256, 192, 128, 24), (24832, 256, 64, 16)):
        for p in range(base, base + stride * slots, stride):
            if struct.unpack_from("<I", v, p)[0]:
                n = struct.unpack_from("<I", v, p + name_len)[0]
                out.append([v[p + 32:p + 32 + n].decode("latin1"), *struct.unpack_from("<II", v, p + 8)])
    return out


def main() -> None:
    name, out, budget = sys.argv[2], sys.argv[3], float(sys.argv[4])
    os.nice(5)
    t0, b64 = time.time(), lambda b: base64.b64encode(b).decode()
    art = TREE / "target/adamant"
    sim = Sim((art / "BOOTAA64.EFI").read_bytes(), E.parse_elf_symbols((art / "adamant.elf").read_bytes()),
              bytearray((TREE / "target/adamant-os-arm64.raw").read_bytes()))
    sim.boot()
    assert sim.ready_reached
    rec = {"iid": E.INSTANCE_ID, "x21": str(sim.cpu.reg_read(UC_ARM64_REG_X21)), "tick": str(sim.last_tick()),
           "state": b64(sim.mem(STATE, 0x2000)), "live": b64(sim.mem(LIVE, 0x12000)), "ex": []}
    kind, _, part = name.partition(":")
    gen, port, resp = scenarios.S[kind](int(part or 0)), 41000, None
    done = False
    while time.time() - t0 < budget:
        try:
            req = gen.send(resp)
        except StopIteration:
            done = True
            break
        port += 1
        resp = sim.raw(req, port)
        rec["ex"].append({"req": b64(req), "resp": b64(resp), "tick": str(sim.last_tick()),
                          "ext": [extents(sim.mem(v, 0xF100)) for v in (LIVE, STAGED)]})
        if sim.psci_calls:
            done = True
            break
    rec |= {"done": done, "end": [b64(sim.mem(v, 0x40000)) for v in (LIVE, STAGED)]}
    Path(out).write_text(json.dumps(rec))


main()
