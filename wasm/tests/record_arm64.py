"""Run one scenario on the emulated ARM64 build and record every raw exchange as JSON.

usage: record_arm64.py ARM64_TREE SCENARIO[:PART] OUT.json SECONDS (of CPU time, so that a busy computer records as much as an idle one)

Requests go to the HTTP handler of the kernel as its TLS layer hands them over (or as port 80 does, for scenarios.Clear);
tests/security/harness.py does the same. The cycle counter stands still during a request and moves by a fixed step
between two, so both builds can be given the same time.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import time

TREE = Path(sys.argv[1])
sys.dont_write_bytecode = True
sys.path[:0] = [str(TREE / "tools"), str(TREE / "tests/security"), str(Path(__file__).parent)]
import cow_format as cf  # noqa: E402
import harness as H  # noqa: E402
import scenarios  # noqa: E402
from fields import FIELDS  # noqa: E402
from uc_cpu import UnicornCpu  # noqa: E402
from unicorn.arm64_const import UC_ARM64_REG_X19, UC_ARM64_REG_X21  # noqa: E402

Q, HZ = H.EQU, 1_000_000
b64 = lambda b: base64.b64encode(b).decode()
# Loaded into the port: secrets and counters of this boot, which it cannot know. Compared after every request: everything
# that the two builds have to agree on.
LOADED = """ST_CAP_EPOCH64 SVP_SERIAL ST_FW_DROPS ST_HTTP_REQS ST_ATT_PUB ST_ATT_EXP ST_TLS_P256_PRIV ST_TLS_P256_PUB ST_REQ_ID SVP_DENY_TOKENS SVP_DENY_SEC
ST_CAP_KEY ST_ROOT_VERIFIER ST_AB_SLOT_A_META ST_AB_SLOT_B_META ST_TLS_CERT_COUNT ST_FW_SYN_TOKENS""".split()
COMPARED = """ST_CAP_EPOCH64 SVP_SERIAL ST_AUTH_MODE ST_STORAGE_MODE ST_STORAGE_REASON ST_SNAP_MASK ST_KV_COUNT ST_SVC_COUNT ST_AUDIT_COUNT ST_AUDIT_CHAIN
ST_FW_DENY_IP ST_FW_DENY_MASK ST_FW_SYN_CAP ST_HTTP_REQS ST_AB_SLOT_A_META ST_AB_SLOT_B_META ST_TLS_CERT_CUSTOM ST_TLS_CERT_COUNT ST_PENDING_POWER_OP
ST_COW_GEN64 ST_SEAL_FLOOR ST_KV_ISSUED ST_KV_FLOOR ST_ACME_TOK_LEN ST_ACME_VAL_LEN ST_KV_RESERVED ST_REQ_ID SVP_DIRTY SVP_SUPPRESSED SVP_DENY_TOKENS
SVP_DENY_SEC ST_SEAL_KMAC ST_SEAL_KENC ST_SEAL_KAUD ST_ROOT_VERIFIER ST_AUDIT_HEAD ST_IMAGE_SHA256 ST_FAULT_ISOLATIONS ST_NVME_COMMITS
ST_KV_AUTHOR""".split()


class Recorder(H.Machine):
    clock, reads = None, 0      # None: the counter of the emulator

    def boot(self, **kw):
        Recorder.clock = None
        out = super().boot(**kw)
        n = self.state("ST_AUDIT_COUNT")
        self.boot_tick = struct.unpack("<Q", self.workspace(Q["WS_LIVE_COW_OFF"] + Q["COW_AUDIT_OFF"] + (n - 1) * 128 + 8, 8))[0]
        self.poke_state("ST_BOOT_TICKS", bytes(8))      # uptime counts from zero in the port
        self.poke_state("ST_TIMER_HZ", struct.pack("<Q", HZ))
        Recorder.clock = max(self.boot_tick, 10 * HZ)
        return out

    def ask(self, req: bytes, tls: int) -> bytes:
        """The bytes the handler returns, or nothing when the machine would wait for more of the request."""
        cpu, Recorder.reads = self.sim.cpu, 0
        rx, out = H.WS_ALLOC_BASE + Q["WS_TCP_RX_OFF"] + 15 * 0x20000, H.WS_ALLOC_BASE + Q["WS_HTTP_PLAIN_OFF"]
        cpu.mem_write(cpu.reg_read(UC_ARM64_REG_X19) + Q["ST_TCP_TABLE"] + 15 * 64 + Q["TCS_PEER_IP"], struct.pack("<I", H.sim_module.CLIENT_IP))
        cpu.mem_write(rx, req)
        if not self.sim.call("http_check_complete", rx, len(req)) & 0xFFFFFFFF:
            return b""
        n = self.sim.call("beacon_handle_http", rx, len(req), out, tls, count=4_000_000_000) & 0xFFFFFFFF
        assert 0 < n <= Q["HTTP_RESP_MAX"], n
        return bytes(cpu.mem_read(out, n))

    def fields(self, names: list) -> dict:
        return {FIELDS[n][0]: b64(self.state_bytes(n, FIELDS[n][1])) for n in names}

    def x21(self) -> str:
        return str(self.sim.cpu.reg_read(UC_ARM64_REG_X21))

    def volumes(self, size: int = 0) -> list[bytes]:
        out = []
        for off in (Q["WS_LIVE_COW_OFF"], Q["WS_STAGE_COW_OFF"], Q["WS_DRAFT_COW_OFF"]):
            n = size or Q["COW_DATA_OFF"] + struct.unpack("<Q", self.workspace(off + 0x10, 8))[0]
            out.append(self.workspace(off, n))
        # The commit writes these numbers of the staged header itself (root word, generation, bank, reserved versions), whatever is
        # there before. When versions are reserved the live header alone gets new ones.
        stage = bytearray(out[1])
        for a, b in ((8, 16), (0x18, 0x20), (0x24, 0x28), (0x30, 0x38)):
            stage[a:b] = out[0][a:b]
        out[1] = bytes(stage)
        return out


def _mrs(cpu, uc, reg, cp, data, other=UnicornCpu._mrs) -> bool:
    if Recorder.clock is None or (cp.op0, cp.op1, cp.crn, cp.crm) != (3, 3, 14, 0) or cp.op2 not in (1, 2):
        return other(cpu, uc, reg, cp, data)
    Recorder.reads += 1                                 # CNTPCT_EL0, CNTVCT_EL0. A wait for a deadline must end some day.
    uc.reg_write(reg, Recorder.clock + max(0, Recorder.reads - 20_000) * 1000)
    return True


UnicornCpu._mrs = _mrs


def plain(v: bytes) -> bytes:
    """A volume without what follows from the random salt of its sealed block: digest, MAC and that block."""
    v = bytearray(v)
    for a, b in ((0x80, 0xA0), (0xE0, 0x100), (Q["COW_SEAL_OFF"], Q["COW_SEAL_OFF"] + 0xC0)):
        v[a:b] = bytes(b - a)
    return bytes(v)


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
    m = Recorder(nvram={}, backend="unicorn")
    root = next(v[1] for k, v in m.nvram.items() if k[1] == "AdamantSeal")
    st = json.loads(json.loads(m.ask(scenarios.tool("status", {"full": True}, None), 1).split(b"\r\n\r\n", 1)[1])["result"]["content"][0]["text"])
    rec = {"iid": m.state_bytes("ST_IID_STR", m.state("ST_IID_LEN")).decode(), "root": b64(root[-32:]), "tick": str(m.boot_tick), "image": b64(m.state_bytes("ST_IMAGE_SHA256", 32)),
           "handlers": st["service_handlers"], "x21": m.x21(), "load": m.fields(LOADED), "same": m.fields(COMPARED), "live": b64(m.volumes()[0]),
           "ex": []}
    kind, _, part = name.partition(":")
    gen, resp, done = scenarios.play(kind, int(part or 0), m.bootstrap_token(), st["service_handlers"], m.state_bytes("ST_TLS_P256_PUB", 65)), None, False
    t0 = time.process_time()
    while time.process_time() - t0 < budget:
        try:
            req = gen.send(resp)
        except StopIteration:
            done = True
            break
        Recorder.clock += int(getattr(req, "after", 0.01) * HZ)
        poke = [n for n in ("ST_KV_FLOOR",) if isinstance(req, scenarios.UsedUp)]
        for n in poke:
            m.poke_state(n, struct.pack("<Q", m.state("ST_KV_RESERVED", 8)))
        poke = m.fields(poke)
        resp = m.ask(bytes(req), 0 if isinstance(req, scenarios.Clear) else 1)
        now = m.volumes()
        rec["ex"].append({"root": b64(now[0][0x80:0xA0]), "vol": [hashlib.sha256(plain(v)).hexdigest() for v in now], "req": b64(req), "tls": 0 if isinstance(req, scenarios.Clear) else 1, "resp": b64(resp), "tick": str(Recorder.clock), "x21": m.x21(), "poke": poke,
                          "same": m.fields(COMPARED), "ext": [extents(v) for v in now]})
        if m.state("ST_PENDING_POWER_OP"):
            done = True
            break
    m.sim._nvme_flush(list(m.sim.nvme_cache))
    banks = {b: cf.read_bank(m.disk, b) for b in cf.BANK_LBA}       # the factory volume in ring A carries the bank number 0
    rec |= {"done": done, "end": [b64(v) for v in m.volumes()],
            "banks": {b: b64(v) for b, v in banks.items() if v[:8] == cf.MAGIC and cf.parse_header(v)["bank"] == b}}
    Path(out).write_text(json.dumps(rec))


if __name__ == "__main__":
    main()
