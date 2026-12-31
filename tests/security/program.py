"""The machine whose services are one BAIFAI program at EL0, for the suites that look into it.

The drivers, TCP, TLS and the page tables are the kernel's, and a test reads their state where it always did. Volumes, credentials and registers belong to the
program. An image linked with the test program (tests/bare/units.bfc) hands them out through the real supervisor: prog_ask is called with messages that the
image for users does not have. On that one a test that needs them is skipped with this reason, and everything over the wire runs.
"""
from __future__ import annotations

import hashlib
import hmac
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "wasm/tests"), str(HERE.parent / "bare")]

import harness as H  # noqa: E402
import suite_records  # noqa: E402
import port  # noqa: E402  the same volumes, registers and functions as in the browser build
from fields import FIELDS  # noqa: E402
from native import Rpc as NativeRpc  # noqa: E402

Q = H.EQU
PRG = Q["ST_PROGRAM"]
SNAPS = Q["WS_SNAP_BANKS_OFF"]
# The kernel has its own copy of these, and that is the one in use.
KERNEL = {"ST_TIMER_HZ", "ST_PENDING_POWER_OP", "ST_FW_DROPS", "ST_FW_DENY_IP", "ST_FW_DENY_MASK", "ST_FW_SYN_TOKENS", "ST_FW_SYN_CAP", "ST_TLS_P256_PRIV", "ST_TLS_P256_PUB",
          "ST_TLS_CERT_CUSTOM", "ST_TLS_CERT_COUNT", "ST_SEAL_FLOOR", "ST_FLOOR_MAC", "ST_CRYPTO_POST_OK", "ST_IMAGE_SHA256"}
OWN = {k: v for k, v in (FIELDS | {k: v for k, v in port.EXTRA.items() if k in ("ST_CALLER_ID", "ST_NVME_ACTIVE_RING")}).items() if k not in KERNEL}


class Rpc(NativeRpc):
    """The operations of tests/bare/native.py, on the machine that is running."""

    def __init__(self, m: "Machine"):
        self.m = m

    def ask(self, message: bytes) -> bytes:
        return self.m.tell(message)


def keys() -> port.Bare:
    """cryptolib.Bare for what the program does with its keys: certificates, requests for them, signatures."""
    port.Bare.rpc = Rpc(H.Machine())
    return port.Bare()


class Scratch:
    """What a test wrote to memory of the kernel, by its address."""

    def __init__(self, m: "Machine"):
        self.m = m

    def __getitem__(self, at: int):
        return self.m.made.get(at) or _At(self.m, at)

    def __setitem__(self, at: int, data: bytes) -> None:
        if at < 0x70000000:
            self.m.kernel_write(at, bytes(data))
        else:
            self.m.made[at] = bytes(data)


class _At:
    def __init__(self, m: "Machine", at: int):
        self.m, self.at = m, at

    def __getitem__(self, k: slice) -> bytes:
        return bytes(self.m.kernel_read(self.at + (k.start or 0), k.stop - (k.start or 0)))


class Inside(port.Sim):
    """Functions that the assembly had and the program has under another name."""

    def __init__(self, m: "Machine"):
        self.m, self.scratch, self.cpu = m, Scratch(m), self

    def call(self, name: str, *args: int) -> int:
        kinds = {"storage_commit_staged": b"c", "cow_snapshot_create": b"s", "storage_reserve_versions": b"r", "cow_snapshot_restore": b"b"}
        if name in kinds:
            return struct.unpack("<Q", self.m.tell(b"W" + kinds[name] + bytes(args)))[0]
        if name == "uptime_s":
            return self.m.kernel_call("prog_uptime_us") // 1_000_000
        if name == "cow_snapshot_load":
            vol, at = self.m.tell(b"V" + bytes(args)), 0x7000_0000 + args[0]
            self.scratch[at] = vol.ljust(port.VOLUME, b"\0")
            return at if vol else 0
        return super().call(name, *args)


HEADS = (20480, 28672)       # blocks of 4096 bytes, see bare/store.bfc


class Machine(H.Machine):
    placed = (0, 0)
    keeps_seals = True
    parts, volume, staged, patch = port.Port.parts, port.Port.volume, port.Port.staged, port.Port.patch
    MORE_TOOLS = frozenset({"task", "code", "do", "look", "run"})
    OWN_TOOLS = frozenset({"node"})

    def boot(self, prepare=None, expect_ready: bool = True, **over) -> str:
        def also(sim):
            self.enter(sim)
            if prepare:
                prepare(sim)
        out = super().boot(also, expect_ready, **over)
        if self.sim.ready_reached:
            self.ready()
        return out

    def ready(self) -> None:
        """Other work of the computer that runs the tests is no reason to stop a message."""
        self.limit(300)

    def limit(self, seconds: float) -> None:
        at = self.sim.cpu.reg_read(H.UC_ARM64_REG_X19) + PRG + Q["PRG_LIMIT"]
        self.kernel_write(at, struct.pack("<Q", int(seconds * self.state("ST_TIMER_HZ", 8))))

    def prg(self, name: str, size: int = 4) -> int:
        return int.from_bytes(self.kernel_read(self.sim.cpu.reg_read(H.UC_ARM64_REG_X19) + PRG + Q[name], size), "little")

    def enter(self, sim) -> None:
        self.made: dict[int, bytes] = {}
        self.sim, self.rpc, inside = sim, Rpc(self), Inside(self)
        cpu, self.kernel_call = sim.cpu, sim.call
        self.kernel_read, self.kernel_write = cpu.mem_read, cpu.mem_write

        def call(name, *args, **kw):
            if name in self.syms:
                return self.kernel_call(name, *args, **kw)
            out = inside.call(name, *args)
            sim.call_x1 = getattr(inside, "call_x1", 0)
            return out

        def read(addr, size):
            return self.workspace(addr - H.WS_ALLOC_BASE, size) if port.Sim._volume(addr) else self.made[addr][:size] if addr in self.made else self.kernel_read(addr, size)

        def write(addr, data):
            v = port.Sim._volume(addr)
            if v is None:
                return self.kernel_write(addr, data)
            self.patch(1 + v[0], v[1], data, port.cf.DATA_OFF + (5 << 20))

        sim.call, cpu.mem_read, cpu.mem_write, sim.inside = call, read, write, inside

    def tell(self, message: bytes) -> bytes:
        """One message to the program, as the supervisor gives it one, when no other thread of the test has the machine."""
        with self.sim.busy:
            return self._tell(message)

    def _tell(self, message: bytes) -> bytes:
        if not (H.BUILD / "units").exists():
            raise H.Skip(suite_records.NEEDS_MESSAGES)
        x19 = self.sim.cpu.reg_read(H.UC_ARM64_REG_X19)
        at = H.WS_ALLOC_BASE + Q["WS_TX_LONG_OFF"]
        H.check(len(message) <= 0x1800000, "message for the program")
        self.kernel_write(at, message)
        self.kernel_write(x19 + PRG + Q["PRG_HEAD_LEN"], bytes(8))
        got = self.kernel_call("prog_ask", at, len(message), count=8_000_000_000)
        H.check(got == 1, f"the program did not answer {message[:12]!r}: {got}")
        a, n = struct.unpack("<QQ", self.kernel_read(x19 + PRG + Q["PRG_ANSWER"], 16))
        out = bytes(self.kernel_read(a, n))
        self.kernel_write(x19 + PRG + Q["PRG_ANSWER_LEN"], bytes(8))
        return out

    @property
    def packed(self) -> bytes:
        return self.tell(b"S")

    def state_bytes(self, name: str, size: int) -> bytes:
        if name == "X21":
            return self.registers()[: size]
        if name == "SVP_HEAD":
            return self.sim.inside.head[:size]
        if name == "ST_SVC_PRIV":
            return self.registers()
        return self.registers()[OWN[name][0] :][:size] if name in OWN else super().state_bytes(name, size)

    def registers(self) -> bytes:
        s = self.packed
        return s[port.HDR : port.HDR + struct.unpack_from("<I", s, 8)[0]]

    def poke_state(self, name: str, data: bytes) -> None:
        if name in KERNEL or name not in OWN:
            super().poke_state(name, data)
        if name in OWN or name in FIELDS and "deny" in name.lower():
            self.patch(0, (OWN.get(name) or FIELDS[name])[0], data)

    def bank_at(self, bank: int) -> int:
        """A ring volume lies at either of two places: the head in force names it by its digest. A test may have broken both since, so the last answer is kept."""
        place = port.cf.BANK_LBA[bank] * 512
        heads = [(struct.unpack_from("<Q", h, 8)[0], h) for h in (bytes(self.disk[at * 4096 : at * 4096 + 512]) for at in HEADS) if h[:8] == b"ADMNTHD1"]
        if bank > 2 or not heads:
            return place
        number, head = max(heads)
        if self.placed[0] != number:
            for i in (1, 2):
                at = port.cf.BANK_LBA[i] * 512
                if bytes(self.disk[at + 224 : at + 256]) == head[144:176]:
                    self.placed = (number, (struct.unpack_from("<Q", head, 40)[0] & 1) + 1 != i)
        return port.cf.BANK_LBA[bank ^ (3 if self.placed[1] else 0)] * 512

    # --- heads: which volume is in force, signed with a key that comes from the root key
    def head(self) -> tuple[int, int, bytearray]:
        """(where it lies, number, head and record) of the newest one"""
        at = max((HEADS[i] * 4096 for i in (0, 1) if self.disk[HEADS[i] * 4096 :][:8] == b"ADMNTHD1"), key=lambda a: struct.unpack_from("<Q", self.disk, a + 8)[0])
        n = struct.unpack_from("<Q", self.disk, at + 16)[0]
        return at, struct.unpack_from("<Q", self.disk, at + 8)[0], self.disk[at : at + 128 + n]

    def floor_named(self) -> bytes:
        """What the floor has to be: number and MAC of the newest head"""
        _, number, h = self.head()
        return struct.pack("<Q", number | 1 << 62) + h[96:128]

    def name_volume(self, vol: bytes) -> None:
        """Make the newest head and the floor name this volume, as only this machine could."""
        at, number, h = self.head()
        r, g, d, p = (struct.unpack_from("<Q", h, 128 + a)[0] for a in (64, 72, 80, 88))       # wasm/record.bfc: tasks, journal, orders, papers
        H.check(p == 0, "a head with papers: not needed so far")
        t, j, o = bytes(h[296 : 296 + r]), bytes(h[296 + r :][:g]), bytes(h[296 + r + g :][:d])
        macs = lambda b, first, n: b"".join(b[i + n - 32 : i + n] for i in range(first, len(b), n))  # noqa: E731
        h[136:176] = vol[24:32] + vol[224:256]
        key = hmac.new(self.nvram[port.SEAL][1][8:40], b"ADAMANT-KEY-REC\0", hashlib.sha256).digest()
        h[264:296] = hmac.new(key, b"PARLEY-RECORD" + h[128:264] + macs(t, 0, 760) + j[:72] + o[:8] + macs(o, 8, 512), hashlib.sha256).digest()
        h[96:128] = hmac.new(key, b"ADAMANT-HEAD\0" + h[:96] + h[128:296], hashlib.sha256).digest()
        self.disk[at : at + len(h)] = h
        self.nvram[port.FLOOR] = (7, struct.pack("<Q", number | 1 << 62) + h[96:128])

    def workspace(self, off: int, size: int) -> bytes:
        if off < 1 << 32:
            return super().workspace(off, size)
        return port.Port.workspace(self, off, size)
