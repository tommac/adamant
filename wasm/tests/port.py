"""The wasm build behind the interface of tests/security/harness.py, so that the adversarial suites written for the ARM64
kernel run against the port unchanged.

`install(module)` replaces harness.Machine and policy.Policy before a suite is imported. What a tab does not have (TLS
records, TCP, an NVMe controller, UEFI, HVF) is not imitated: tests that need it are listed with a reason in security.py.
A test that writes to the disk of a running machine reaches the module too. Two things are translated, because only their addresses differ: the disk image of the port shows its banks where the ARM64
disk has them (Disk), and root key and floor appear in the form of the two firmware variables.
"""
from __future__ import annotations

import base64
import hashlib
import json
from pathlib import Path
import secrets
import struct
import subprocess
import sys
import types

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests/security"), str(HERE)]

try:
    import unicorn  # noqa: F401
except ImportError:                 # the harness imports it, the port does not use it
    class _Names(types.ModuleType):
        def __getattr__(self, name):
            if name.startswith("__"):
                raise AttributeError(name)
            return type(name, (Exception,), {}) if name.startswith("Uc") else 0
    for n in ("unicorn", "unicorn.arm64_const"):
        sys.modules[n] = _Names(n)

from unicorn.arm64_const import UC_ARM64_REG_X21  # noqa: E402

import cow_format as cf  # noqa: E402
import cryptolib  # noqa: E402
import harness as H  # noqa: E402
import scenarios  # noqa: E402
from fields import FIELDS  # noqa: E402

HDR = 88            # of the packed state, see pack in wasm/hal.bfc
Q = H.EQU
EXTRA = {"ST_FLOOR_MAC": (1552, 32), "ST_CALLER_ID": (976, 8), "ST_DRBG_KEY": (1232, 32), "ST_NVME_ACTIVE_RING": (96, 4), "X21": (0, 8), "ST_OS_WORD": (0, 8)}
GUID = H.sim_module._guid(cf.VENDOR_GUID)
SEAL, FLOOR = (GUID, cf.SEAL_NAME), (GUID, cf.FLOOR_NAME)
LIVE, STAGE, DRAFTS, VOLUME = Q["WS_LIVE_COW_OFF"], Q["WS_STAGE_COW_OFF"], Q["WS_DRAFT_COW_OFF"], 0x600000


class Disk:
    """The disk image of the port (disk_image in wasm/hal.bfc), addressed like the ARM64 disk."""
    AT = [cf.BANK_LBA[b] * 512 for b in (cf.BANK_RING_A, cf.BANK_RING_B, *range(cf.BANK_SNAP0, cf.BANK_SNAP0 + 8))]

    def __init__(self, image: bytes = b""):
        self.load(image)

    def load(self, image: bytes) -> None:
        self.banks, at = [bytearray() for _ in range(11)], 52
        if image:
            H.check(image[:8] == b"ADMNTDS2", "disk image of the port")
            for bank, n in zip(self.banks, struct.unpack_from("<11I", image, 8)):
                bank[:] = image[at : at + n]
                at += n

    def __bytes__(self) -> bytes:
        return b"ADMNTDS2" + struct.pack("<11I", *map(len, self.banks)) + b"".join(self.banks) if any(self.banks) else b""

    def _bank(self, at: int) -> tuple[bytearray, int]:
        i = max(i for i, base in enumerate(self.AT) if base <= at)
        return self.banks[i], at - self.AT[i]

    def __getitem__(self, k):
        if isinstance(k, int):
            return self[k : k + 1][0]
        bank, at = self._bank(k.start)
        return bytes(bank[at : at + k.stop - k.start]).ljust(k.stop - k.start, b"\0")

    def __setitem__(self, k, data) -> None:
        if isinstance(k, int):
            k, data = slice(k, k + 1), bytes([data])
        if k == slice(None):            # all of it, as bytes(disk) gave it
            self.load(data)
            return
        bank, at = self._bank(k.start)
        bank.extend(bytes(max(0, at + len(data) - len(bank))))
        bank[at : at + len(data)] = data

    def index(self, data: bytes, start: int) -> int:
        bank, at = self._bank(start)
        return start - at + bank.index(data, at)


class WasmRpc:
    def __init__(self, module: Path):
        self.p = subprocess.Popen(["node", str(HERE / "rpc.mjs"), str(module)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def __call__(self, op: str, *args):
        enc = lambda a: "=" + base64.b64encode(a).decode() if isinstance(a, (bytes, bytearray)) else a
        self.p.stdin.write(json.dumps([op, *map(enc, args)]) + "\n")
        self.p.stdin.flush()
        ok, r = json.loads(self.p.stdout.readline())
        if not ok:
            raise RuntimeError(f"{op}: {r}")
        dec = lambda x: base64.b64decode(x[1:]) if isinstance(x, str) and x[:1] == "=" else x
        return [dec(x) for x in r] if isinstance(r, list) else dec(r)

    def close(self) -> None:
        self.p.stdin.close()
        self.p.wait()


def Rpc(module: Path):
    """A module for the browser, or a program for EL0 (../../tests/bare/native.py)"""
    if Path(module).suffix == ".wasm":
        return WasmRpc(module)
    sys.path.insert(0, str(ROOT / "tests/bare"))
    from native import Rpc as NativeRpc
    return NativeRpc(module)


class Sim:
    """The few things the suites ask of the simulator itself."""
    backend = "wasm"

    def __init__(self, machine: "Port"):
        self.m, self.nvme_io_fault, self.cpu, self.scratch = machine, None, self, {}
        self.nvme_log: list[tuple] = []         # one write for every time the host stored the disk
        self.nvme_cache: list = []

    @property
    def psci_calls(self) -> list:
        op = self.m.state("ST_PENDING_POWER_OP")
        return [op] if op else []

    def step_os(self, *a) -> None:
        pass

    def _nvme_flush(self, *a) -> None:
        pass

    def call(self, name: str, *args: int) -> int:
        if name == "uptime_s":
            return self.m.now() // self.m.state("ST_TIMER_HZ", 8)
        if name == "seal_mint":
            r = self.m.rpc("bytes", "x_mint", self.m.rpc("state"), str(args[0]), str(args[1]), self.scratch[args[3]][: args[4]] if args[4] else b"")
            n = struct.unpack_from("<I", r)[0]
            self.scratch[args[2]] = r[4 : 4 + n]
            self.m.rpc("load", r[4 + n :])
            return n
        if name == "seal_accept":
            s = lambda v: str(v - (1 << 64) if v >> 63 else v)
            return int(self.m.rpc("call", "x_accept", self.m.rpc("state"), s(args[0]), s(args[1]), self.scratch[args[2]][:16], self.scratch[args[3]][: args[4]] if args[4] else b""))
        if name in ("storage_commit_staged", "cow_snapshot_create", "storage_reserve_versions"):
            r = self.m.rpc("bytes", {"storage_c": "x_commit", "storage_r": "x_reserve", "cow_snaps": "x_snap"}[name[:9]], self.m.rpc("state"))
            before = self.m.state("ST_COW_GEN64", 8)
            self.m.rpc("load", r[8:])
            if self.m.state("ST_COW_GEN64", 8) != before:
                self.m.store()
            return struct.unpack_from("<Q", r)[0]
        if name == "cow_read_bank":
            bank = {v: k for k, v in cf.BANK_LBA.items()}[args[0]]
            return int(self.m.rpc("call", "x_bank", self.m.rpc("state"), bytes(cf.read_bank(self.m.disk, bank, self.m.bank_at(bank))), str(args[2])))
        if name == "cow_snapshot_load":
            vol, at = self.m.rpc("bytes", "x_snapv", self.m.rpc("state"), str(args[0])), 0x7000_0000 + args[0]
            self.scratch[at] = vol.ljust(VOLUME, b"\0")
            return at if vol else 0
        if name == "audit_record_event":
            self.m.rpc("load", self.m.rpc("bytes", "x_audit", self.m.rpc("state"), self.scratch[args[0]][: args[1]], str(args[2])))
            return 0
        if name == "audit_verify_live":
            return int(self.m.rpc("call", "x_ring", self.m.rpc("state")))
        if name == "file_fits":
            return int(self.m.rpc("call", "fits", str(args[0])))
        if name == "http_parse_head":
            raw = self.scratch[args[0]][: args[1]]
            h = self.m.rpc("bytes", "x_head", raw)
            self.head = (h[:4] + h[8:]).ljust(44, b"\0")
            status, more = struct.unpack_from("<II", h)
            return 0 if more else status
        if name in ("json_check", "json_count_members", "find_json_key", "json_member_bool"):
            raw = self.scratch[args[0]][: args[1]].lstrip(b" \t\r\n")
            if name == "json_check":
                return int(self.m.rpc("call", "json_ok", raw))
            if name == "json_count_members":
                return int(self.m.rpc("call", "jcount", raw, "1", "0"))
            key = self.scratch[args[2]][: args[3]]
            if name == "find_json_key":
                return int(self.m.rpc("call", "jpos", raw, key)) + 1
            v = int(self.m.rpc("call", "jb", raw, key))
            self.call_x1 = {-1: 0, 2: 2}.get(v, 1)
            return v if v in (0, 1) else 0
        raise NotImplementedError(name)

    @staticmethod
    def _volume(addr: int) -> tuple[int, int] | None:
        """(0 Live or 1 drafts, offset) when `addr` lies in a volume. The port has no staged one: a commit starts from Live."""
        for which, base in ((0, LIVE), (0, STAGE), (1, DRAFTS)):
            if 0 <= addr - H.WS_ALLOC_BASE - base < VOLUME:
                return which, addr - H.WS_ALLOC_BASE - base
        return None

    def reg_read(self, reg: int) -> int:
        """x21, the word of system state, is register 0 of the port. It has no other register in common with the kernel."""
        if reg != UC_ARM64_REG_X21:
            raise NotImplementedError(f"register {reg}")
        return self.m.state("X21", 8)

    def mem_read(self, addr: int, size: int) -> bytes:
        v = self._volume(addr)
        return self.scratch[addr][:size] if v is None else self.m.volume(v[0])[v[1] : v[1] + size].ljust(size, b"\0")

    def mem_write(self, addr: int, data: bytes) -> None:
        v = self._volume(addr)
        if v is None:
            self.scratch[addr] = bytes(data)
        else:
            self.m.patch(1 + v[0], v[1], data, cf.DATA_OFF + (5 << 20))


class Port(H.Machine):
    module: Path

    def __init__(self, disk=None, nvram=True, boot=True, user_data=None):       # a tab has no user data
        self.rpc = Rpc(self.module)
        self.disk = Disk() if disk is None else disk
        self.nvram = {} if nvram is True else nvram
        self.port, self.token, self.counter, self.boot_ticks = 40000, None, 0, 0
        if boot:
            self.boot()

    # --- lifecycle
    def boot(self) -> str:
        self.sim = Sim(self)
        self.boot_ticks = self.counter
        nv = b""
        if self.nvram is not None:              # the host makes the key before the first boot and keeps it with the floor
            self.seal_mode = 2 if SEAL in self.nvram else 1
            self.nvram.setdefault(SEAL, (cf.SEAL_ATTRS, struct.pack("<Q", 1) + secrets.token_bytes(32)))
            self.nvram.setdefault(FLOOR, (cf.FLOOR_ATTRS, bytes(40)))
            nv = self.nvram[SEAL][1][8:40] + self.nvram[FLOOR][1]
        self.rpc("boot", bytes(self.disk), secrets.token_bytes(48), H.INSTANCE_ID, "0", nv)
        self.seen = bytes(self.disk)
        self.uart = self.rpc("uart")
        self.sim.uart_out = self.uart.encode()
        return self.uart

    def only_console_credential(self) -> bool:
        want = hashlib.sha256(b"ADAMANT-ROOT-v1\0" + (self.bootstrap_token() or "").encode()).digest()
        return self.state("ST_AUTH_MODE") == 1 and self.state_bytes("ST_ROOT_VERIFIER", 32) == want

    def store(self) -> None:
        """What the page does with a new volume: disk and floor together."""
        if self.nvram is not None:
            self.disk.load(self.rpc("disk"))
            self.seen = bytes(self.disk)
            self.nvram[FLOOR] = (cf.FLOOR_ATTRS, self.state_bytes("ST_SEAL_FLOOR", 8) + self.state_bytes("ST_FLOOR_MAC", 32))
            self.sim.nvme_log.append((1, 0, 0))

    def disk_changed_by_test(self) -> None:
        """The module holds its disk as a value. When a test has written to the disk of a running machine, it gets that one."""
        if bytes(self.disk) == self.seen:
            return
        s, parts = self.packed, self.parts()
        old, lens = parts[7:18], list(struct.unpack_from("<20I", s, 8))
        lens[7:18] = map(len, self.disk.banks)
        end = old[-1][0] + old[-1][1]
        self.rpc("load", s[:8] + struct.pack("<20I", *lens) + s[HDR : old[0][0]] + b"".join(self.disk.banks) + s[end:])
        self.seen = bytes(self.disk)

    def reboot(self, power_cut=True) -> str:                # leaving the page is always a power cut
        return self.boot()

    def now(self) -> int:
        return self.counter - self.boot_ticks

    # --- protocols
    def raw(self, request: bytes, tls: bool = True):
        self.disk_changed_by_test()
        self.port += 1
        self.counter += 10_000
        self.rpc.peer = H.sim_module.CLIENT_IP         # the program for EL0 is told; a tab has one peer
        out, stored = self.rpc("ask", bytes(request), 1 if tls else 0, str(self.now()), int(self.sim.nvme_io_fault is not None))
        if stored:
            self.store()
        head, body = out.split(b"\r\n\r\n", 1)
        lines = head.decode("latin-1").split("\r\n")
        return int(lines[0].split()[1]), {k.strip().lower(): v.strip() for k, v in (ln.split(":", 1) for ln in lines[1:])}, body

    # --- memory
    def parts(self) -> list[tuple[int, int]]:
        """(offset, length) of the registers, Live, the drafts and so on in the packed state."""
        s, at, out = self.packed, HDR, []
        for n in struct.unpack_from("<20I", s, 8):
            out.append((at, n))
            at += n
        return out

    @property
    def packed(self) -> bytes:
        return self.rpc("state")

    def volume(self, which: int) -> bytes:
        s = self.packed
        at, n = self.parts()[1 + which]
        return s[at : at + n]

    def staged(self) -> bytes:
        """What a commit without drafts writes: Live, with the call and fault counters of the services at 0 (settled in hal.bfc)."""
        v = bytearray(self.volume(0))
        for i in range(16):
            v[41224 + 256 * i : 41236 + 256 * i] = bytes(12)
        return bytes(v)

    def patch(self, part: int, off: int, data: bytes, room: int = 0) -> None:
        """Change bytes of one part. A volume ends behind its last extent here; `room` gives it the zeros that follow on ARM64."""
        s = bytearray(self.packed)
        at, n = self.parts()[part]
        if room > n:
            s[at + n : at + n] = bytes(room - n)
            struct.pack_into("<I", s, 8 + 4 * part, room)
        s[at + off : at + off + len(data)] = data
        self.rpc("load", bytes(s))

    def state_bytes(self, name: str, size: int) -> bytes:
        if name == "ST_TLS_CERT_LIST":
            at, n = self.parts()[3]
            return self.packed[at : at + n][:size]
        if name == "SVP_HEAD":
            return self.sim.head[:size]
        if name == "ST_BOOT_TICKS":
            return struct.pack("<Q", self.boot_ticks & (1 << 64) - 1)
        if name == "ST_TLS_CERT_DER":           # a tab has no certificate of its own: the first one it could install
            return scenarios.cert(self.state_bytes("ST_TLS_P256_PUB", 65))[:size]
        if name == "ST_TLS_CERT_LEN":
            return struct.pack("<I", len(self.state_bytes("ST_TLS_CERT_DER", 1 << 16)))
        if name == "ST_SEAL_MODE":              # known to the host, not to the module
            return struct.pack("<I", 0 if self.nvram is None else self.seal_mode)
        if name == "ST_FLOOR_PENDING":          # disk and floor are one transaction
            return bytes(size)
        s, (at, n) = self.packed, self.parts()[0]
        if name == "ST_SVC_PRIV":
            return s[at : at + n]               # more than was asked for: every register
        off = (FIELDS.get(name) or EXTRA[name])[0]
        return s[at + off : at + off + size]

    def poke_state(self, name: str, data: bytes) -> None:
        if name == "ST_BOOT_TICKS":
            self.boot_ticks = struct.unpack("<q", data)[0]
        else:
            self.patch(0, (FIELDS.get(name) or EXTRA[name])[0], data)

    def workspace(self, off: int, size: int) -> bytes:
        if off == Q["WS_SNAP_BANKS_OFF"]:       # snapshots are read from the disk value, there is no copy in memory
            return b""
        out = b""
        for base, volume in ((LIVE, self.volume(0)), (STAGE, self.staged()), (DRAFTS, self.volume(1))):
            if base <= off < base + VOLUME and len(out) < size:
                out += volume[off - base :].ljust(base + VOLUME - off, b"\0")
                off = base + VOLUME
        H.check(out, f"no such memory: {off:#x}")
        return out[:size]


class _Memory:
    """The part of Unicorn that cryptolib.Buf uses."""

    def __init__(self):
        self.ram, self.stubbed = bytearray(0x400000), False

    def mem_write(self, addr: int, data: bytes) -> None:
        if addr < cryptolib.HEAP:
            self.stubbed = True             # a test replaced crypto_p256_sign_der by "return 1"
        else:
            self.ram[addr - cryptolib.HEAP : addr - cryptolib.HEAP + len(data)] = data

    def mem_read(self, addr: int, size: int) -> bytes:
        return bytes(self.ram[addr - cryptolib.HEAP : addr - cryptolib.HEAP + size])


class Bare:
    """cryptolib.Bare for Ed25519 and for the certificate and CSR checks of the port."""
    rpc = None

    def __init__(self, seed=None, rndr=None):
        Bare.rpc = Bare.rpc or Rpc(Port.module)
        self.uc, self.fields, self.syms = _Memory(), {}, {"crypto_p256_sign_der": 0}
        self.reset()

    buf, data = cryptolib.Bare.buf, cryptolib.Bare.data

    def reset(self) -> None:
        self.brk = cryptolib.HEAP + 0x1000

    def poke(self, name: str, data: bytes) -> None:
        self.fields[name] = data

    def peek(self, name: str, n: int) -> bytes:
        return self.fields[name][:n]

    def call(self, name: str, *a: int) -> int:
        rd, wr = self.uc.mem_read, self.uc.mem_write
        fn = lambda f, *x: self.rpc("bytes", f, *x)
        flag = lambda f, *x: int(self.rpc("call", f, *x))
        put = lambda at, b: wr(at, b) or 1
        if name == "crypto_ed25519_keypair":
            x = fn("ed_expand", rd(a[0], 32))
            return put(a[1], x) and put(a[2], fn("ed_base", x[:32]))
        if name == "crypto_ed25519_sign":
            return put(a[4], fn("ed_sign", rd(a[0], 64), rd(a[1], 32), rd(a[2], a[3])))
        if name == "crypto_p256_build_selfsigned_cert":
            der = scenarios.cert(self.fields["ST_TLS_P256_PUB"])
            self.fields.update(ST_TLS_CERT_DER=der, ST_TLS_CERT_LEN=struct.pack("<I", len(der)))
            return 1
        pub = self.fields.get("ST_TLS_P256_PUB")
        if name == "crypto_csr_sign":
            info = rd(a[0], a[1])
            if not flag("csr_ok", info, pub):
                return 0
            if self.uc.stubbed:
                return 1
            sig = fn("p256_sign", self.fields["ST_TLS_P256_PRIV"], info)
            return put(a[2], sig) and len(sig)
        if name == "crypto_x509_leaf_match":
            return flag("cert_ok", rd(a[0], a[1]), pub)
        if name == "crypto_cert_list_check":
            return flag("certs_ok", rd(a[0], a[1]), str(a[2]), pub)
        raise NotImplementedError(name)


class Policy:
    """The kernel's policy functions as they are compiled into the module."""
    rpc = None

    def __init__(self, path=None):
        Policy.rpc = Policy.rpc or Rpc(Port.module)

    def __getattr__(self, name: str):
        if name.startswith("_"):
            raise AttributeError(name)
        return lambda *a: int(self.rpc("call", name, *(str(v - (1 << 64) if v >> 63 == 1 else v) for v in a)))


def install(module: Path) -> None:
    Port.module = module
    tab = Path(module).suffix == ".wasm"
    Port.MORE_TOOLS, Port.OWN_TOOLS = frozenset({"do", "look"} if tab else {"task", "code", "do", "look", "run"}), frozenset(() if tab else ("node",))      # ../../bare has them all
    H.Machine = Port
    cryptolib.Bare = Bare
    fake = types.ModuleType("policy")
    fake.Policy = Policy
    sys.modules["policy"] = fake
