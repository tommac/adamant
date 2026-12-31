"""Apple Hypervisor.framework backend for tools/sim.py: the part of the Unicorn `Uc` interface the simulator
uses, on a real vCPU. The guest starts at EL1 or EL2 with the MMU already on, as UEFI hands it over, so page tables,
W^X, guard pages, exceptions and EL0 are enforced by hardware instead of being modelled.
"""
from __future__ import annotations

from contextlib import contextmanager
import ctypes
import hashlib
import mmap
import os
from pathlib import Path
import platform
import secrets
import shutil
import struct
import subprocess
import sys

from unicorn import UC_HOOK_CODE, UC_HOOK_INTR, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_READ, UC_MEM_WRITE
from unicorn.arm64_const import UC_ARM64_REG_LR, UC_ARM64_REG_NZCV, UC_ARM64_REG_PC, UC_ARM64_REG_SP, UC_ARM64_REG_X0, UC_ARM64_REG_X29

ROOT = Path(__file__).resolve().parents[1]
GRANULE = 0x4000
HOOK_SMC = 0x4AF0
REQ = struct.Struct("<II QQ 36Q")
REP = struct.Struct("<II QQQQ 36Q")
SYSREG = {
    "SCTLR_EL1": 0xC080, "CPACR_EL1": 0xC082, "TTBR0_EL1": 0xC100, "TCR_EL1": 0xC102, "SPSR_EL1": 0xC200, "ELR_EL1": 0xC201,
    "ESR_EL1": 0xC290, "FAR_EL1": 0xC300, "MAIR_EL1": 0xC510, "VBAR_EL1": 0xC600, "MDSCR_EL1": 0x8012, "SP_EL0": 0xC208,
    "SCTLR_EL2": 0xE080, "HCR_EL2": 0xE088, "CPTR_EL2": 0xE08A, "TTBR0_EL2": 0xE100, "TCR_EL2": 0xE102, "MAIR_EL2": 0xE510, "ELR_EL2": 0xE201,
    "ESR_EL2": 0xE290, "FAR_EL2": 0xE300,
}


class GuestFault(RuntimeError):
    pass


def helper_path() -> Path:
    """Build and ad-hoc sign tests/hvf/hvrun.c on first use."""
    src = ROOT / "tests/hvf/hvrun.c"
    ent = ROOT / "tests/hvf/hvrun.entitlements"
    tag = hashlib.sha256(src.read_bytes() + ent.read_bytes()).hexdigest()[:16]
    out = ROOT / f"target/hvf/hvrun-{tag}"
    if not out.exists():
        out.parent.mkdir(parents=True, exist_ok=True)
        tmp = out.with_name(out.name + f".{os.getpid()}")
        subprocess.run(["clang", "-O2", "-Wall", "-o", str(tmp), str(src), "-framework", "Hypervisor"], check=True, capture_output=True, timeout=120)
        subprocess.run(["codesign", "-s", "-", "-f", "--entitlements", str(ent), str(tmp)], check=True, capture_output=True, timeout=60)
        os.replace(tmp, out)
    return out


def available() -> bool:
    if sys.platform != "darwin" or platform.machine() != "arm64" or not shutil.which("clang") or not shutil.which("codesign"):
        return False
    try:
        return subprocess.run(["sysctl", "-n", "kern.hv_support"], capture_output=True, text=True, timeout=10).stdout.strip() == "1" and helper_path().exists()
    except (OSError, subprocess.SubprocessError):
        return False


class HvfCpu:
    backend = "hvf"

    def __init__(self, el: int = 1, gic: tuple[int, int] | None = None) -> None:
        self.el, self.gic = el, gic
        self.ram: list[tuple[int, int, int]] = []   # ipa, shm offset, bytes
        self.mmio: dict[int, bytearray] = {}
        self.total = 0
        self.code_hooks: list[tuple[int, int, object]] = []
        self.mem_hooks: list[tuple[int, int, int, object]] = []
        self.intr_hooks: list[object] = []
        self.patched: dict[int, int] = {}
        self.longest = 0                             # microseconds that a run may take, 0 = as asked for
        self.regs = [0] * 36                       # x0-x30, SP_EL1, SP_EL0, PC, CPSR, SP_EL2
        self.regs[34] = 0x3C9 if el == 2 else 0x3C5    # EL2h or EL1h, DAIF masked
        self.proc: subprocess.Popen | None = None
        self.view: mmap.mmap | None = None
        self.early: list[tuple[int, bytes]] = []
        self.stop = False
        self.halted = False
        self.last_exit: dict | None = None
        self.dma_windows: list[tuple[int, int]] = []
        self.sysreg_init: dict[str, int] = {}

    # --- memory ---------------------------------------------------------------------------------------------
    def mem_map(self, base: int, size: int) -> None:
        if base % GRANULE or size % GRANULE:
            raise ValueError("HVF needs 16 KiB aligned regions")
        self.ram.append((base, self.total, size))
        self.total += size

    def mmio_map(self, base: int, size: int) -> None:
        self.mmio[base] = bytearray(size)

    def _start(self) -> None:
        import _posixshmem

        name = f"/adm{os.getpid()}-{secrets.token_hex(4)}"
        fd = _posixshmem.shm_open(name, os.O_CREAT | os.O_EXCL | os.O_RDWR, 0o600)
        try:
            os.ftruncate(fd, self.total)
            self.view = mmap.mmap(fd, self.total)
            args = [str(helper_path()), name, str(self.total), str(self.el) + (",%x,%x" % self.gic if self.gic else "")] + [f"{b:x}:{o:x}:{n:x}" for b, o, n in self.ram]
            self.proc = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0)
            if self.proc.stdout.read(4) != struct.pack("<I", 0x48565231):
                raise RuntimeError("hvrun did not start")
        finally:
            os.close(fd)
            _posixshmem.shm_unlink(name)
        for a, d in self.early:
            self.mem_write(a, d)
        self.early.clear()
        for k, v in self.sysreg_init.items():
            self.set_sysreg(k, v)

    def close(self) -> None:
        if self.proc:
            self.proc.stdin.close()
            self.proc.stdout.close()
            self.proc.wait(timeout=10)
            self.proc = None
        if self.view:
            self.view.close()
            self.view = None

    def __del__(self) -> None:
        try:
            self.close()
        except Exception:
            pass

    def _find(self, addr: int, size: int) -> int:
        for b, o, n in self.ram:
            if b <= addr and addr + size <= b + n:
                return o + addr - b
        raise GuestFault(f"host access outside guest memory: {addr:#x}+{size:#x}")

    def mem_read(self, addr: int, size: int) -> bytearray:
        for b, buf in self.mmio.items():
            if b <= addr < b + len(buf):
                return bytearray(buf[addr - b : addr - b + size])
        if self.view is None:
            self._start()
        o = self._find(addr, size)
        return bytearray(self.view[o : o + size])

    def mem_write(self, addr: int, data: bytes) -> None:
        for b, buf in self.mmio.items():
            if b <= addr < b + len(buf):
                buf[addr - b : addr - b + len(data)] = data
                return
        if self.view is None:
            self._start()
        o = self._find(addr, len(data))
        self.view[o : o + len(data)] = bytes(data)

    # --- registers ------------------------------------------------------------------------------------------
    def _sp(self) -> int:
        return {5: 31, 9: 35}.get(self.regs[34] & 15, 32)

    def _idx(self, reg: int) -> int:
        if UC_ARM64_REG_X0 <= reg < UC_ARM64_REG_X0 + 29:
            return reg - UC_ARM64_REG_X0
        if reg == UC_ARM64_REG_X29:
            return 29
        if reg == UC_ARM64_REG_LR:
            return 30
        if reg == UC_ARM64_REG_SP:
            return self._sp()
        if reg == UC_ARM64_REG_PC:
            return 33
        if reg == UC_ARM64_REG_NZCV:
            return 34                       # all of PSTATE; it is only ever put back
        raise KeyError(reg)

    def reg_read(self, reg: int) -> int:
        return self.regs[self._idx(reg)]

    def reg_write(self, reg: int, value: int) -> None:
        self.regs[self._idx(reg)] = value & 0xFFFFFFFFFFFFFFFF

    def _call(self, cmd: int, arg: int = 0, value: int = 0, nbytes: int = 0) -> tuple:
        if self.proc is None:
            self._start()
        self.proc.stdin.write(REQ.pack(cmd, arg, value, nbytes, *self.regs))
        raw = b""
        while len(raw) < REP.size:
            part = self.proc.stdout.read(REP.size - len(raw))
            if not part:
                raise RuntimeError(f"hvrun ended (exit {self.proc.wait(timeout=10)})")
            raw += part
        return REP.unpack(raw)

    def sysreg(self, name: str) -> int:
        rep = self._call(2, SYSREG[name])
        if rep[1]:
            raise RuntimeError(f"hv_vcpu_get_sys_reg({name}) = {rep[1]:#x}")
        return rep[5]

    def set_sysreg(self, name: str, value: int) -> None:
        rep = self._call(3, SYSREG[name], value)
        if rep[1]:
            raise RuntimeError(f"hv_vcpu_set_sys_reg({name}) = {rep[1]:#x}")

    # --- other processors, which run on their own from here on ------------------------------------------------
    def core_start(self, core: int, entry: int, context: int) -> int:
        """0, or what PSCI says when it can't"""
        return self._call(5, core, entry, context)[1]

    def core_freeze(self, core: int, on: bool = True) -> int:
        """It does nothing any more, until it may again. 0: it was never started, 1: it runs, 2: it stopped at something that this harness doesn't have"""
        return self._call(6, core, int(on))[1]

    # --- hooks ----------------------------------------------------------------------------------------------
    def hook_add(self, kind: int, fn, user_data=None, begin: int = 1, end: int = 0):
        if kind == UC_HOOK_CODE:
            self.code_hooks.append((begin, end, fn))
        elif kind in (UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE):
            self.mem_hooks.append((kind, begin, end, fn))
        elif kind == UC_HOOK_INTR:
            self.intr_hooks.append(fn)
        # Fault hooks are not needed: the guest takes the real exception.
        return len(self.code_hooks) + len(self.mem_hooks)

    def patch_hook(self, addr: int) -> None:
        """Observe one instruction: it becomes `smc`, and _emulate() performs the original after the callback."""
        if addr not in self.patched:
            self.patched[addr] = struct.unpack("<I", self.mem_read(addr, 4))[0]
            self.mem_write(addr, struct.pack("<I", 0xD4000003 | (HOOK_SMC << 5)))

    @contextmanager
    def unmarked(self):
        """The memory without the instructions that patch_hook() has put into it, for a guest that reads its own code. No hook ends a run meanwhile, only its time, which is short."""
        def put(words: dict[int, int]) -> None:
            for addr, word in words.items():
                self.mem_write(addr, struct.pack("<I", word))
                at = ctypes.addressof(ctypes.c_char.from_buffer(self.view, self._find(addr, 4)))
                ctypes.CDLL(None).sys_icache_invalidate(ctypes.c_void_p(at), ctypes.c_size_t(4))
        put(self.patched)
        self.longest = 20_000
        try:
            yield
        finally:
            put(dict.fromkeys(self.patched, 0xD4000003 | (HOOK_SMC << 5)))
            self.longest = 0

    def _emulate(self, addr: int) -> None:
        insn = self.patched[addr]
        r = self.regs
        if insn == 0xD65F03C0:                       # ret
            r[33] = r[30]
            return
        if insn & 0xFC000000 == 0x14000000:           # b: the first instruction of the image
            r[33] = addr + 4 * ((insn & 0x1FFFFFF) - (insn & 0x2000000))
            return
        if insn & 0xFFC00000 == 0xF9400000:           # ldr xt, [xn, #imm]
            base = r[(insn >> 5) & 31]
            r[insn & 31] = struct.unpack("<Q", self.mem_read(base + ((insn >> 10) & 0xFFF) * 8, 8))[0]
        elif insn & 0xFFC00000 == 0xA9800000:         # stp xt, xt2, [sp, #-n]!
            imm = (insn >> 15) & 0x7F
            sp = self._sp()
            assert (insn >> 5) & 31 == 31
            r[sp] = (r[sp] + ((imm - 128 if imm & 64 else imm) * 8)) & 0xFFFFFFFFFFFFFFFF
            self.mem_write(r[sp], struct.pack("<QQ", r[insn & 31], r[(insn >> 10) & 31]))
        elif insn & 0xFFE0FFE0 == 0xAA0003E0:         # mov xd, xm
            m = (insn >> 16) & 31
            r[insn & 31] = 0 if m == 31 else r[m]
        elif insn & 0xFFE00000 == 0x52800000:         # mov wd, #imm: how a function of metal/ starts for whoever calls it from hal/
            r[insn & 31] = (insn >> 5) & 0xFFFF
        elif insn & 0xFFE0FFFF == 0xEB2063FF:         # cmp sp, xm: how a function of metal/ starts for the others of it
            a, b = r[self._sp()], r[(insn >> 16) & 31]
            d = (a - b) & 0xFFFFFFFFFFFFFFFF
            flags = (d >> 63) << 3 | (d == 0) << 2 | (a >= b) << 1 | ((a ^ b) & (a ^ d)) >> 63
            r[34] = r[34] & 0x0FFFFFFF | flags << 28
        else:
            raise NotImplementedError(f"hooked instruction {insn:#010x} at {addr:#x}")
        r[33] = addr + 4

    # --- run ------------------------------------------------------------------------------------------------
    def emu_stop(self) -> None:
        self.stop = True

    def sync_dma(self) -> None:
        for base, size in self.dma_windows:
            self._call(4, 0, self._find(base, size), size)

    def emu_start(self, begin: int, until: int, timeout: int = 0, count: int = 0) -> None:
        self.regs[33] = begin
        self.stop = False
        budget = timeout or max(8_000_000, count // 100)   # microseconds of wall time: enough on a busy host, the idle hook ends a run first
        while not self.stop:
            self.sync_dma()
            rep = self._call(1, 0, min(budget, self.longest or budget))
            kind, code, esr, far, ipa = rep[0], rep[1], rep[2], rep[3], rep[4]
            self.regs[:] = rep[6:]
            self.sync_dma()
            self.last_exit = {"kind": kind, "esr": esr, "far": far, "ipa": ipa, "pc": self.regs[33]}
            if kind == 2:
                # With an interrupt controller the hypervisor waits in `wfi` itself: nothing wakes a kernel that has halted.
                self.halted = b"\x7f\x20\x03\xd5" in bytes(self.mem_read(self.regs[33] - 4, 8))
                return
            if kind != 1:
                raise RuntimeError(f"hvrun exit {kind} code {code:#x}")
            self._exit(esr, far, ipa, until)

    def _exit(self, esr: int, far: int, ipa: int, until: int) -> None:
        ec = esr >> 26
        r = self.regs
        if ec == 0x17 and esr & 0xFFFF == HOOK_SMC:
            addr = r[33]
            if addr == until:
                self.stop = True
                return
            for b, e, fn in list(self.code_hooks):
                if b <= addr <= e:
                    fn(self, addr, 4, None)
            if r[33] == addr:
                self._emulate(addr)
        elif ec in (0x16, 0x17):                      # PSCI by HVC or SMC
            if ec == 0x17:
                r[33] += 4
            for fn in self.intr_hooks:
                fn(self, 2, None)
        elif ec == 0x24 and self._is_mmio(ipa):
            self._mmio(esr, ipa)
        elif ec == 0x18:
            self._sysreg_trap(esr)
        elif ec == 0x01:                              # wfi / wfe: the guest halted
            r[33] += 4
            self.halted = True
            self.stop = True
        else:
            raise GuestFault(f"guest exit EC={ec:#x} ESR={esr:#x} FAR={far:#x} IPA={ipa:#x} PC={r[33]:#x} LR={r[30]:#x}")

    def _is_mmio(self, ipa: int) -> bool:
        return any(b <= ipa < b + len(buf) for b, buf in self.mmio.items())

    def _mmio(self, esr: int, ipa: int) -> None:
        if not esr & (1 << 24):
            raise GuestFault(f"MMIO access without a syndrome at IPA {ipa:#x}, PC {self.regs[33]:#x}")
        size = 1 << ((esr >> 22) & 3)
        rt = (esr >> 16) & 31
        if esr & (1 << 6):
            value = 0 if rt == 31 else self.regs[rt] & ((1 << (8 * size)) - 1)
            self.mem_write(ipa, value.to_bytes(size, "little"))
            for kind, b, e, fn in self.mem_hooks:
                if kind == UC_HOOK_MEM_WRITE and b <= ipa <= e:
                    fn(self, UC_MEM_WRITE, ipa, size, value, None)
        else:
            for kind, b, e, fn in self.mem_hooks:
                if kind == UC_HOOK_MEM_READ and b <= ipa <= e:
                    fn(self, UC_MEM_READ, ipa, size, 0, None)
            value = int.from_bytes(self.mem_read(ipa, size), "little")
            if esr & (1 << 21) and value >> (8 * size - 1):
                value |= -1 << (8 * size)
            if rt != 31:
                self.regs[rt] = value & (0xFFFFFFFFFFFFFFFF if esr & (1 << 15) else 0xFFFFFFFF)
        self.regs[33] += 4

    def _sysreg_trap(self, esr: int) -> None:
        op0, op2, op1, crn, rt, crm, read = (esr >> 20) & 3, (esr >> 17) & 7, (esr >> 14) & 7, (esr >> 10) & 15, (esr >> 5) & 31, (esr >> 1) & 15, esr & 1
        if read and (op0, op1, crn, crm, op2) == (3, 3, 14, 0, 1):    # CNTPCT_EL0
            lib = ctypes.CDLL(None)
            lib.mach_absolute_time.restype = ctypes.c_uint64
            if rt != 31:
                self.regs[rt] = lib.mach_absolute_time()
        elif not read:
            pass                                      # writes to unimplemented debug/PMU registers
        else:
            raise GuestFault(f"system register read op0={op0} op1={op1} crn={crn} crm={crm} op2={op2} at PC {self.regs[33]:#x}")
        self.regs[33] += 4
