"""Unicorn backend for tools/sim.py with the privileged architecture the image depends on.

Unicorn runs the code; this file owns the system registers and what follows from them. Setting SCTLR_EL1.M applies the
image's own page tables to Unicorn's memory map, for EL1 and separately for EL0. Faults, SVC and software step enter the
image's vectors with ESR, FAR, ELR and SPSR set as the architecture says. EL0 runs in a second Unicorn instance that
holds nothing but the pages EL0 may touch.

Not modelled: EL2, caches, memory types and their aliases. The HVF backend and hardware cover those.
"""
from __future__ import annotations

import ctypes
import mmap
import struct

from unicorn import (
    UC_ARCH_ARM64, UC_HOOK_CODE, UC_HOOK_INSN, UC_HOOK_INTR, UC_HOOK_MEM_INVALID, UC_MEM_FETCH_PROT, UC_MEM_FETCH_UNMAPPED,
    UC_MEM_READ_PROT, UC_MEM_READ_UNMAPPED, UC_MODE_ARM, UC_PROT_ALL, UC_PROT_EXEC, UC_PROT_NONE, UC_PROT_READ, UC_PROT_WRITE,
    Uc, UcError,
)
from unicorn.arm64_const import (
    UC_ARM64_INS_MRS, UC_ARM64_INS_MSR, UC_ARM64_REG_CP_REG, UC_ARM64_REG_LR, UC_ARM64_REG_NZCV, UC_ARM64_REG_PC,
    UC_ARM64_REG_PSTATE, UC_ARM64_REG_SP, UC_ARM64_REG_X0, UC_ARM64_REG_X29,
)

ADDR = 0x0000FFFFFFFFF000
ERET = 0xD69F03E0
SHADOW = {                                      # (op0, op1, crn, crm, op2)
    (3, 0, 1, 0, 0): "SCTLR_EL1", (3, 0, 1, 0, 2): "CPACR_EL1", (3, 0, 2, 0, 0): "TTBR0_EL1", (3, 0, 2, 0, 1): "TTBR1_EL1",
    (3, 0, 2, 0, 2): "TCR_EL1", (3, 0, 4, 0, 0): "SPSR_EL1", (3, 0, 4, 0, 1): "ELR_EL1", (3, 0, 4, 1, 0): "SP_EL0",
    (3, 0, 5, 2, 0): "ESR_EL1", (3, 0, 6, 0, 0): "FAR_EL1", (3, 0, 10, 2, 0): "MAIR_EL1", (3, 0, 12, 0, 0): "VBAR_EL1",
    (2, 0, 0, 2, 2): "MDSCR_EL1", (3, 0, 13, 0, 4): "TPIDR_EL1",
}
XREGS = [UC_ARM64_REG_X0 + i for i in range(29)] + [UC_ARM64_REG_X29, UC_ARM64_REG_LR]
SPSR_SS = 1 << 21
# Unicorn counts instructions with a call for each one, which makes it many times slower. Where a count only has to stop something that would never end,
# time does it: a run of more than COUNTED instructions gets a microsecond for every ten, and the program at EL0 gets EL0_US without a word to the kernel.
COUNTED, EL0_US = 50_000_000, 900_000_000


def walk_tables(mem_read, root: int) -> dict[int, int]:
    """Every page descriptor reachable from a level-0 table, by virtual page address."""
    out: dict[int, int] = {}

    def table(base: int, va: int, shift: int) -> None:
        for i, (d,) in enumerate(struct.iter_unpack("<Q", bytes(mem_read(base, 4096)))):
            if d & 1:
                at = va | i << shift
                if shift == 12:
                    out[at] = d
                elif d & 2:
                    table(d & ADDR, at, shift - 9)
                elif shift == 21:                               # 512 pages in one descriptor, whose bit 1 is clear
                    out.update((at + k, d + k | 2) for k in range(0, 1 << 21, 4096))
                else:
                    raise RuntimeError(f"block descriptor {d:#x} for {at:#x}")

    table(root & ADDR, 0, 39)
    return out


def page_permissions(d: int, wxn: bool) -> tuple[int, int]:
    """(EL1, EL0) permissions of a page descriptor."""
    if d & 3 != 3 or not d & 1 << 10:
        return UC_PROT_NONE, UC_PROT_NONE                       # reserved, or access flag clear: faults
    user, ro, pxn, uxn = d >> 6 & 1, d >> 7 & 1, d >> 53 & 1, d >> 54 & 1
    rw = UC_PROT_READ | (0 if ro else UC_PROT_WRITE)
    el1 = rw | (UC_PROT_EXEC if not pxn and not (wxn and not ro) and not (user and not ro) else 0)
    el0 = (rw if user else 0) | (UC_PROT_EXEC if not uxn and not (wxn and not ro) else 0)
    return el1, el0


class UnicornCpu:
    backend = "unicorn"

    def __init__(self) -> None:
        self.uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        self.ram: list[tuple[int, int, mmap.mmap, int]] = []     # base, size, buffer, host address
        self.regs: dict[str, int] = {n: 0 for n in SHADOW.values()}
        self.el0: Uc | None = None
        self.pages: dict[int, tuple[int, int]] = {}             # page -> (EL1, EL0) permissions while the MMU is on
        self.level = 1
        self.halted = False
        self.event: tuple | None = None
        self.el0_event: tuple | None = None
        self.uc.hook_add(UC_HOOK_INSN, self._mrs, None, 1, 0, UC_ARM64_INS_MRS)
        self.uc.hook_add(UC_HOOK_INSN, self._msr, None, 1, 0, UC_ARM64_INS_MSR)
        self.uc.hook_add(UC_HOOK_MEM_INVALID, self._el1_fault)

    # --- memory and registers: Unicorn's own interface
    def mem_map(self, base: int, size: int) -> None:
        buf = mmap.mmap(-1, size)
        host = ctypes.addressof(ctypes.c_char.from_buffer(buf))
        self.ram.append((base, size, buf, host))
        self.uc.mem_map_ptr(base, size, UC_PROT_ALL, host)

    def mmio_map(self, base: int, size: int) -> None:
        self.mem_map(base, size)

    def mem_read(self, addr: int, size: int) -> bytearray:
        for base, n, buf, _ in self.ram:                        # what the host sees does not depend on the page tables
            if base <= addr and addr + size <= base + n:
                return bytearray(buf[addr - base : addr - base + size])
        raise UcError(6)

    def mem_write(self, addr: int, data: bytes) -> None:
        self.uc.mem_write(addr, bytes(data))

    def reg_read(self, reg: int):
        return self.uc.reg_read(reg)

    def reg_write(self, reg: int, value: int) -> None:
        self.uc.reg_write(reg, value)

    def hook_add(self, *a, **k):
        return self.uc.hook_add(*a, **k)

    def emu_stop(self) -> None:
        self.uc.emu_stop()

    def sysreg(self, name: str) -> int:
        return self.regs[name]

    def set_sysreg(self, name: str, value: int) -> None:
        self.regs[name] = value

    def watch(self, erets: list[int], halts: list[int]) -> None:
        """The instructions that end a run of plain EL1 code."""
        for a in erets:
            self.uc.hook_add(UC_HOOK_CODE, self._stop_with, ("eret",), a, a)
        for a in halts:
            self.uc.hook_add(UC_HOOK_CODE, self._stop_with, ("halt",), a, a)

    # --- system registers
    def _stop_with(self, uc, addr, size, event) -> None:
        self.event = event
        uc.emu_stop()

    def _mrs(self, uc, reg, cp, _) -> bool:
        key = (cp.op0, cp.op1, cp.crn, cp.crm, cp.op2)
        if key == (3, 0, 4, 2, 2):                              # CurrentEL
            uc.reg_write(reg, 1 << 2)
            return True
        name = SHADOW.get(key)
        if name is None:
            return False
        uc.reg_write(reg, self.regs[name])
        return True

    def _msr(self, uc, reg, cp, _) -> bool:
        name = SHADOW.get((cp.op0, cp.op1, cp.crn, cp.crm, cp.op2))
        if name is None:
            return False
        old, self.regs[name] = self.regs[name], cp.val
        if name == "SCTLR_EL1" and cp.val & 1 and self.regs["TTBR0_EL1"] & ADDR and not old & 1:
            self.event = ("mmu",)
            uc.emu_stop()
        return True

    # --- translation
    def _enable_mmu(self) -> None:
        wxn = bool(self.regs["SCTLR_EL1"] >> 19 & 1)
        self.pages = {}
        for va, d in walk_tables(self.mem_read, self.regs["TTBR0_EL1"]).items():
            if va != d & ADDR:
                raise RuntimeError(f"not an identity mapping: {va:#x} -> {d & ADDR:#x}")
            self.pages[va] = page_permissions(d, wxn)
        for base, size, _, _ in self.ram:
            start, prot = base, self.pages.get(base, (0, 0))[0]
            for va in range(base + 4096, base + size + 4096, 4096):
                p = self.pages.get(va, (0, 0))[0] if va < base + size else None
                if p != prot:
                    self.uc.mem_protect(start, va - start, prot)
                    start, prot = va, p
        self.el0 = None

    def _make_el0(self) -> Uc:
        uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        for base, size, _, host in self.ram:                    # as few pieces as there are: Unicorn takes longer for each the more it has
            start, prot = base, self.pages.get(base, (0, 0))[1]
            for va in range(base + 4096, base + size + 4096, 4096):
                p = self.pages.get(va, (0, 0))[1] if va < base + size else None
                if p != prot:
                    if prot:
                        uc.mem_map_ptr(start, va - start, prot, host + start - base)
                    start, prot = va, p
        uc.reg_write(UC_ARM64_REG_CP_REG, (1, 0, 3, 0, 2, self.regs["CPACR_EL1"]))
        uc.reg_write(UC_ARM64_REG_PSTATE, 0x3C0)
        uc.hook_add(UC_HOOK_INTR, self._el0_intr)
        uc.hook_add(UC_HOOK_MEM_INVALID, self._el0_fault)
        return uc

    # --- exceptions
    @staticmethod
    def _abort(access: int, from_el0: bool, present: bool) -> int:
        fetch = access in (UC_MEM_FETCH_PROT, UC_MEM_FETCH_UNMAPPED)
        ec = (0x20 if fetch else 0x24) | (0 if from_el0 else 1)
        write = not fetch and access not in (UC_MEM_READ_PROT, UC_MEM_READ_UNMAPPED)
        return ec << 26 | 1 << 25 | write << 6 | (0x0F if present else 0x07)

    def _el1_fault(self, uc, access, addr, size, value, _) -> bool:
        self.event = ("fault", self._abort(access, False, addr & ~0xFFF in self.pages), addr)
        return False

    def _el0_fault(self, uc, access, addr, size, value, _) -> bool:
        self.el0_event = (self._abort(access, True, addr & ~0xFFF in self.pages), addr)
        return False

    def _el0_intr(self, uc, intno, _) -> None:
        self.el0_event = (intno, None)
        uc.emu_stop()

    def _enter_vector(self, offset: int, esr: int, elr: int, spsr: int, far: int | None = None) -> int:
        self.regs.update(ESR_EL1=esr, ELR_EL1=elr, SPSR_EL1=spsr)
        if far is not None:
            self.regs["FAR_EL1"] = far
        self.level = 1
        return self.regs["VBAR_EL1"] + offset

    def _el0_trap(self, insn: int) -> int | None:
        """ESR of an instruction EL0 may not execute. Unicorn itself runs these: its user mode checks memory only."""
        if insn & 0xFFC00000 == 0xD5000000 and insn >> 16 & 7 < 3:
            return 1 << 25                                      # system register or instruction of EL1: undefined
        fp = insn >> 25 & 7 == 7 or (insn >> 25 & 5 == 4 and insn >> 26 & 1)
        if fp and self.regs["CPACR_EL1"] >> 20 & 3 != 3:
            return 0x07 << 26 | 1 << 25                         # floating point is trapped
        return None

    def _run_el0(self, pc: int) -> int:
        """From an ERET to EL0 to the exception that ends it. Returns the vector to continue at."""
        self.el0 = self.el0 or self._make_el0()
        uc, spsr = self.el0, self.regs["SPSR_EL1"]
        stepping = self.regs["MDSCR_EL1"] & 1
        for r in XREGS:
            uc.reg_write(r, self.uc.reg_read(r))
        uc.reg_write(UC_ARM64_REG_SP, self.regs["SP_EL0"])
        uc.reg_write(UC_ARM64_REG_NZCV, spsr & 0xF0000000)
        self.el0_event, esr, far = None, 0, None
        if stepping and not spsr & SPSR_SS:
            self.el0_event = (0x32 << 26 | 1 << 25 | 0x22, None)
        elif self.pages.get(pc & ~0xFFF, (0, 0))[1] & UC_PROT_EXEC and (trap := self._el0_trap(struct.unpack("<I", self.mem_read(pc, 4))[0])):
            self.el0_event = (trap, None)
        else:
            try:
                uc.emu_start(pc, 1 << 63, 0 if stepping else EL0_US, 1 if stepping else 0)
            except UcError:
                if self.el0_event is None:
                    raise
            pc = uc.reg_read(UC_ARM64_REG_PC)
        if self.el0_event is None:
            if not stepping:
                raise RuntimeError("EL0 code runs without a limit")
            esr = 0x32 << 26 | 1 << 25 | 0x22                   # software step
        elif self.el0_event[0] >= 1 << 25:
            esr, far = self.el0_event
        else:
            at = pc - 4 if self.el0_event[0] == 2 else pc
            insn = struct.unpack("<I", self.mem_read(at, 4))[0]
            if insn & 0xFFE0001F == 0xD4000001:
                esr, pc = 0x15 << 26 | 1 << 25 | insn >> 5 & 0xFFFF, at + 4
            else:
                esr = 1 << 25                                   # undefined at EL0
        for r in XREGS:
            self.uc.reg_write(r, uc.reg_read(r))
        self.regs["SP_EL0"] = uc.reg_read(UC_ARM64_REG_SP)
        flags = uc.reg_read(UC_ARM64_REG_NZCV) & 0xF0000000
        return self._enter_vector(0x400, esr, pc, flags | spsr & 0x3C0, far)

    def emu_start(self, begin: int, until: int, timeout: int = 0, count: int = 0) -> None:
        pc = begin
        if count > COUNTED:
            timeout, count = max(timeout, count // 10), 0
        while not self.halted:
            self.event = None
            try:
                self.uc.emu_start(pc, until, timeout, count)
            except UcError:
                if self.event is None or self.event[0] != "fault" or not self.regs["VBAR_EL1"]:
                    raise
            if self.event is None:
                return
            kind = self.event[0]
            if kind == "mmu":
                pc = self.uc.reg_read(UC_ARM64_REG_PC)
                if struct.unpack("<I", self.mem_read(pc, 4))[0] & 0xFFFFFFE0 == 0xD5181000:
                    pc += 4                                     # stopped on the MSR itself
                self._enable_mmu()
            elif kind == "fault":
                pc = self._enter_vector(0x200, self.event[1], self.uc.reg_read(UC_ARM64_REG_PC), 0x3C5, self.event[2])
            elif kind == "eret":
                if self.regs["SPSR_EL1"] & 0x1F:
                    raise RuntimeError(f"ERET to mode {self.regs['SPSR_EL1'] & 0x1F:#x}")
                self.level = 0
                pc = self._run_el0(self.regs["ELR_EL1"])
            else:
                self.halted = True
