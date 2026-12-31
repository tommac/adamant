#!/usr/bin/env python3
"""A supervisor for images of the freestanding backend (bare/), for tests and for the tools that are such programs (program.py). It has what bare/rt.bfc asks for and nothing else:
messages, a log, time, random bytes, a disk with a cache that forgets, and traps. Each Arena is one run of an image; several can share a Disk.
BARE_CPU=hvf runs the image on this Mac's processor, at EL0 behind page tables (tools/hvf_cpu.py)."""
from __future__ import annotations

import os
import struct
import sys
from pathlib import Path

from unicorn import UC_ARCH_ARM64, UC_HOOK_INTR, UC_MODE_ARM, UC_PROT_ALL, UC_PROT_EXEC, UC_PROT_READ, UC_PROT_WRITE, Uc, UcError
from unicorn.arm64_const import UC_ARM64_REG_CPACR_EL1, UC_ARM64_REG_NZCV, UC_ARM64_REG_PC, UC_ARM64_REG_SP, UC_ARM64_REG_X0, UC_ARM64_REG_X16, UC_ARM64_REG_X27, UC_ARM64_REG_X29

ROOT = Path(__file__).resolve().parents[1]
CODE, ARENA = 0x4000_0000, 0x1_0000_0000
BLOCK = 4096
TRAPS = {1: "E_OVERFLOW", 2: "E_DIV_ZERO", 3: "E_PRECONDITION", 4: "E_POSTCONDITION", 5: "E_LOOP_INVARIANT", 6: "E_DEC_NEGATIVE", 7: "E_DEC_NOT_DECREASING",
         8: "E_TEST_ASSERT", 9: "E_STACK", 10: "E_HOLE_REACHED", 11: "E_HEAP_LIMIT", 12: "E_HEAP_LIMIT", 64: "E_TRAP"}


class Cut(Exception):
    """The power went out."""


class Disk:
    """What was flushed lasts. What was only written is there until the power goes."""

    def __init__(self, blocks: int = 16384, data: bytes = b""):
        self.data = bytearray(data or bytes(blocks * BLOCK))
        self.cache: dict[int, bytes] = {}
        self.steps, self.plan = 0, {}

    def step(self) -> str:
        self.steps += 1
        return self.plan.get(self.steps, "")

    def read(self, block: int, n: int) -> bytes:
        out = bytearray(self.data[block * BLOCK:block * BLOCK + n])
        for i in range((n + BLOCK - 1) // BLOCK):
            if block + i in self.cache:
                out[i * BLOCK:(i + 1) * BLOCK] = self.cache[block + i]
        return bytes(out[:n])

    def write(self, block: int, data: bytes) -> int:
        how = self.step()
        if how == "fail":
            return -5
        data += bytes(-len(data) % BLOCK)
        parts = [data[i:i + BLOCK] for i in range(0, len(data), BLOCK)]
        for i, p in enumerate(parts[:len(parts) // 2] if how == "cut" else parts):
            self.cache[block + i] = p
        if how == "cut":
            raise Cut
        return 0

    def flush(self) -> int:
        how = self.step()
        if how == "cut":
            raise Cut
        if how == "fail":
            return -5
        self.power(set(self.cache))
        return 0

    def power(self, kept=frozenset()) -> None:
        """The cache is gone, but for the blocks in `kept`, which the drive had already written."""
        for b in kept:
            if b in self.cache:
                self.data[b * BLOCK:(b + 1) * BLOCK] = self.cache[b]
        self.cache.clear()


class Stopped(Exception):
    pass


class Fault(Stopped):
    """The processor refused an instruction or an address."""


class Late(Stopped):
    """The time for one message is over."""


def kernel_code() -> bytes:
    """The kernel's checked code, which the program calls (tools/checked_code.py). It stands behind the image here."""
    path = ROOT / "target/bare/checked.bin"
    return path.read_bytes() if path.exists() else bytes(BLOCK)


def pages(data: bytes) -> int:
    return -(-len(data) // BLOCK) * BLOCK


class Soft:
    """The processor in software. Page rights are kept, exception levels and page tables aren't there."""

    def __init__(self, image: bytes, size: int, stack: int, top: int, checked: bytes):
        uc = self.uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        uc.mem_map(CODE, pages(image) + pages(checked), UC_PROT_READ | UC_PROT_EXEC)
        uc.mem_write(CODE, image)
        uc.mem_write(CODE + pages(image), checked)
        uc.mem_map(ARENA, size, UC_PROT_READ | UC_PROT_WRITE)
        uc.mem_map(top - stack, stack, UC_PROT_READ | UC_PROT_WRITE)
        uc.reg_write(UC_ARM64_REG_CPACR_EL1, 3 << 20)
        uc.hook_add(UC_HOOK_INTR, self.stop)
        self.pc, self.no = CODE, 0
        self.read, self.write = uc.mem_read, uc.mem_write

    def stop(self, uc: Uc, no: int, _user) -> None:
        self.no = no
        uc.emu_stop()

    def enter(self, x: tuple[int, ...], sp: int) -> None:
        for i in range(31):
            self.uc.reg_write(UC_ARM64_REG_X0 + i if i < 29 else UC_ARM64_REG_X29 + i - 29, x[i] if i < len(x) else 0)
        self.uc.reg_write(UC_ARM64_REG_SP, sp)
        self.pc = CODE

    def run(self, ms: int) -> tuple[int, list[int]]:
        """Up to the next call: its number and operands"""
        self.no = 0
        try:
            self.uc.emu_start(self.pc, 0, timeout=ms * 1000)
        except UcError as e:
            raise Fault(f"{e} at {self.uc.reg_read(UC_ARM64_REG_PC) - CODE:#x}") from e
        self.pc = self.uc.reg_read(UC_ARM64_REG_PC)
        if self.no == 0:
            raise Late
        if self.no != 2:
            raise Fault(f"exception {self.no} at {self.pc - CODE:#x}")
        return self.uc.reg_read(UC_ARM64_REG_X16), [self.uc.reg_read(UC_ARM64_REG_X0 + i) for i in range(4)]

    def frame(self) -> int:
        return self.uc.reg_read(UC_ARM64_REG_X29)

    def heap(self) -> int:
        return self.uc.reg_read(UC_ARM64_REG_X27)

    def result(self, v: int) -> None:
        self.uc.reg_write(UC_ARM64_REG_X0, v & 0xFFFFFFFFFFFFFFFF)
        self.uc.reg_write(UC_ARM64_REG_NZCV, 0)

    def close(self) -> None:
        pass


class Hard:
    """This Mac's processor. The image runs at EL0 with its code read-only, its data never executable and nothing mapped around the arena and the stack; the only
    code at EL1 is a table of vectors that hands every exception to this program."""

    STUB = 0x3000_0000

    def __init__(self, image: bytes, size: int, stack: int, top: int, checked: bytes):
        sys.path.insert(0, str(ROOT / "tools"))
        from hvf_cpu import HvfCpu
        if size % (2 << 20) or stack % (2 << 20):
            raise ValueError("sizes are multiples of 2 MiB here")
        cpu = self.cpu = HvfCpu(1)
        cpu.mem_map(self.STUB, 0x10000)
        whole = pages(image) + pages(checked)
        cpu.mem_map(CODE, (whole + 0x3FFF) & -0x4000)
        cpu.mem_map(ARENA, size)
        cpu.mem_map(top - stack, stack)
        tables: list[bytearray] = [bytearray(4096)]
        at = lambda i: self.STUB + 0x1000 + i * 4096  # noqa: E731

        def entry(table: int, i: int, v: int | None = None) -> int:
            """The table that entry i of `table` leads to; with v the entry is v."""
            old = struct.unpack_from("<Q", tables[table], i * 8)[0]
            if v is None and not old:
                tables.append(bytearray(4096))
                v = at(len(tables) - 1) | 3
            if v is not None:
                struct.pack_into("<Q", tables[table], i * 8, v)
                old = v
            return ((old & 0xFFFFFFFFF000) - at(0)) // 4096
        shared, xn, pxn = 3 << 8 | 1 << 10, 1 << 54, 1 << 53
        for a in range(CODE, CODE + whole, 4096):                       # read-only to all, EL0 may execute
            entry(entry(entry(0, a >> 30), a >> 21 & 511), a >> 12 & 511, a | 3 | shared | 3 << 6 | pxn)
        for lo, n in ((ARENA, size), (top - stack, stack)):
            for a in range(lo, lo + n, 2 << 20):
                entry(entry(0, a >> 30), a >> 21 & 511, a | 1 | shared | 1 << 6 | xn | pxn)
        entry(entry(entry(0, self.STUB >> 30), self.STUB >> 21 & 511), self.STUB >> 12 & 511, self.STUB | 3 | shared | 2 << 6 | xn)
        cpu.sysreg_init = {"MAIR_EL1": 0xFF, "TCR_EL1": 25 | 1 << 8 | 1 << 10 | 3 << 12 | 1 << 23 | 2 << 32, "TTBR0_EL1": at(0), "CPACR_EL1": 3 << 20,
                           "VBAR_EL1": self.STUB, "SCTLR_EL1": 0x30D0180D | 1 << 19 | 1 << 4}
        cpu.mem_write(self.STUB, b"".join(struct.pack("<II", 0xD4000002, 0xD69F03E0).ljust(128, b"\0") for _ in range(16)))    # hvc #0; eret
        cpu.mem_write(at(0), b"".join(tables))
        cpu.mem_write(CODE, image)
        cpu.mem_write(CODE + pages(image), checked)
        cpu.hook_add(UC_HOOK_INTR, lambda c, _no, _user: c.emu_stop())
        self.read, self.write = cpu.mem_read, cpu.mem_write

    def enter(self, x: tuple[int, ...], sp: int) -> None:
        self.cpu.regs[:31] = list(x) + [0] * (31 - len(x))
        self.cpu.regs[32], self.cpu.regs[33], self.cpu.regs[34] = sp, self.STUB + 4, 0x3C5
        self.cpu.set_sysreg("ELR_EL1", CODE)
        self.cpu.set_sysreg("SPSR_EL1", 0)

    def run(self, ms: int) -> tuple[int, list[int]]:
        self.cpu.emu_start(self.cpu.regs[33], 0, timeout=ms * 1000)
        if self.cpu.last_exit["kind"] == 2:
            raise Late
        esr = self.cpu.sysreg("ESR_EL1")
        if esr >> 26 != 0x15:
            raise Fault(f"exception {esr >> 26:#x} at {self.cpu.sysreg('ELR_EL1') - CODE:#x}, address {self.cpu.sysreg('FAR_EL1'):#x}")
        return self.cpu.regs[16], self.cpu.regs[:4]

    def frame(self) -> int:
        return self.cpu.regs[29]

    def heap(self) -> int:
        return self.cpu.regs[27]

    def result(self, v: int) -> None:
        self.cpu.regs[0] = v & 0xFFFFFFFFFFFFFFFF
        self.cpu.set_sysreg("SPSR_EL1", 0)

    def close(self) -> None:
        self.cpu.close()


class Arena:
    def __init__(self, image: bytes, disk: Disk, size: int = 256 << 20, stack: int = 8 << 20, clock=None, env: dict[str, str] | None = None, ms: int = 0, checked: bytes | None = None):
        self.image, self.disk, self.size, self.stack, self.ms = image, disk, size, stack, ms
        self.clock = clock or (lambda: 1_800_000_000_000)
        self.env = {"HOME": "/m", **(env or {})}
        self.log: list[str] = []
        self.again = False
        self.traps: list[tuple[int, int]] = []
        self.where: list[str] = []
        self.lost = self.calls = 0
        self.inbox: bytes | None = None
        self.answer: bytes | None = None
        self.top = ARENA + size + (16 << 20) + stack
        self.cpu = (Hard if os.environ.get("BARE_CPU") == "hvf" else Soft)(image, size, stack, self.top, kernel_code() if checked is None else checked)
        self.enter(0)

    def enter(self, why: int) -> None:
        self.waits = False
        self.cpu.enter((ARENA, self.size, self.stack, why, CODE + pages(self.image)), self.top)

    def frames(self) -> list[str]:
        """Who called whom when the last trap came, as offsets in the image, or as names when `native --names` has written IMAGE.names."""
        fp, out = self.cpu.frame(), []
        while len(out) < 24 and self.top - self.stack <= fp < self.top - 16:
            fp, back = struct.unpack("<QQ", self.cpu.read(fp, 16))
            out.append(f"{back - CODE:#x}")
        return out

    def inside(self, a: int, n: int) -> bool:
        return 0 <= n <= self.size and ARENA <= a and a + n <= ARENA + self.size

    def shown(self, a: int, n: int) -> bool:
        """May be read: the image's constants too"""
        return self.inside(a, n) or 0 <= n and CODE <= a and a + n <= CODE + len(self.image)

    def call(self, op: int, a: list[int]) -> int | None:
        cpu = self.cpu
        if op == 1:
            if self.answer is not None or self.inbox is None:
                return None
            return len(self.inbox)
        if op in (2, 6) and not self.inside(a[0], a[1]) or op in (3, 4) and not self.shown(a[0], a[1]):
            return -14
        if op == 2:
            cpu.write(a[0], self.inbox[:a[1]])
            return 0
        if op == 3:
            self.answer = bytes(cpu.read(a[0], a[1]))
            return 0
        if op == 4:
            self.log.append(bytes(cpu.read(a[0], min(a[1], 4096))).decode("utf-8", "replace"))
            return 0
        if op == 5:
            return self.clock()
        if op == 6:
            cpu.write(a[0], os.urandom(a[1]))
            return 0
        if op in (7, 8, 17):
            if not (self.inside if op == 7 else self.shown)(a[1], a[2]) or a[0] * BLOCK + a[2] > len(self.disk.data):
                return -14
            if op == 7:
                cpu.write(a[1], self.disk.read(a[0], a[2]))
                return 0
            if op == 17:
                return 0 if self.disk.read(a[0], a[2])[:a[2]] == bytes(cpu.read(a[1], a[2])) else -5
            return self.disk.write(a[0], bytes(cpu.read(a[1], a[2])))
        if op == 9:
            return self.disk.flush()
        if op == 10:
            self.traps.append((a[0], a[1]))
            self.where = self.frames()
            self.enter(a[0])
            self.again = True
            return 0
        if op == 11:
            self.lost += 1
            self.answer = b""
            self.enter(0)
            self.again = True
            return 0
        if op == 12:
            self.answer = b""
            return 0
        if op == 13:
            return len(self.disk.data) // BLOCK
        if op == 15:
            if not self.shown(a[0], a[1]) or not self.inside(a[2], a[3]):
                return -14
            v = self.env.get(bytes(cpu.read(a[0], a[1])).decode())
            if v is None or len(v.encode()) > a[3]:
                return -2
            cpu.write(a[2], v.encode())
            return len(v.encode())
        if op == 19:                            # a machine that has no memory for jobs: nothing starts, and there is nothing to tell
            return -16
        if op == 20:
            if a[1] != 448 or not self.inside(a[0], 448):
                return -14
            cpu.write(a[0], bytes(448))
            return 0
        raise Stopped(f"call {op} {a[:3]}")

    def ask(self, message: bytes) -> bytes:
        """The answer; empty when there is none, also after a trap. When it takes longer than allowed or the processor reports a fault, the run is over: what was
        flushed is what the next one starts from."""
        self.inbox, self.answer = message, None
        if self.waits:
            self.cpu.result(len(message))
            self.waits = False
        while True:
            self.again = False
            op, a = self.cpu.run(self.ms)
            self.calls += 1
            r = self.call(op, a)
            if r is None:
                self.waits = True
                return self.answer
            if not self.again:       # else entered anew: the registers are those of a start
                self.cpu.result(r)

    def number(self, at: int) -> int:
        return struct.unpack("<q", self.cpu.read(ARENA + at, 8))[0]


if __name__ == "__main__":
    m = Arena(Path(sys.argv[1]).read_bytes(), Disk())
    for line in sys.argv[2:]:
        print(m.ask(line.encode()).decode()[:1500])
    print({"traps": m.traps, "log": m.log, "alive": m.number(232), "collections": m.number(240)})
