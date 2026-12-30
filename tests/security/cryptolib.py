"""Direct calls into the image's assembly, without booting it, and reference implementations to compare with.

`Bare` maps the EFI image and an empty workspace in Unicorn and calls one symbol at a time with x20 = 0, the way
uefi_collect_entropy runs before ExitBootServices. Buffers are allocated with canaries on both sides.
"""
from __future__ import annotations

import hashlib
import struct
import uuid

from harness import EFI_LOAD_BASE, EQU, WS_ALLOC_BASE, WS_ALLOC_SIZE, check, image
from refcrypto import (  # noqa: E402,F401  whoever imports this module finds them here too
    OID_BC, OID_CN, OID_EC, OID_ECDSA256, OID_EKU, OID_EXT_REQ, OID_KU, OID_P256, OID_SAN, P25519, P256_G, P256_N, P256_P, SAN, _ED_B, _ED_D, _ED_L, _ed_enc, _ed_mul, _rotl, _xstep,
    aead_open, aead_seal, chacha20, chacha20_block, csr_info, der_rs, der_sig, ed25519_sign, expand_label, ext, hmac256, leaf, p256_add, p256_mul,
    p256_pub, p256_verify, poly1305, rfc6979, seq, signed, spki, tlv, x25519, x501,
)
from unicorn import UC_ARCH_ARM64, UC_HOOK_BLOCK, UC_HOOK_CODE, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MODE_ARM, Uc
from unicorn.arm64_const import (
    UC_ARM64_REG_LR, UC_ARM64_REG_NZCV, UC_ARM64_REG_PC, UC_ARM64_REG_SP, UC_ARM64_REG_X0, UC_ARM64_REG_X1, UC_ARM64_REG_X2,
    UC_ARM64_REG_X19, UC_ARM64_REG_X20, UC_ARM64_REG_X21, UC_ARM64_REG_X29,
)

HEAP, HEAP_SIZE = 0x60000000, 0x01000000
STOP = 0x5FFF0000
ABOVE = 0x2000                      # stack above the called function, as its callers would use it
CALLER = b"\xc3" * ABOVE
MASK64 = (1 << 64) - 1
MRS_ISAR0, MRS_RNDR, MRS_RNDRRS = 0xD5380600, 0xD53B2400, 0xD53B2420


class Buf:
    """Guest bytes with a canary on each side; `check()` proves nothing outside was written."""

    def __init__(self, bare: "Bare", size: int, data: bytes = b"", align: int = 16):
        self.bare, self.size, self.pad = bare, size, 64
        bare.brk = (bare.brk + self.pad + align - 1) & -align
        self.addr = bare.brk
        bare.brk += size + self.pad
        check(bare.brk < HEAP + HEAP_SIZE, "test heap exhausted")
        self.canary = hashlib.sha256(struct.pack("<Q", self.addr)).digest() * 2
        bare.uc.mem_write(self.addr - self.pad, self.canary)
        bare.uc.mem_write(self.addr, data.ljust(size, b"\xee") if data else b"\xee" * size)
        bare.uc.mem_write(self.addr + size, self.canary)

    def get(self, n: int | None = None) -> bytes:
        return bytes(self.bare.uc.mem_read(self.addr, self.size if n is None else n))

    def put(self, data: bytes) -> None:
        self.bare.uc.mem_write(self.addr, data)

    def intact(self) -> None:
        lo = bytes(self.bare.uc.mem_read(self.addr - self.pad, self.pad))
        hi = bytes(self.bare.uc.mem_read(self.addr + self.size, self.pad))
        check(lo == self.canary, f"wrote below a {self.size}-byte buffer")
        check(hi == self.canary, f"wrote past a {self.size}-byte buffer")


class Halted(Exception):
    pass


class Bare:
    def __init__(self, seed: bytes | None = b"\x5a" * 32, rndr=None):
        self.efi, self.syms = image()
        uc = self.uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        self.text = (len(self.efi) + 0xFFFF) & ~0xFFFF
        uc.mem_map(EFI_LOAD_BASE, self.text)
        uc.mem_write(EFI_LOAD_BASE, self.efi)
        uc.mem_map(WS_ALLOC_BASE, WS_ALLOC_SIZE)
        uc.mem_map(HEAP, HEAP_SIZE)
        uc.mem_map(STOP, 0x1000)
        self.brk = HEAP + 0x1000
        self.state = WS_ALLOC_BASE + EQU["WS_STATE_OFF"]
        uc.mem_write(self.state + EQU["ST_WS_BASE"], struct.pack("<Q", WS_ALLOC_BASE))
        self.sp = WS_ALLOC_BASE + EQU["WS_STACK_TOP"] - ABOVE
        self.rndr = rndr
        self._model_rndr()
        if seed is not None:
            self.seed(seed)

    # --- the random-number instructions, as an implementation with or without FEAT_RNG shows them
    def _model_rndr(self) -> None:
        sites = {}
        end = min(len(self.efi) & ~3, self.syms.get("ops_begin", len(self.efi)))
        for off in range(0x1000, end, 4):
            word = struct.unpack_from("<I", self.efi, off)[0]
            if word & ~31 in (MRS_ISAR0, MRS_RNDR, MRS_RNDRRS):
                sites[EFI_LOAD_BASE + off] = word

        def hook(uc, addr, size, _):
            word = sites[addr]
            rd = word & 31
            if word & ~31 == MRS_ISAR0:
                value = 0 if self.rndr is None else 1 << 60
            else:
                check(self.rndr is not None, "RNDR executed on a CPU without FEAT_RNG")
                got = self.rndr()
                value = 0 if got is None else got
                uc.reg_write(UC_ARM64_REG_NZCV, 0x40000000 if got is None else 0)
            if rd != 31:
                uc.reg_write(self.xreg(rd), value)
            uc.reg_write(UC_ARM64_REG_PC, addr + 4)

        for addr in sites:
            self.uc.hook_add(UC_HOOK_CODE, hook, begin=addr, end=addr)

    @staticmethod
    def xreg(n: int) -> int:
        return UC_ARM64_REG_X29 if n == 29 else UC_ARM64_REG_LR if n == 30 else UC_ARM64_REG_X0 + n

    def seed(self, key: bytes) -> None:
        self.poke("ST_DRBG_KEY", key)
        self.poke("ST_DRBG_READY", struct.pack("<I", 1))

    def poke(self, name: str, data: bytes, off: int = 0) -> None:
        self.uc.mem_write(self.state + EQU[name] + off, data)

    def peek(self, name: str, n: int, off: int = 0) -> bytes:
        return bytes(self.uc.mem_read(self.state + EQU[name] + off, n))

    def buf(self, size: int, data: bytes = b"", align: int = 16) -> Buf:
        return Buf(self, size, data, align)

    def data(self, data: bytes, align: int = 1) -> int:
        """A read-only argument; its canaries are checked by nobody."""
        return Buf(self, len(data), data, align).addr if data else self.brk

    def firmware(self, rng) -> dict[int, int]:
        """x23 and x24 for uefi_collect_entropy. rng(n) gives n bytes or an EFI status; rng None = no RNG protocol.
        Console text ends up in self.console."""
        self.console = ""
        table = HEAP + HEAP_SIZE - 0x1000
        system, boot, conout, proto = (table + i * 0x400 for i in range(4))
        locate, get_rng, output = STOP + 0x100, STOP + 0x200, STOP + 0x300
        for at, value in ((system + 0x40, conout), (conout + 8, output), (boot + 0x140, locate), (proto + 8, get_rng)):
            self.uc.mem_write(at, struct.pack("<Q", value))
        x = lambda n: self.uc.reg_read(self.xreg(n))

        def trap(uc, addr, size, _):
            status = 0
            if addr == locate:
                guid = bytes(uc.mem_read(x(0), 16))
                check(guid == uuid.UUID("3152bca5-eade-433d-862e-c01cdc291f44").bytes_le, "asked for another protocol")
                if rng is None:
                    status = 0x8000_0000_0000_000E
                else:
                    uc.mem_write(x(2), struct.pack("<Q", proto))
            elif addr == get_rng:
                check(x(0) == proto and x(1) == 0, "GetRNG arguments")
                got = rng(x(2))
                if isinstance(got, int):
                    status = got
                else:
                    uc.mem_write(x(3), got)
            else:
                at = x(1)
                while (c := struct.unpack("<H", uc.mem_read(at, 2))[0]):
                    self.console += chr(c)
                    at += 2
            for i in range(1, 19):  # firmware keeps none of these
                uc.reg_write(self.xreg(i), 0xF1F1F1F1F1F1F1F1)
            uc.reg_write(UC_ARM64_REG_X0, status)

        for addr in (locate, get_rng, output):
            self.uc.mem_write(addr, struct.pack("<I", 0xD65F03C0))
            self.uc.hook_add(UC_HOOK_CODE, trap, begin=addr, end=addr)
        return {23: system, 24: boot}

    def written(self, name: str, *args: int) -> list[tuple[int, int]]:
        """Merged address ranges written during one call."""
        pages: set[int] = set()

        def mem(uc, access, addr, size, value, _):
            pages.update((addr >> 4, addr + size - 1 >> 4))

        x = self.uc.hook_add(UC_HOOK_MEM_WRITE, mem)
        self.uc.ctl_flush_tb()  # code translated without the hooks would run without them
        try:
            self.call(name, *args)
        finally:
            self.uc.hook_del(x)
        out: list[tuple[int, int]] = []
        for p in sorted(pages):
            if out and out[-1][1] == p << 4:
                out[-1] = (out[-1][0], p + 1 << 4)
            else:
                out.append((p << 4, p + 1 << 4))
        return out

    def reset(self) -> None:
        self.brk = HEAP + 0x1000

    def call(self, name: str, *args: int, limit: int = 400_000_000, regs: dict[int, int] | None = None) -> int:
        """x0 after calling `name`. Every callee-saved register starts as a known value and must come back unchanged."""
        uc = self.uc
        want = {i: 0xDEAD0000_00000000 | i for i in range(31)}
        want.update(regs or {})
        for i in range(31):
            uc.reg_write(self.xreg(i), want[i])
        for i, a in enumerate(args):
            uc.reg_write(self.xreg(i), a & MASK64)
        uc.reg_write(UC_ARM64_REG_X19, self.state)
        uc.reg_write(UC_ARM64_REG_X20, 0)
        uc.reg_write(UC_ARM64_REG_X21, 0x1234)
        uc.reg_write(UC_ARM64_REG_SP, self.sp)
        uc.mem_write(self.sp, CALLER)
        uc.reg_write(UC_ARM64_REG_LR, STOP)
        uc.emu_start(EFI_LOAD_BASE + self.syms[name], STOP, count=limit)
        if uc.reg_read(UC_ARM64_REG_PC) != STOP:
            raise Halted(f"{name} did not return")
        check(uc.reg_read(UC_ARM64_REG_SP) == self.sp, f"{name} unbalanced the stack")
        check(bytes(uc.mem_read(self.sp, ABOVE)) == CALLER, f"{name} wrote into its caller's frame")
        for i in (22, 23, 24, 25, 26, 27, 28):
            check(uc.reg_read(self.xreg(i)) == want[i], f"{name} clobbered x{i}")
        check(uc.reg_read(UC_ARM64_REG_X21) == 0x1234 and uc.reg_read(UC_ARM64_REG_X20) == 0, f"{name} changed an executive register")
        return uc.reg_read(UC_ARM64_REG_X0)

    def w1(self) -> int:
        return self.uc.reg_read(UC_ARM64_REG_X1) & 0xFFFFFFFF

    def trace(self, name: str, *args: int) -> tuple[str, int, int]:
        """Digest of every executed block address and every data address and size, in order."""
        h = hashlib.sha256()
        n = [0, 0]
        out = bytearray()

        def flush():
            h.update(out)
            out.clear()

        def block(uc, addr, size, _):
            n[0] += 1
            out.extend(struct.pack("<QI", addr, size))
            if len(out) > 1 << 20:
                flush()

        def mem(uc, access, addr, size, value, _):
            n[1] += 1
            out.extend(struct.pack("<QI", addr, size | access << 8))

        hooks = [self.uc.hook_add(UC_HOOK_BLOCK, block), self.uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, mem)]
        self.uc.ctl_flush_tb()  # code translated without the hooks would run without them
        try:
            self.call(name, *args)
        finally:
            for x in hooks:
                self.uc.hook_del(x)
        flush()
        return h.hexdigest(), n[0], n[1]

    def instructions(self, name: str, *args: int) -> int:
        count = [0]

        def block(uc, addr, size, _):
            count[0] += size // 4

        x = self.uc.hook_add(UC_HOOK_BLOCK, block)
        self.uc.ctl_flush_tb()  # code translated without the hooks would run without them
        try:
            self.call(name, *args)
        finally:
            self.uc.hook_del(x)
        return count[0]
