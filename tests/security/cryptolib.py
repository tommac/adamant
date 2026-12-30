"""Direct calls into the image's assembly, without booting it, and reference implementations to compare with.

`Bare` maps the EFI image and an empty workspace in Unicorn and calls one symbol at a time with x20 = 0, the way
uefi_collect_entropy runs before ExitBootServices. Buffers are allocated with canaries on both sides.
"""
from __future__ import annotations

import hashlib
import hmac
import struct
import uuid

from harness import EFI_LOAD_BASE, EQU, WS_ALLOC_BASE, WS_ALLOC_SIZE, check, image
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


# --- Reference implementations: plain Python, checked against the published vectors in test_crypto.py ---
def _rotl(x: int, n: int) -> int:
    return ((x << n) | (x >> (32 - n))) & 0xFFFFFFFF


def chacha20_block(key: bytes, counter: int, nonce: bytes) -> bytes:
    s = [*struct.unpack("<4I", b"expand 32-byte k"), *struct.unpack("<8I", key), counter & 0xFFFFFFFF, *struct.unpack("<3I", nonce)]
    w = s[:]
    for _ in range(10):
        for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
            w[a] = (w[a] + w[b]) & 0xFFFFFFFF; w[d] = _rotl(w[d] ^ w[a], 16)
            w[c] = (w[c] + w[d]) & 0xFFFFFFFF; w[b] = _rotl(w[b] ^ w[c], 12)
            w[a] = (w[a] + w[b]) & 0xFFFFFFFF; w[d] = _rotl(w[d] ^ w[a], 8)
            w[c] = (w[c] + w[d]) & 0xFFFFFFFF; w[b] = _rotl(w[b] ^ w[c], 7)
    return struct.pack("<16I", *((x + y) & 0xFFFFFFFF for x, y in zip(w, s)))


def chacha20(key: bytes, counter: int, nonce: bytes, data: bytes) -> bytes:
    ks = b"".join(chacha20_block(key, counter + i, nonce) for i in range((len(data) + 63) // 64))
    return (int.from_bytes(data, "big") ^ int.from_bytes(ks[:len(data)], "big")).to_bytes(len(data), "big")


def poly1305(key: bytes, msg: bytes) -> bytes:
    r = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    h = 0
    for i in range(0, len(msg), 16):
        h = (h + int.from_bytes(msg[i:i + 16] + b"\1", "little")) * r % ((1 << 130) - 5)
    return ((h + int.from_bytes(key[16:32], "little")) & ((1 << 128) - 1)).to_bytes(16, "little")


def aead_seal(key: bytes, nonce: bytes, aad: bytes, plain: bytes) -> bytes:
    ct = chacha20(key, 1, nonce, plain)
    pad = lambda b: b + bytes(-len(b) % 16)
    return ct + poly1305(chacha20_block(key, 0, nonce)[:32], pad(aad) + pad(ct) + struct.pack("<QQ", len(aad), len(ct)))


def aead_open(key: bytes, nonce: bytes, aad: bytes, sealed: bytes) -> bytes | None:
    plain = chacha20(key, 1, nonce, sealed[:-16])
    return plain if aead_seal(key, nonce, aad, plain) == sealed else None


def hmac256(key: bytes, msg: bytes) -> bytes:
    return hmac.digest(key, msg, "sha256")


def expand_label(secret: bytes, label: bytes, ctx: bytes, n: int) -> bytes:
    info = struct.pack(">HB", n, 6 + len(label)) + b"tls13 " + label + bytes([len(ctx)]) + ctx
    out, t, i = b"", b"", 1
    while len(out) < n:
        t = hmac256(secret, t + info + bytes([i]))
        out, i = out + t, i + 1
    return out[:n]


P25519 = (1 << 255) - 19


def x25519(k: bytes, u: bytes) -> bytes:
    n = (int.from_bytes(k, "little") & ~7 & ((1 << 255) - 1)) | 1 << 254
    x1 = (int.from_bytes(u, "little") & ((1 << 255) - 1)) % P25519
    p = P25519
    x2, z2, x3, z3 = 1, 0, x1, 1
    for t in range(254, -1, -1):
        if n >> t & 1:
            x2, z2, x3, z3 = _xstep(x1, x3, z3, x2, z2)
            x2, z2, x3, z3 = x3, z3, x2, z2
        else:
            x2, z2, x3, z3 = _xstep(x1, x2, z2, x3, z3)
    return (x2 * pow(z2, p - 2, p) % p).to_bytes(32, "little")


def _xstep(x1: int, x2: int, z2: int, x3: int, z3: int) -> tuple[int, int, int, int]:
    p = P25519
    a, b, c, d = x2 + z2, x2 - z2, x3 + z3, x3 - z3
    aa, bb, da, cb = a * a % p, b * b % p, d * a % p, c * b % p
    e = aa - bb
    return aa * bb % p, e * (aa + 121665 * e) % p, (da + cb) ** 2 % p, x1 * (da - cb) ** 2 % p


_ED_L = (1 << 252) + 27742317777372353535851937790883648493
_ED_D = -121665 * pow(121666, -1, P25519) % P25519
_ED_B = (15112221349535400772501151409588531511454012693041857206046113283949847762202,
         46316835694926478169428394003475163141307993866256225615783033603165251855960)


def _ed_mul(k: int, p: tuple[int, int]) -> tuple[int, int]:
    def add(a, b):
        A, B = (a[1] - a[0]) * (b[1] - b[0]) % P25519, (a[1] + a[0]) * (b[1] + b[0]) % P25519
        C, D = 2 * a[3] * b[3] * _ED_D % P25519, 2 * a[2] * b[2] % P25519
        E, F, G, H = B - A, D - C, D + C, B + A
        return E * F % P25519, G * H % P25519, F * G % P25519, E * H % P25519
    r, q = (0, 1, 1, 0), (p[0], p[1], 1, p[0] * p[1] % P25519)
    while k:
        if k & 1:
            r = add(r, q)
        q, k = add(q, q), k >> 1
    z = pow(r[2], -1, P25519)
    return r[0] * z % P25519, r[1] * z % P25519


def _ed_enc(p: tuple[int, int]) -> bytes:
    return (p[1] | (p[0] & 1) << 255).to_bytes(32, "little")


def ed25519_sign(seed: bytes, msg: bytes) -> tuple[bytes, bytes]:
    """(public key, signature)"""
    h = hashlib.sha512(seed).digest()
    a = (int.from_bytes(h[:32], "little") & ~7 & ((1 << 254) - 1)) | 1 << 254
    pub = _ed_enc(_ed_mul(a, _ED_B))
    r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % _ED_L
    R = _ed_enc(_ed_mul(r, _ED_B))
    k = int.from_bytes(hashlib.sha512(R + pub + msg).digest(), "little") % _ED_L
    return pub, R + ((r + k * a) % _ED_L).to_bytes(32, "little")


P256_P = 2**256 - 2**224 + 2**192 + 2**96 - 1
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
          0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)


def p256_add(a, b):
    if a is None or b is None:
        return a or b
    if a[0] == b[0]:
        if (a[1] + b[1]) % P256_P == 0:
            return None
        s = (3 * a[0] * a[0] - 3) * pow(2 * a[1], -1, P256_P)
    else:
        s = (b[1] - a[1]) * pow(b[0] - a[0], -1, P256_P)
    x = (s * s - a[0] - b[0]) % P256_P
    return x, (s * (a[0] - x) - a[1]) % P256_P


def p256_mul(k: int, p=P256_G):
    r = None
    while k:
        if k & 1:
            r = p256_add(r, p)
        p, k = p256_add(p, p), k >> 1
    return r


def p256_pub(d: int) -> bytes:
    x, y = p256_mul(d)
    return b"\4" + x.to_bytes(32, "big") + y.to_bytes(32, "big")


def p256_verify(pub: bytes, msg: bytes, der: bytes) -> bool:
    r, s = der_rs(der)
    if not (0 < r < P256_N and 0 < s < P256_N):
        return False
    z, w = int.from_bytes(hashlib.sha256(msg).digest(), "big"), pow(s, -1, P256_N)
    q = p256_add(p256_mul(z * w % P256_N), p256_mul(r * w % P256_N, (int.from_bytes(pub[1:33], "big"), int.from_bytes(pub[33:65], "big"))))
    return q is not None and q[0] % P256_N == r


def der_rs(der: bytes) -> tuple[int, int]:
    """Strict: the encoding this machine must produce."""
    check(der[0] == 0x30 and der[1] == len(der) - 2 and der[1] < 128, "signature is not one short SEQUENCE")
    out, at = [], 2
    for _ in range(2):
        check(der[at] == 2, "signature element is not an INTEGER")
        n = der[at + 1]
        v = der[at + 2:at + 2 + n]
        check(0 < n <= 33 and len(v) == n and v[0] < 128 and (n == 1 or v[0] or v[1] >= 128), "INTEGER is not minimal and positive")
        out.append(int.from_bytes(v, "big"))
        at += 2 + n
    check(at == len(der), "bytes after the signature")
    return out[0], out[1]


def rfc6979(d: int, msg: bytes, extra: bytes = b"") -> tuple[int, int]:
    """(r, low s) with the HMAC-SHA-256 nonce of RFC 6979, `extra` as its Section 3.6 describes."""
    z = int.from_bytes(hashlib.sha256(msg).digest(), "big")
    seed = d.to_bytes(32, "big") + (z % P256_N).to_bytes(32, "big") + extra
    k, v = bytes(32), b"\1" * 32
    for t in (b"\0", b"\1"):
        k = hmac256(k, v + t + seed)
        v = hmac256(k, v)
    while True:
        v = hmac256(k, v)
        n = int.from_bytes(v, "big")
        if 0 < n < P256_N:
            r = p256_mul(n)[0] % P256_N
            s = pow(n, -1, P256_N) * (z + r * d) % P256_N
            if r and s:
                return r, min(s, P256_N - s)
        k = hmac256(k, v + b"\0")
        v = hmac256(k, v)


def der_sig(r: int, s: int) -> bytes:
    n = lambda v: tlv(2, v.to_bytes(v.bit_length() // 8 + 1, "big"))  # noqa: E731
    return tlv(0x30, n(r) + n(s))


def signed(what: int, data: bytes) -> bytes:
    """What the supervisor's call 18 gives for these bytes (hal/arm64/program.S, prog_op_sign)."""
    if what == 0:
        return _ed_enc(_ed_mul(int.from_bytes(data[:32], "little"), _ED_B))
    if what == 1:
        a, pub, msg = int.from_bytes(data[:32], "little"), data[64:96], data[96:]
        r = int.from_bytes(hashlib.sha512(data[32:64] + msg).digest(), "little") % _ED_L
        R = _ed_enc(_ed_mul(r, _ED_B))
        k = int.from_bytes(hashlib.sha512(R + pub + msg).digest(), "little") % _ED_L
        return R + ((r + k * a) % _ED_L).to_bytes(32, "little")
    d = int.from_bytes(data[:32], "big")
    return p256_pub(d) if what == 2 else der_sig(*rfc6979(d, data[32:]))


# --- DER writing, for certificates and requests good and bad ---
def tlv(tag: int, body: bytes) -> bytes:
    n = len(body)
    return bytes([tag]) + (bytes([n]) if n < 128 else bytes([0x81, n]) if n < 256 else b"\x82" + n.to_bytes(2, "big")) + body


def seq(*parts: bytes) -> bytes:
    return tlv(0x30, b"".join(parts))


OID_CN, OID_EC, OID_P256, OID_ECDSA256 = (bytes.fromhex(x) for x in ("0603550403", "06072a8648ce3d0201", "06082a8648ce3d030107", "06082a8648ce3d040302"))
OID_EXT_REQ, OID_SAN, OID_KU, OID_EKU, OID_BC = (bytes.fromhex(x) for x in ("06092a864886f70d01090e", "0603551d11", "0603551d0f", "0603551d25", "0603551d13"))


def x501(cn: str) -> bytes:
    return seq(tlv(0x31, seq(OID_CN, tlv(0x0C, cn.encode()))))


def spki(pub: bytes, alg: bytes = OID_EC, curve: bytes = OID_P256) -> bytes:
    return seq(seq(alg, curve), tlv(3, b"\0" + pub))


def ext(oid: bytes, value: bytes, critical: bool = False) -> bytes:
    return seq(oid, b"\1\1\xff" if critical else b"", tlv(4, value))


SAN = ext(OID_SAN, seq(tlv(0x82, b"adamant.example")))


def csr_info(pub: bytes, name: bytes | None = None, attrs: bytes | None = None, version: bytes = b"\2\1\0") -> bytes:
    if attrs is None:
        attrs = seq(OID_EXT_REQ, tlv(0x31, seq(SAN)))
    return seq(version, x501("adamant.example") if name is None else name, spki(pub), tlv(0xA0, attrs))


def leaf(key: bytes, exts: bytes | None = None, *, sign: int = 12345, serial: bytes = b"\2\2\x12\x34", version: bytes = b"\xa0\3\2\1\2",
         alg: bytes = seq(OID_ECDSA256), outer: bytes | None = None, validity: bytes | None = None, extra: bytes = b"") -> bytes:
    """A certificate over `key` (an SPKI) signed by the P-256 key `sign`."""
    if exts is None:
        exts = tlv(0xA3, seq(ext(OID_BC, seq(), True), ext(OID_KU, b"\3\2\7\x80", True), ext(OID_EKU, seq(bytes.fromhex("06082b06010505070301"))), SAN))
    validity = seq(tlv(0x17, b"260101000000Z"), tlv(0x17, b"360101000000Z")) if validity is None else validity
    tbs = seq(version, serial, alg, x501("Test CA"), validity, x501("adamant.example"), key, extra, exts)
    r, s = rfc6979(sign, tbs)
    num = lambda v: tlv(2, v.to_bytes((v.bit_length() + 8) // 8, "big"))
    return seq(tbs, alg if outer is None else outer, tlv(3, b"\0" + seq(num(r), num(s))))
