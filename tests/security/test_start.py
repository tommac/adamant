"""The start while the firmware is there (metal/uefi.bfc), on a model of UEFI: what the kernel takes from ACPI, from a device tree and from PCI, and what it asks for.

`_start` runs until the model refuses ExitBootServices for the second time. Then the image gives up and returns, and what it found is still in its memory."""
from __future__ import annotations

import struct
import uuid

import harness  # noqa: F401  before cryptolib, which it imports
from cryptolib import EFI_LOAD_BASE, UC_ARM64_REG_PC, UC_HOOK_CODE, Bare
from harness import EQU, check

WS2, FIRMWARE, CODE = 0x80000000, 0x70000000, 0x7F000000
ERR = 1 << 63
ACPI, FDT, RNG, PCI = (uuid.UUID(g).bytes_le for g in ("8868e871-e4f1-11d3-bc22-0080c73c8881", "b1b621d5-f19c-41a5-830b-d9152c69aae0", "3152bca5-eade-433d-862e-c01cdc291f44",
                                                       "4cf5b200-68b8-4ca5-9eec-b23e3f50029a"))
MPIDR = 0x80000102


def table(sig: bytes, body: bytes) -> bytes:
    return sig + struct.pack("<I", 36 + len(body)) + bytes(28) + body


def spcr(kind: int, address: int, width: int = 32) -> bytes:
    return table(b"SPCR", bytes([kind, 0, 0, 0, 0, width, 0, 0]) + struct.pack("<Q", address) + bytes(28))


def facp(flags: int = 1, dsdt32: int = 0, dsdt64: int = 0) -> bytes:
    return table(b"FACP", bytes(4) + struct.pack("<I", dsdt32) + bytes(85) + struct.pack("<H", flags) + bytes(9) + struct.pack("<Q", dsdt64) + bytes(96))


def madt(*records: bytes) -> bytes:
    return table(b"APIC", bytes(8) + b"".join(records))


def gicc(mpidr: int, base: int, enabled: bool = True) -> bytes:
    return bytes([11, 80, 0, 0]) + bytes(8) + struct.pack("<I", enabled) + bytes(44) + struct.pack("<QQ", base, mpidr) + bytes(4)


def gicd(base: int, version: int = 3) -> bytes:
    return bytes([12, 24, 0, 0]) + bytes(4) + struct.pack("<QIB", base, 0, version) + bytes(3)


def gicr(base: int, length: int) -> bytes:
    return bytes([14, 16, 0, 0]) + struct.pack("<QI", base, length)


class Uefi(Bare):
    def __init__(self, tables: list[bytes] | None = None, dtb: bytes | None = None, devices: tuple = (), refuse: int = 0, sctlr: int = 0x30D0180D):
        super().__init__(seed=None)
        self.log: list[tuple] = []
        self.top = FIRMWARE
        for at, size in ((WS2, 0x10000000), (FIRMWARE, 0x100000), (CODE, 0x10000)):
            self.uc.mem_map(at, size)
        for off in range(0x1000, self.syms["ops_begin"], 4):        # registers that this model has no processor for
            word = struct.unpack_from("<I", self.efi, off)[0]
            if (value := {0xD5381000: sctlr, 0xD53800A0: MPIDR}.get(word & ~31)) is not None:
                self.trap(EFI_LOAD_BASE + off, lambda *_, v=value: v, word & 31, EFI_LOAD_BASE + off + 4)
        self.functions = 0
        config = []
        if tables is not None:
            xsdt = self.put(table(b"XSDT", b"".join(struct.pack("<Q", self.put(t)) for t in tables)))
            config.append(ACPI + struct.pack("<Q", self.put(b"RSD PTR " + bytes(16) + struct.pack("<Q", xsdt) + bytes(4))))
        if dtb is not None:
            config.append(FDT + struct.pack("<Q", self.put(dtb)))
        self.refuse = refuse
        self.handles = {self.put(bytes(16)): self.device(i, *d) for i, d in enumerate(devices)}
        rng = self.put(bytes(8) + struct.pack("<Q", self.function(self.random)))
        boot = {0x28: self.allocate, 0x38: self.map, 0x98: self.handle, 0xE8: lambda *_: ERR | 2, 0x138: self.locate_handles, 0x140: lambda g, r, out, *_: self.quad(out, rng), 0x100: self.watchdog}
        services = self.put(bytes(0x180))
        for at, f in boot.items():
            self.quad(services + at, self.function(f))
        console = self.put(bytes(8) + struct.pack("<Q", self.function(self.say)))
        self.text = ""
        self.system = self.put(bytes(0x40) + struct.pack("<QQQQQQQ", console, 0, 0, 0, services, len(config), self.put(b"".join(config)) if config else 0))
        self.random_bytes = __import__("random").Random(1).randbytes

    # --- the model
    def trap(self, at: int, f, into: int = 0, then: int | None = None) -> None:
        def hook(uc, *_):
            got = f(*(uc.reg_read(self.xreg(i)) for i in range(8)))
            if then is None:
                for i in range(1, 18):                              # a function of the firmware keeps none of these
                    uc.reg_write(self.xreg(i), 0xF1F1F1F1F1F1F1F1)
            if into != 31:
                uc.reg_write(self.xreg(into), got or 0)
            if then is not None:
                uc.reg_write(UC_ARM64_REG_PC, then)
        self.uc.hook_add(UC_HOOK_CODE, hook, begin=at, end=at)

    def function(self, f) -> int:
        self.functions += 1
        at = CODE + 16 * self.functions
        self.uc.mem_write(at, struct.pack("<I", 0xD65F03C0))
        self.trap(at, f)
        return at

    def put(self, data: bytes) -> int:
        at, self.top = self.top, (self.top + len(data) + 23) & -16
        self.uc.mem_write(at, bytes(data))
        return at

    def quad(self, at: int, value: int) -> None:
        self.uc.mem_write(at, struct.pack("<Q", value))

    def random(self, _p, _a, n, buf, *_):
        self.uc.mem_write(buf, self.random_bytes(n))

    def say(self, _p, at, *_):
        while (c := struct.unpack("<H", self.uc.mem_read(at, 2))[0]):
            self.text += chr(c)
            at += 2

    def watchdog(self, *x):
        self.log.append(("watchdog", *x[:4]))

    def allocate(self, how, kind, pages, at, *_):
        self.log.append(("allocate", how, kind, pages, struct.unpack("<Q", self.uc.mem_read(at, 8))[0]))
        if pages != EQU["WS_PAGES"] or len([x for x in self.log if x[0] == "allocate"]) <= self.refuse:
            return ERR | 9
        self.quad(at, WS2)

    def map(self, size, _b, key, each, *_):
        for at, v in ((size, 0), (key, 7), (each, 48)):
            self.quad(at, v)

    def locate_handles(self, how, guid, _k, count, buffer, *_):
        there = list(self.handles) if bytes(self.uc.mem_read(guid, 16)) == PCI else []
        if not there:
            return ERR | 14
        self.quad(count, len(there))
        self.quad(buffer, self.put(b"".join(struct.pack("<Q", h) for h in there)))

    def handle(self, h, _g, out, *_):
        self.quad(out, self.handles[h])

    def device(self, i: int, vendor: int, device: int, code: int, bars: list[int], lengths: dict[int, int] | None, place=(0, 0, 0, 0)) -> int:
        config = bytearray(struct.pack("<HHIII", vendor, device, 0, code << 8 | 1, 0) + struct.pack("<6I", *(bars + [0] * 6)[:6]) + bytes(24))

        def read(_p, w, at, n, buf, *_):
            self.uc.mem_write(buf, bytes(config[at : at + (n << w)]))

        def write(_p, w, at, n, buf, *_):
            config[at : at + (n << w)] = self.uc.mem_read(buf, n << w)
            self.log.append(("command", i, struct.unpack_from("<H", config, 4)[0]))

        def where(_p, *out):
            for at, v in zip(out, place):
                self.quad(at, v)

        def bar(_p, n, _s, out, *_):
            if lengths is None:
                return ERR | 3
            n &= 0xFF
            self.quad(out, self.put(b"\x8a" + bytes(13) + struct.pack("<Q", bars[n] & ~15 | bars[n + 1] << 32) + bytes(16) + struct.pack("<Q", lengths[n]) + bytes(2)))

        io = self.put(bytes(0x90))
        for at, f in ((0x30, read), (0x38, write), (0x70, where), (0x78, lambda *_: 0), (0x80, bar)):
            self.quad(io + at, self.function(f))
        return io

    # --- what the image made of it
    def start(self) -> "Uefi":
        check(self.call("_start", 0xBEEF0001, self.system) == (1 << 64) - 1, "the image did not come back with an error")
        return self

    def has(self, name: str, n: int = 4, off: int = 0) -> int:
        return int.from_bytes(self.uc.mem_read(WS2 + EQU["WS_STATE_OFF"] + EQU[name] + off, n), "little")

    def console(self) -> tuple[int, int, int]:
        return self.has("ST_UART_BASE", 8), self.has("ST_UART_KIND"), self.has("ST_UART_STRIDE")


def test_h12_the_console_that_acpi_names():
    for what, t, want in (("a PL011", spcr(3, 0x9000000), (0x9000000, 1, 4)), ("an SBSA one", spcr(14, 0x1_0900_0000, 16), (0x1_0900_0000, 1, 1)), ("an NS16550", spcr(0, 0x83A0000, 8), (0x83A0000, 2, 1)),
                          ("an NS16550 with 32-bit registers", spcr(18, 0x83A0000), (0x83A0000, 2, 4)), ("none", spcr(3, 0), (0, 0, 0))):
        got = Uefi([facp(), t]).start().console()
        check(got == want, f"{what}: {got}")


def test_h12_a_console_without_spcr():
    for what, body, want in (("32-bit memory", b"junk" + b"ARMH0011" + b"\0" * 20 + b"\x86\x09\0\1" + struct.pack("<II", 0x9000000, 0x1000), 0x9000000), ("64-bit memory", b"ARMH0011" + b"\x87\x17\0" + bytes(7) + struct.pack("<QQ", 0xA000000, 0), 0xA000000),
                             ("another device's name first", b"ARMH0012\x86\x09\0\1" + struct.pack("<II", 5, 5) + b"ARMH0011" + b"\x86\x09\0\1" + struct.pack("<II", 0xB000000, 0), 0xB000000), ("no memory near the name", b"ARMH0011" + bytes(200), 0)):
        for wide in (False, True):
            at = FIRMWARE + 0x80000
            m = Uefi([facp(1, 0 if wide else at, at if wide else 0)])
            m.uc.mem_write(at, table(b"DSDT", body + bytes(40)))
            check(m.start().console()[0] == want, f"{what}, {'X_' if wide else ''}DSDT: {m.console()}")
    for text, want in ((b"pl011@9000000\0", 0x9000000), (b"pl011@0\0junk pl011@FEc00aB0,x", 0xFEC00AB0), (b"serial@9000000\0", 0)):
        body = b"compatible\0" + text + bytes(64)
        for acpi in (None, []):
            got = Uefi(acpi, b"\xd0\x0d\xfe\xed" + struct.pack(">I", 8 + len(body)) + body).start().console()
            check(got == ((want, 1, 1) if want else (0, 0, 0)), f"device tree with {text!r}: {got}")
    check(Uefi().start().console() == (0, 0, 0), "a console out of nothing")


def test_h12_processors_interrupts_and_psci():
    me, other = MPIDR & 0xFFFFFF, 0x7
    for what, t, cores, dist, redist in (
            ("one range of redistributors", madt(gicd(0x8000000), gicc(me, 0), gicc(other, 0), gicc(5, 0, False), gicr(0x80A0000, 0xF60000), gicr(0x90A0000, 0x10000)), 2, 0x8000000, (0x80A0000, 0xF60000)),
            ("each processor its own", madt(gicc(other, 0x8100000), gicc(me, 0x8120000), gicd(0x8000000, 4)), 2, 0x8000000, (0x8120000, 0x20000)),
            ("an old controller", madt(gicd(0x8000000, 2), gicc(me, 0)), 1, 0, (0, 0)),
            ("a record that ends the table early", madt(gicc(me, 0), bytes([12, 0]) + bytes(30), gicd(0x8000000)), 1, 0, (0, 0)),
            ("no processor", madt(gicd(0x8000000)), 1, 0x8000000, (0, 0))):
        m = Uefi([t]).start()
        got = m.has("ST_SMP_CORES"), m.has("ST_GICD", 8), (m.has("ST_GICR", 8), m.has("ST_GICR", 8, 8))
        check(got == (cores, dist, redist), f"{what}: {got}")
    for flags, hvc in ((1, 0), (3, 1), (2, 1), (0, 1)):      # without PSCI named there it stays with what Nitro and KVM have
        check(Uefi([facp(flags)]).start().has("ST_PSCI_USE_HVC") == hvc, f"FACP flags {flags}")


def test_h12_the_card_and_the_disk_on_pci():
    card, disk, other = (0x1D0F, 0xEC20, 0x020000), (0x1D0F, 0x8061, 0x010802), (0x8086, 0xEC20, 0x020000)
    names = ("ST_ENA_REGS", "ST_ENA_BAR_LEN", "ST_ENA_MEM", "ST_ENA_MEM_LEN", "ST_NVME_REGS", "ST_NVME_BAR_LEN")
    bars = [0x80000004, 1, 0x90000008, 0, 0x33000001]
    for lengths, want in (({0: 0x4000, 2: 0x100000}, (0x1_80000000, 0x4000, 0x90000000, 0x100000, 0x1_80000000, 0x4000)), (None, (0x1_80000000, 0, 0x90000000, 0, 0x1_80000000, 0)), ({0: 0, 2: 0}, (0, 0, 0, 0, 0, 0))):
        m = Uefi([], devices=((*other, bars, lengths), (*disk, bars, lengths), (*card, bars, lengths, (0, 3, 5, 1)))).start()
        got = tuple(m.has(n, 8) for n in names)
        check(got == want, f"lengths {lengths}: {[hex(x) for x in got]}")
        check(m.has("ST_ENA_BDF") == 3 << 8 | 5 << 3 | 1, "the card is not where it is on the bus")
        check([x[1:] for x in m.log if x[0] == "command"] == [(1, 6), (2, 6)], f"devices that may use the memory: {m.log}")
    m = Uefi([], devices=((*disk, [0x50000000], None), (*disk, [0x60000000], None))).start()
    check(m.has("ST_NVME_REGS", 8) == 0x50000000 and len([x for x in m.log if x[0] == "command"]) == 1, "the second disk was taken or touched")
    check(Uefi([], devices=((*disk, [0x50000001], None),)).start().has("ST_NVME_REGS", 8) == 0, "an I/O address was taken for memory")


def test_h12_memory_and_the_end_of_the_firmware():
    ask = ("allocate", 1, 1, EQU["WS_PAGES"], 0xFFFFFFFF), ("allocate", 0, 1, EQU["WS_PAGES"], 0)
    for refuse in (0, 1):
        m = Uefi([], refuse=refuse).start()
        check(m.log[: 2 + refuse] == [("watchdog", 0, 0, 0, 0), *ask[: 1 + refuse]], f"{m.log}")
        check(m.has("ST_WS_BASE", 8) == WS2 and "Booting Adamant OS" in m.text and "ExitBootServices" in m.text, m.text)
        check(m.has("ST_SEAL_MODE") == 0 and m.has("ST_DRBG_READY") == 1, "no variables, and yet a seal")
    m = Uefi([], refuse=2).start()
    check(m.log == [("watchdog", 0, 0, 0, 0), *ask] and "ExitBootServices" not in m.text, "it went on without memory")
    m = Uefi([], sctlr=0x30D00800).start()
    check(not m.log and not m.text, "without the MMU it still called the firmware")
