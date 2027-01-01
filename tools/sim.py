"""ARM64 machine model for the Adamant image: UEFI firmware services, NVMe, ENA, the VPC and instance metadata.

The device models are shared by two CPU backends (ADAMANT_SIM=unicorn|hvf|auto):

  unicorn  portable. tools/uc_cpu.py applies the page tables the image installs to Unicorn's memory map and models
           exceptions, EL0 and single-step.
  hvf      a real vCPU under Apple's Hypervisor.framework (macOS on Apple silicon). The image is entered at EL1
           or EL2 with the MMU on, as UEFI hands it over, so W^X, guard pages, EL0 and exceptions are the hardware's.

Neither is a Graviton instance: DMA coherency, ENA firmware behaviour and Nitro entropy are not modelled.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import secrets
import ssl
import struct
import subprocess
import tempfile
import threading
import time

from unicorn import (
    Uc,
    UC_PROT_EXEC,
    UC_PROT_READ,
    UC_PROT_WRITE,
    UC_HOOK_CODE,
    UC_HOOK_INTR,
    UC_HOOK_MEM_READ,
    UC_HOOK_MEM_WRITE,
)
from unicorn.arm64_const import (
    UC_ARM64_REG_LR,
    UC_ARM64_REG_NZCV,
    UC_ARM64_REG_PC,
    UC_ARM64_REG_SP,
    UC_ARM64_REG_X0,
    UC_ARM64_REG_X1,
    UC_ARM64_REG_X2,
    UC_ARM64_REG_X3,
    UC_ARM64_REG_X4,
    UC_ARM64_REG_X29,
)

from uc_cpu import UnicornCpu, page_permissions, walk_tables

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "target/adamant"

ERET = struct.pack("<I", 0xD69F03E0)
HALT = struct.pack("<II", 0xD503207F, 0x17FFFFFF)            # wfi, and back to it
EFI_LOAD_BASE = 0x40000000
UEFI_MEM_BASE = 0x30000000
UEFI_MEM_SIZE = 0x00100000
UEFI_STACK_TOP = 0x300F0000
RT_CODE = UEFI_MEM_BASE + 0x80000    # one page of runtime services code, one of its data
RT_DATA = UEFI_MEM_BASE + 0x81000
WS_ALLOC_BASE = 0x20000000
WS_ALLOC_SIZE = 0x10000000  # what is there to allocate; the image takes less
JOBS_BASE = 0x1_0000_0000   # more memory, for jobs, when a test asks for it

UART_MMIO = 0x09000000
GIC = (0x0C000000, 0x0E000000)      # distributor, redistributors: modelled by the hypervisor
NVME_MMIO = 0x50000000
ENA_MMIO = 0x51000000
ENA_MEM = 0x52000000         # memory BAR (low-latency queue), present if bar_len["ena_mem"] is set

OUR_MAC = bytes.fromhex("02ad4a100042")
GW_MAC = bytes.fromhex("020000000001")
CLIENT_MAC = bytes.fromhex("020000000099")
OUR_IP = 0xAC1E102A       # 172.30.16.42
SUBNET_MASK = 0xFFFFF000  # 255.255.240.0
GW_IP = 0xAC1E1001        # 172.30.16.1
IMDS_IP = 0xA9FEA9FE      # 169.254.169.254
CLIENT_IP = 0xC6336407    # 198.51.100.7
ATTACKER_IP = 0xCB007109  # 203.0.113.9
INSTANCE_ID = "i-0ad4a2027beac0ef1"
IMDS_TOKEN = "AQAAADAMANT_IMDSV2_SESSION_TOKEN_2027"
ACP_MAGIC = 0x504341544E4D4441


def _guid(text: str) -> bytes:
    a, b, c, d, e = text.split("-")
    return struct.pack("<IHH", int(a, 16), int(b, 16), int(c, 16)) + bytes.fromhex(d + e)


GUID_BLOCK_IO = _guid("964e5b21-6459-11d2-8e39-00a0c969723b")
GUID_RNG = _guid("3152bca5-eade-433d-862e-c01cdc291f44")
GUID_MEMORY_ATTRIBUTES = _guid("dcfa911d-26eb-469f-a220-38b7dc461220")
EFI_INVALID_PARAMETER, EFI_UNSUPPORTED, EFI_BUFFER_TOO_SMALL, EFI_DEVICE_ERROR, EFI_OUT_OF_RESOURCES, EFI_NOT_FOUND = ((1 << 63) | n for n in (2, 3, 5, 7, 9, 14))


def pick_backend(name: str | None = None) -> str:
    name = name or os.environ.get("ADAMANT_SIM", "auto")
    if name == "auto":
        import hvf_cpu

        return "hvf" if hvf_cpu.available() else "unicorn"
    if name not in ("unicorn", "hvf"):
        raise ValueError(f"unknown simulator backend {name!r}")
    return name


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("Adamant ARM64 emulation check failed: " + msg)


def parse_elf_symbols(elf: bytes) -> dict[str, int]:
    hdr = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    sh_off, sh_num = hdr[6], hdr[12]
    sections = list(struct.iter_unpack("<IIQQQQIIQQ", elf[sh_off : sh_off + sh_num * 64]))
    syms: dict[str, int] = {}
    for s in sections:
        if s[1] == 2:  # SHT_SYMTAB
            strtab = sections[s[6]]
            strings = elf[strtab[4] : strtab[4] + strtab[5]]
            for pos, _, _, _, addr, _ in struct.iter_unpack("<IBBHQQ", elf[s[4] : s[4] + s[5]]):
                end = strings.find(b"\0", pos)
                name = strings[pos:end].decode("ascii")
                if name:
                    syms[name] = addr
    return syms


def inet_checksum(data: bytes, init: int = 0) -> int:
    s = init
    if len(data) % 2 == 1:
        data = data + b"\x00"
    for (w,) in struct.iter_unpack(">H", data):
        s += w
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return (~s) & 0xFFFF


def build_ip4_pkt(src_mac: bytes, dst_mac: bytes, src_ip: int, dst_ip: int, proto: int, payload: bytes) -> bytes:
    eth = dst_mac + src_mac + struct.pack(">H", 0x0800)
    tot = 20 + len(payload)
    ip_hdr = struct.pack(">BBHHHBBHII", 0x45, 0, tot, 0x1234, 0x4000, 64, proto, 0, src_ip, dst_ip)
    csum = inet_checksum(ip_hdr)
    ip_hdr = ip_hdr[:10] + struct.pack(">H", csum) + ip_hdr[12:]
    return eth + ip_hdr + payload


def build_tcp_pkt(
    src_mac: bytes,
    dst_mac: bytes,
    src_ip: int,
    dst_ip: int,
    sport: int,
    dport: int,
    seq: int,
    ack: int,
    flags: int,
    payload: bytes = b"",
    window: int = 65535,
) -> bytes:
    tcp_hdr = struct.pack(">HHIIBBHHH", sport, dport, seq & 0xFFFFFFFF, ack & 0xFFFFFFFF, 5 << 4, flags, window, 0, 0)
    pseudo = struct.pack(">IIBBH", src_ip, dst_ip, 0, 6, len(tcp_hdr) + len(payload))
    csum = inet_checksum(pseudo + tcp_hdr + payload)
    tcp_hdr = tcp_hdr[:16] + struct.pack(">H", csum) + tcp_hdr[18:]
    return build_ip4_pkt(src_mac, dst_mac, src_ip, dst_ip, 6, tcp_hdr + payload)


def build_ipv6_icmp6(src_mac: bytes, dst_mac: bytes, src_ip6: bytes, dst_ip6: bytes, icmp6_type: int, code: int, body: bytes) -> bytes:
    icmp_hdr = struct.pack(">BBH", icmp6_type, code, 0) + body
    pseudo = src_ip6 + dst_ip6 + struct.pack(">IBBBB", len(icmp_hdr), 0, 0, 0, 58)
    csum = inet_checksum(pseudo + icmp_hdr)
    icmp_pkt = struct.pack(">BBH", icmp6_type, code, csum) + body
    ip6_hdr = struct.pack(">IHBB", (6 << 28), len(icmp_pkt), 58, 255) + src_ip6 + dst_ip6
    return dst_mac + src_mac + struct.pack(">H", 0x86DD) + ip6_hdr + icmp_pkt


def verify_ed25519_openssl(pub32: bytes, msg: bytes, sig64: bytes) -> bool:
    """Verify an RFC 8032 Ed25519 signature independently via OpenSSL 3+/4+ SubjectPublicKeyInfo."""
    openssl_bin = "openssl"
    for cand in ("/opt/homebrew/bin/openssl", "/usr/local/opt/openssl/bin/openssl"):
        if Path(cand).exists():
            openssl_bin = cand
            break
    # ASN.1 DER SubjectPublicKeyInfo prefix for Ed25519 (OID 1.3.101.112): 30 2a 30 05 06 03 2b 65 70 03 21 00
    spki_der = bytes.fromhex("302a300506032b6570032100") + pub32
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        pub_f = tp / "pub.der"
        msg_f = tp / "msg.bin"
        sig_f = tp / "sig.bin"
        pub_f.write_bytes(spki_der)
        msg_f.write_bytes(msg)
        sig_f.write_bytes(sig64)
        res = subprocess.run(
            [
                openssl_bin,
                "pkeyutl",
                "-verify",
                "-pubin",
                "-keyform",
                "DER",
                "-inkey",
                str(pub_f),
                "-rawin",
                "-in",
                str(msg_f),
                "-sigfile",
                str(sig_f),
            ],
            capture_output=True,
            text=True,
            timeout=60,
        )
        return res.returncode == 0


BIG_HASH = 1 << 18              # bytes; see _on_big_hash
SHA_CONTEXT = 112               # SHA256_CTX in hal/arm64/crypto_runtime.S
HASHED = ROOT / "target/unicorn_hashed"


class AdamantGravitonSimulator:
    def __init__(
        self,
        efi_bytes: bytes,
        elf_syms: dict[str, int],
        disk_bytes: bytearray,
        user_data: bytes | None = None,
        corrupt: str | None = None,
        *,
        backend: str | None = None,
        nvram: dict | None | bool = True,
        rng: str = "good",
        block_io: bool = True,
        bar_len: dict[str, int] | None = None,
        bar_silent: tuple = (),
        write_cache: bool = True,
        namespace_lbas: int | None = None,
        mmu_on: bool = True,
        el: int = 1,
        runtime: str = "good",
        gic: str = "range",
        ena: dict | None = None,
        clock=time.time,
        jobs: int = 0,
        cores: int = 4,
        blocks: int | None = None,
        psci=None,
    ):
        self.efi_bytes = efi_bytes
        self.syms = elf_syms
        self.disk = disk_bytes
        self.user_data = user_data
        self.corrupt = corrupt

        self.busy = threading.RLock()                # one thread of a test at a time has the CPU
        self.backend = pick_backend(backend)
        self.gic = gic                              # range | cpu: how the MADT names the redistributors; none: it names no interrupt controller; short: the redistributors end before that of this CPU
        self.jobs = jobs                            # MiB that the firmware can give for jobs beside the workspace
        self.cores = cores                          # processors that the MADT names; those after the first one can be started for jobs (hvf)
        self.blocks = cores - 1 if blocks is None else blocks      # how many times the firmware has that memory
        self.psci = psci or (lambda core: None)     # what PSCI answers when processor `core` shall start, None: it starts
        self.started: list[int] = []                # processors that the image started
        self.blocks_given = 0
        self.mmu_on = mmu_on
        if self.backend == "hvf":
            import hvf_cpu

            self.cpu = hvf_cpu.HvfCpu(el, GIC if gic != "none" else None)
        else:
            require(el == 1, "EL2 needs the hvf backend")
            self.cpu = UnicornCpu()
        # Firmware: a dict is the instance's variable store and outlives a reboot, None means firmware without one.
        self.nvram: dict | None = {} if nvram is True else (None if nvram is False else nvram)
        self.nvram_faults: dict[str, int] = {}      # "get"/"set" -> EFI status to return
        self.nvram_writes: list[tuple[str, int, bytes]] = []
        self.runtime = runtime                      # good | no-mat | error | fault: SetVariable after ExitBootServices
        self.clock = clock                          # Unix seconds, or a function that says them; None: the firmware has no clock
        self.rng = rng                              # good | absent | error | constant
        self.rng_bytes_served = 0
        self.block_io = block_io
        self.bar_len = {"ena": 0x4000, "nvme": 0x4000, "ena_mem": 0, **(bar_len or {})}
        self.bar_silent = bar_silent                # (device, BAR) pairs whose length GetBarAttributes does not say
        self.uefi_out: list[str] = []
        self.uart_out = bytearray()
        self.exited_boot_services = False
        self.stop_on_ready = True
        self.ready_reached = False
        self.client_rx_frames: list[bytes] = []
        self.psci_calls: list[int] = []
        self.other_calls: list[int] = []            # what else the hypervisor was asked for
        self.mmu_enforced = False
        self.saw_poll_since_step = False

        # NVMe state
        self.nvme_cc = 0
        self.nvme_csts = 0
        self.nvme_asq = 0
        self.nvme_acq = 0
        self.nvme_acq_tail = 0
        self.nvme_acq_phase = 1
        self.nvme_iosq = 0
        self.nvme_iocq = 0
        self.nvme_iocq_tail = 0
        self.nvme_iocq_phase = 1

        self.nvme_vwc = write_cache                  # volatile write cache present
        self.nvme_cache: dict[int, bytes] = {}      # LBA -> sector, lost at power_cut() unless flushed
        self.nvme_nsze = namespace_lbas if namespace_lbas is not None else len(disk_bytes) // 512
        self.nvme_log: list[tuple[int, int, int]] = []  # (opcode, slba, blocks) of every I/O command
        # Fault injection. cqe_fault(queue, cqe: dict, sqe: bytes) -> list of cqe dicts to post, or None for the
        # normal one; [] withholds the completion. io_fault(opcode, slba, blocks) -> NVMe status (0 = perform it).
        self.nvme_cqe_fault = None
        self.nvme_cap = 63                          # CAP: 64 entries per queue, doorbell stride 4, 4 KiB pages
        self.nvme_stuck = False                     # CSTS.RDY never goes back to 0
        self.nvme_lba_format = 9 << 16              # LBA format 0: 512-byte blocks, no metadata
        self.nvme_depth = {"admin": 16, "io": 16}   # as the driver configured the queues
        # Everything that can outlive the power, in order: ("write", lba, data), ("flush",), ("var", key, attrs, value)
        self.journal: list[tuple] | None = None
        self.nvme_io_fault = None

        # Fault hooks; None from a hook means the normal behaviour. rx_fault/tx_fault(cqe: dict) -> list of cqe dicts;
        # admin_fault(opcode, feature, response: bytearray) -> list of 64-byte completions, [] withholds it;
        # imds_fault("SYN" or the request, reply) and vpc_fault("arp" | "offer" | "ack", reply) -> list of frames.
        self.ena_rx_fault = None
        self.ena_tx_fault = None
        self.ena_admin_fault = None
        self.imds_fault = None
        self.vpc_fault = None
        # What the device says about itself. "llq" is the low-latency queue feature: (queues, depth, header locations,
        # entry sizes, descriptors before the header, strides, acceleration flags, burst bytes).
        self.ena_dev = {"tx_db": 0x200, "rx_db": 0x204, "llq_off": 0, "tx_cq_depth": 32, "rx_cq_depth": 32,
                        "mac": OUR_MAC, "llq": (8, 1024, 1, 1, 2, 1 << 7, 0, 0), **(ena or {})}
        self.ena_errors: list[str] = []             # what the driver did that a device or a bus would not forgive
        self.ena_admin_log: list[int] = []
        self.tx_log: list[bytes] | None = None      # every frame sent, once a test sets it
        self.idle_until = 0.0
        self.wake = None                            # says whether whoever lets the machine run has something else to do now
        self.bye = False                            # the clients below end their side with the request: they want the answer that there is now, not one that waits for a job
        self.waits_for_rest = True                  # a request that waits for a job is waited for: with False the machine counts as idle meanwhile
        self.dma_log: set[int] | None = None        # pages the devices read or wrote, once a test sets it

        # ENA state
        self.ena_ctrl = 0
        self.ena_stat = 1
        self.ena_mmio_resp_lo = 0
        self.ena_mmio_resp_hi = 0
        self.ena_aq_base = 0
        self.ena_acq_base = 0
        self.ena_acq_tail = 0
        self.ena_acq_phase = 1
        self.ena_tx_cq_base = 0
        self.ena_tx_cq_tail = 0
        self.ena_tx_cq_phase = 1
        self.ena_tx_sq_base = 0
        self.ena_tx_sq_head = 0
        self.ena_rx_cq_base = 0
        self.ena_rx_cq_tail = 0
        self.ena_rx_cq_phase = 1
        self.ena_rx_sq_base = 0
        self.ena_rx_sq_head = 0
        self.ena_rx_sq_tail = 0
        self.ena_llq = False
        self.ena_tx_held: set[int] = set()          # request ids without a completion yet
        self.ena_rx_held: dict[int, tuple[int, int]] = {}   # request id -> (address, length) of a posted buffer
        self.ena_rx_ring: list[int] = []            # their order
        self.pending_rx_frames: list[bytes] = []

        # IMDSv2 state
        self.imds_seq = 90000
        self.imds_peer_seq = 0
        self.imds_sport = 0

        self._setup_memory_and_uefi()

    @property
    def block_room(self) -> int:
        return (self.jobs + 4) << 20

    def _setup_memory_and_uefi(self) -> None:
        cpu = self.cpu
        cpu.mem_map(UEFI_MEM_BASE, UEFI_MEM_SIZE)
        cpu.mem_map(WS_ALLOC_BASE, WS_ALLOC_SIZE)
        if self.jobs:
            for k in range(max(1, self.blocks)):
                cpu.mem_map(JOBS_BASE + k * self.block_room, self.block_room)
        self.efi_map_sz = (len(self.efi_bytes) + 0xFFFF) & ~0xFFFF
        cpu.mem_map(EFI_LOAD_BASE, self.efi_map_sz)
        for mmio in (UART_MMIO, NVME_MMIO, ENA_MMIO):
            cpu.mmio_map(mmio, 0x10000)
        cpu.mmio_map(ENA_MEM, 0x100000)

        cpu.mem_write(EFI_LOAD_BASE, self.efi_bytes)
        for at in range(JOBS_BASE, JOBS_BASE + max(1, self.blocks) * self.block_room if self.jobs else 0, 1 << 20):      # nobody has cleared memory that the firmware gives
            cpu.mem_write(at, b"\xa5" * 4096)

        if self.corrupt == "opcode":
            cpu.mem_write(EFI_LOAD_BASE + self.syms["ops_begin"], b"\x00\x00\x00\x00")
        elif self.corrupt == "operand":
            addr = EFI_LOAD_BASE + self.syms["ops_begin"]
            b0 = cpu.mem_read(addr, 1)[0]
            cpu.mem_write(addr, bytes([b0 ^ 0x10]))

        self.trampolines: dict[int, str] = {}
        ret_insn = struct.pack("<I", 0xD65F03C0)

        def make_tramp(name: str, addr: int | None = None) -> int:
            addr = addr or UEFI_MEM_BASE + len(self.trampolines) * 4
            self.trampolines[addr] = name
            cpu.mem_write(addr, ret_insn)
            return addr

        t_conout_puts = make_tramp("ConOut.OutputString")
        t_alloc_pages = make_tramp("BS.AllocatePages")
        t_get_memmap = make_tramp("BS.GetMemoryMap")
        t_handle_proto = make_tramp("BS.HandleProtocol")
        t_exit_bs = make_tramp("BS.ExitBootServices")
        t_watchdog = make_tramp("BS.SetWatchdogTimer")
        t_locate_hbuf = make_tramp("BS.LocateHandleBuffer")
        t_pci_read = make_tramp("PciIo.Pci.Read")
        t_pci_write = make_tramp("PciIo.Pci.Write")
        t_pci_getloc = make_tramp("PciIo.GetLocation")
        t_pci_attr = make_tramp("PciIo.Attributes")
        t_pci_barattr = make_tramp("PciIo.GetBarAttributes")
        t_locate_proto = make_tramp("BS.LocateProtocol")
        t_free_pool = make_tramp("BS.FreePool")
        # The variable services live in runtime code and touch runtime data, as firmware does: a call made without
        # both mapped faults. adr x9, RT_DATA; ldr x10, [x9]; str x10, [x9]; <service, returns>
        t_get_var, t_set_var = RT_CODE, RT_CODE + 0x40
        for name, base in (("RT.GetVariable", t_get_var), ("RT.SetVariable", t_set_var)):
            delta = RT_DATA - base
            cpu.mem_write(base, struct.pack("<III", 0x10000009 | (delta & 3) << 29 | (delta >> 2 & 0x7FFFF) << 5, 0xF940012A, 0xF900012A))
            make_tramp(name, base + 12)
        t_get_time = make_tramp("RT.GetTime")
        t_rng = make_tramp("Rng.GetRNG")
        t_blk_read = make_tramp("BlockIo.ReadBlocks")

        sys_tab = UEFI_MEM_BASE + 0x1000
        con_out = UEFI_MEM_BASE + 0x1200
        boot_svc = UEFI_MEM_BASE + 0x1400
        cfg_tab = UEFI_MEM_BASE + 0x1800
        rsdp = UEFI_MEM_BASE + 0x1900
        xsdt = UEFI_MEM_BASE + 0x1A00
        spcr = UEFI_MEM_BASE + 0x1B00
        facp = UEFI_MEM_BASE + 0x2000
        madt = UEFI_MEM_BASE + 0x2200
        hbuf = UEFI_MEM_BASE + 0x1C00
        pciio_ena = UEFI_MEM_BASE + 0x1D00
        pciio_nvme = UEFI_MEM_BASE + 0x1E00
        bar_desc_ena = UEFI_MEM_BASE + 0x1F00
        bar_desc_nvme = UEFI_MEM_BASE + 0x1F80

        self.pci_handles = {0xA001: ("ena", pciio_ena, bar_desc_ena), 0xA002: ("nvme", pciio_nvme, bar_desc_nvme)}
        self.pciio_owner = {pciio_ena: "ena", pciio_nvme: "nvme"}
        self.bar_descs = {"ena": bar_desc_ena, "nvme": bar_desc_nvme}

        cpu.mem_write(con_out + 0x08, struct.pack("<Q", t_conout_puts))
        cpu.mem_write(boot_svc + 0x28, struct.pack("<Q", t_alloc_pages))
        cpu.mem_write(boot_svc + 0x38, struct.pack("<Q", t_get_memmap))
        cpu.mem_write(boot_svc + 0x98, struct.pack("<Q", t_handle_proto))
        cpu.mem_write(boot_svc + 0xE8, struct.pack("<Q", t_exit_bs))
        cpu.mem_write(boot_svc + 0x100, struct.pack("<Q", t_watchdog))
        cpu.mem_write(boot_svc + 0x138, struct.pack("<Q", t_locate_hbuf))
        cpu.mem_write(boot_svc + 0x140, struct.pack("<Q", t_locate_proto))
        cpu.mem_write(boot_svc + 0x48, struct.pack("<Q", t_free_pool))

        # Runtime services: the clock and the variable services.
        rt_svc = UEFI_MEM_BASE + 0x2800
        cpu.mem_write(rt_svc + 0x18, struct.pack("<Q", t_get_time))
        cpu.mem_write(rt_svc + 0x48, struct.pack("<Q", t_get_var))
        cpu.mem_write(rt_svc + 0x58, struct.pack("<Q", t_set_var))
        cpu.mem_write(sys_tab + 0x58, struct.pack("<Q", rt_svc))

        # EFI_RNG_PROTOCOL {GetInfo, GetRNG} and EFI_BLOCK_IO_PROTOCOL for the whole NVMe namespace
        self.rng_proto = UEFI_MEM_BASE + 0x2900
        cpu.mem_write(self.rng_proto + 0x08, struct.pack("<Q", t_rng))
        self.blk_proto = UEFI_MEM_BASE + 0x2A00
        blk_media = UEFI_MEM_BASE + 0x2A80
        cpu.mem_write(blk_media, struct.pack("<IBBBBBxxxIIxxxxQ", 7, 0, 1, 0, 0, 1, 512, 4, max(self.nvme_nsze, 1) - 1))
        cpu.mem_write(self.blk_proto, struct.pack("<QQQQQQ", 0x20031, blk_media, 0, t_blk_read, 0, 0))
        self.blk_hbuf = UEFI_MEM_BASE + 0x2B00
        cpu.mem_write(self.blk_hbuf, struct.pack("<Q", 0xA002))

        # ACPI SPCR (PL011 UART)
        spcr_b = bytearray(80)
        spcr_b[0:4] = b"SPCR"
        struct.pack_into("<I", spcr_b, 4, 80)
        spcr_b[36] = 3
        struct.pack_into("<Q", spcr_b, 44, UART_MMIO)
        cpu.mem_write(spcr, bytes(spcr_b))

        # ACPI FACP (ArmBootArch at +129 = 0x0003 => PSCI_COMPLIANT | PSCI_USE_HVC)
        facp_b = bytearray(148)
        facp_b[0:4] = b"FACP"
        struct.pack_into("<I", facp_b, 4, 148)
        struct.pack_into("<H", facp_b, 129, 0x0003)
        cpu.mem_write(facp, bytes(facp_b))

        # ACPI MADT ("APIC") with an enabled GICC (0x0B) for each processor
        madt_b = bytearray(44 + self.cores * 80)
        madt_b[0:4] = b"APIC"
        struct.pack_into("<I", madt_b, 4, len(madt_b))
        for core in range(self.cores):
            off = 44 + core * 80
            madt_b[off] = 0x0B
            madt_b[off + 1] = 80
            struct.pack_into("<I", madt_b, off + 12, 1)  # Enabled
            struct.pack_into("<Q", madt_b, off + 68, core)      # MPIDR
            if self.gic == "cpu":
                struct.pack_into("<Q", madt_b, off + 60, GIC[1] + core * 0x20000)
        if self.backend == "hvf" and self.gic != "none":
            madt_b += struct.pack("<BBHIQIB3x", 0x0C, 24, 0, 0, GIC[0], 0, 3)
            if self.gic != "cpu":
                madt_b += struct.pack("<BBHQI", 0x0E, 16, 0, GIC[1], 0x10000 if self.gic == "short" else self.cores * 0x20000)
            struct.pack_into("<I", madt_b, 4, len(madt_b))
        cpu.mem_write(madt, bytes(madt_b))

        # ACPI XSDT -> [SPCR, FACP, MADT]
        xsdt_b = bytearray(36 + 24)
        xsdt_b[0:4] = b"XSDT"
        struct.pack_into("<I", xsdt_b, 4, len(xsdt_b))
        struct.pack_into("<QQQ", xsdt_b, 36, spcr, facp, madt)
        cpu.mem_write(xsdt, bytes(xsdt_b))

        rsdp_b = bytearray(36)
        rsdp_b[0:8] = b"RSD PTR "
        struct.pack_into("<Q", rsdp_b, 24, xsdt)
        cpu.mem_write(rsdp, bytes(rsdp_b))
        cpu.mem_write(cfg_tab, struct.pack("<QQQ", 0x11D3E4F18868E871, 0x81883CC7800022BC, rsdp))

        cpu.mem_write(sys_tab + 0x40, struct.pack("<Q", con_out))
        cpu.mem_write(sys_tab + 0x60, struct.pack("<Q", boot_svc))
        mat = UEFI_MEM_BASE + 0x2C00
        cpu.mem_write(mat, struct.pack("<IIII", 1, 2, 48, 0) + self._efi_desc(5, RT_CODE, 1, 1 << 63 | 0x20000) + self._efi_desc(6, RT_DATA, 1, 1 << 63 | 0x4000))
        cpu.mem_write(cfg_tab + 24, GUID_MEMORY_ATTRIBUTES + struct.pack("<Q", mat))
        cpu.mem_write(sys_tab + 0x68, struct.pack("<Q", 1 if self.runtime == "no-mat" else 2))
        cpu.mem_write(sys_tab + 0x70, struct.pack("<Q", cfg_tab))

        self.hbuf_addr = hbuf
        cpu.mem_write(hbuf, struct.pack("<QQ", 0xA001, 0xA002))
        for p_base in (pciio_ena, pciio_nvme):
            cpu.mem_write(p_base + 0x30, struct.pack("<Q", t_pci_read))
            cpu.mem_write(p_base + 0x38, struct.pack("<Q", t_pci_write))
            cpu.mem_write(p_base + 0x70, struct.pack("<Q", t_pci_getloc))
            cpu.mem_write(p_base + 0x78, struct.pack("<Q", t_pci_attr))
            cpu.mem_write(p_base + 0x80, struct.pack("<Q", t_pci_barattr))

        if self.backend == "hvf":
            self._hvf_firmware_state()
        else:
            cpu.set_sysreg("SCTLR_EL1", 0x30D0180D if self.mmu_on else 0x30D00800)
            text = range(0x1000, len(self.efi_bytes) - 3, 4)
            cpu.watch([EFI_LOAD_BASE + o for o in text if self.efi_bytes[o : o + 4] == ERET], [EFI_LOAD_BASE + o for o in text if self.efi_bytes[o : o + 8] == HALT])
        cpu.hook_add(UC_HOOK_CODE, self._on_uefi_call, begin=UEFI_MEM_BASE, end=UEFI_MEM_BASE + 0x200)
        cpu.hook_add(UC_HOOK_CODE, self._on_uefi_call, begin=RT_CODE, end=RT_CODE + 0xFF)
        cpu.hook_add(UC_HOOK_MEM_READ, self._on_uart_read, begin=UART_MMIO, end=UART_MMIO + 0xFFF)
        cpu.hook_add(UC_HOOK_MEM_WRITE, self._on_uart_write, begin=UART_MMIO, end=UART_MMIO + 0xFFF)
        cpu.hook_add(UC_HOOK_MEM_READ, self._on_nvme_read, begin=NVME_MMIO, end=NVME_MMIO + 0x3FFF)
        cpu.hook_add(UC_HOOK_MEM_WRITE, self._on_nvme_write, begin=NVME_MMIO, end=NVME_MMIO + 0x3FFF)
        cpu.hook_add(UC_HOOK_MEM_READ, self._on_ena_read, begin=ENA_MMIO, end=ENA_MMIO + 0xFFFF)
        cpu.hook_add(UC_HOOK_MEM_WRITE, self._on_ena_write, begin=ENA_MMIO, end=ENA_MMIO + 0xFFFF)
        cpu.hook_add(UC_HOOK_MEM_WRITE, self._on_ena_mem_write, begin=ENA_MEM, end=ENA_MEM + 0xFFFFF)
        cpu.hook_add(UC_HOOK_INTR, self._on_intr)

        self.gen_observed: set[str] = set()
        gen1_emit = WS_ALLOC_BASE + 0x040000 + (self.syms["bf_emit"] - self.syms["kernel_begin"])
        gen2_init = WS_ALLOC_BASE + 0x080000 + (self.syms["bf_os_initial"] - self.syms["kernel_begin"])
        if self.backend == "hvf":
            self.gen_observed = {"gen1", "gen2"}    # code the image writes itself is not patched to observe it
        else:
            cpu.hook_add(UC_HOOK_CODE, lambda u, a, s, d: self.gen_observed.add("gen1"), begin=gen1_emit, end=gen1_emit)
            cpu.hook_add(UC_HOOK_CODE, lambda u, a, s, d: self.gen_observed.add("gen2"), begin=gen2_init, end=gen2_init)

        # Stop when the main loop has asked the network card for a packet at least once and now rests
        poll_addr = EFI_LOAD_BASE + self.supervisor_entry("ena_poll_rx")
        rest_addr = EFI_LOAD_BASE + self.supervisor_entry("idle_sleep")
        cpu.hook_add(UC_HOOK_CODE, lambda u, a, s, d: setattr(self, "saw_poll_since_step", True), begin=poll_addr, end=poll_addr)
        cpu.hook_add(UC_HOOK_CODE, self._on_idle_delay, begin=rest_addr, end=rest_addr)
        if self.backend == "unicorn":
            sha, end = (EFI_LOAD_BASE + self.syms[k] for k in ("sha256_update", "sha256_final"))
            self.hashing = None
            require(self.efi_bytes[end - 4 - EFI_LOAD_BASE:][:4] == b"\xc0\x03\x5f\xd6", "sha256_update does not end in front of sha256_final")
            cpu.hook_add(UC_HOOK_CODE, self._on_big_hash, begin=sha, end=sha)
            cpu.hook_add(UC_HOOK_CODE, self._on_hashed, begin=end - 4, end=end - 4)
        if self.backend == "hvf":
            for addr in (*self.trampolines, poll_addr, rest_addr, EFI_LOAD_BASE + 0x1000, UEFI_MEM_BASE + 0xFF000):
                cpu.patch_hook(addr)

        cpu.reg_write(UC_ARM64_REG_X0, 0xBEEF0001)
        cpu.reg_write(UC_ARM64_REG_X1, sys_tab)
        cpu.reg_write(UC_ARM64_REG_SP, UEFI_STACK_TOP)
        cpu.reg_write(UC_ARM64_REG_LR, UEFI_MEM_BASE + 0xFF000)

    def _hvf_firmware_state(self) -> None:
        """The state UEFI leaves: identity map with EDK2's MAIR, caches on, FP enabled."""
        cpu = self.cpu
        cpu.mem_write(UEFI_MEM_BASE + 0xFF000, struct.pack("<I", 0xD65F03C0))
        l0, l1, l2a, l2b = (UEFI_MEM_BASE + 0xC0000 + i * 0x1000 for i in range(4))
        device = {m & ~0x1FFFFF for m in (UART_MMIO, NVME_MMIO, ENA_MMIO)}
        cpu.mem_write(l0, struct.pack("<Q", l1 | 3))
        cpu.mem_write(l1, struct.pack("<QQ", l2a | 3, l2b | 3))
        for gib, table in enumerate((l2a, l2b)):
            ents = []
            for i in range(512):
                pa = (gib << 30) | (i << 21)
                ents.append(pa | 0x401 | (0x60 << 48) if pa in device else pa | 0x401 | (3 << 2) | (3 << 8))
            cpu.mem_write(table, struct.pack("<512Q", *ents))
        for gib in range(JOBS_BASE >> 30, (JOBS_BASE + max(1, self.blocks) * self.block_room + (1 << 30) - 1) >> 30 if self.jobs else 0):
            cpu.mem_write(l1 + 8 * gib, struct.pack("<Q", gib << 30 | 0x401 | (3 << 2) | (3 << 8)))
        sctlr = 0x30D0180D if self.mmu_on else 0x30D00800
        if cpu.el == 2:
            tcr = 0x3510 | (1 << 31) | (1 << 23) | (2 << 16)
            cpu.sysreg_init = {"MAIR_EL2": 0xFFBB4400, "TCR_EL2": tcr, "TTBR0_EL2": l0, "CPTR_EL2": 0x33FF, "HCR_EL2": 1 << 31, "SCTLR_EL2": sctlr}
        else:
            tcr = 0x3510 | (1 << 23) | (2 << 32)
            cpu.sysreg_init = {"MAIR_EL1": 0xFFBB4400, "TCR_EL1": tcr, "TTBR0_EL1": l0, "CPACR_EL1": 3 << 20, "SCTLR_EL1": sctlr}
        for k, v in cpu.sysreg_init.items():
            cpu.set_sysreg(k, v)
        cpu.dma_windows = [(WS_ALLOC_BASE + 0x0D0000, 0x30000)]

    @property
    def state_at(self) -> int:
        """Where STATE is, whatever the processor is doing"""
        return WS_ALLOC_BASE + self.syms["WS_STATE_OFF"]

    def supervisor_entry(self, name: str) -> int:
        """Where the function `name` of metal/ begins. At its label is `mov w17, #number`, for whoever calls it from outside; the functions of metal/ call it directly.
        The code at `metal_blob` has a table of branches to all of them, whose place is in its second `adr`."""
        word = lambda at: struct.unpack_from("<I", self.efi_bytes, at)[0]
        door, blob = word(self.syms[name]), self.syms["metal_blob"]
        assert door & 0xFFE0001F == 0x52800011, f"{name} is no function of metal/"
        table = [at + ((w >> 5 & 0x7FFFF) << 2 | w >> 29 & 3) for at in range(blob, blob + 160, 4) if (w := word(at)) & 0x9F00001F == 0x10000010]
        assert len(table) == 1
        at = table[0] + 4 * (door >> 5 & 0xFFFF)
        jump = word(at)
        assert jump >> 26 == 5
        return at + 4 * ((jump & 0x3FFFFFF ^ 0x2000000) - 0x2000000)

    def resting(self) -> list[int]:
        """The connections whose request waits for a job"""
        at = self.syms.get("ST_REST")
        return [] if at is None else [i for i, since in enumerate(struct.unpack("<16Q", self.cpu.mem_read(self.state_at + at, 128))) if since]

    def _while_it_rests(self) -> None:
        """A client waits as long as its request waits for a job; the machine itself puts an end to that."""
        end = time.monotonic() + 60
        while not self.client_rx_frames and self.waits_for_rest and self.resting() and not getattr(self.cpu, "halted", False):
            require(time.monotonic() < end, "a request waits for a job without end")
            self.step_os(400_000_000)

    def _on_big_hash(self, cpu, address: int, size: int, data) -> None:
        """sha256_update(x0 = context, x1 = data, x2 = length) over much data, which Unicorn has done before.

        The image takes the SHA-256 of itself at every start: a minute of Unicorn's time, the same each time, and some tests start it twenty
        times. What its own code made of a context and data is kept in target/, under a name that covers the image, the context and the data,
        so the next start continues behind it. Nothing is computed here, and the first time is never left out. HVF runs it every time."""
        n = cpu.reg_read(UC_ARM64_REG_X2)
        if n < BIG_HASH:
            return
        at = cpu.reg_read(UC_ARM64_REG_X0)
        key = hashlib.sha256(hashlib.sha256(self.efi_bytes).digest() + cpu.mem_read(at, SHA_CONTEXT) + cpu.mem_read(cpu.reg_read(UC_ARM64_REG_X1), n)).hexdigest()
        kept = HASHED / key
        if kept.is_file():
            cpu.mem_write(at, kept.read_bytes())
            cpu.reg_write(UC_ARM64_REG_PC, cpu.reg_read(UC_ARM64_REG_LR))
        else:
            self.hashing = (at, cpu.reg_read(UC_ARM64_REG_SP), kept)

    def _on_hashed(self, cpu, address: int, size: int, data) -> None:
        if self.hashing and cpu.reg_read(UC_ARM64_REG_SP) == self.hashing[1]:
            at, _, kept = self.hashing
            self.hashing = None
            kept.parent.mkdir(parents=True, exist_ok=True)
            new = kept.with_suffix(f".{os.getpid()}")
            new.write_bytes(cpu.mem_read(at, SHA_CONTEXT))
            new.replace(kept)

    def _on_idle_delay(self, cpu: Uc, address: int, size: int, data) -> None:
        if not self.ready_reached or not self.saw_poll_since_step:
            return
        if self.wake and self.wake():
            cpu.emu_stop()
            return
        if time.monotonic() < self.idle_until:
            return
        if self.pending_rx_frames and not self.ena_ctrl & 1:
            return
        if self.waits_for_rest and self.resting():
            return
        (pending_pwr,) = struct.unpack("<I", cpu.mem_read(self.state_at + 0x0298, 4))
        if pending_pwr == 0:
            cpu.emu_stop()

    def _on_intr(self, cpu: Uc, intno: int, data) -> None:
        # Intercept ARM PSCI HVC #0 / SMC #0 call!
        fn_id = cpu.reg_read(UC_ARM64_REG_X0)
        if fn_id in (0x84000008, 0x84000009):
            self.psci_calls.append(fn_id)
            cpu.emu_stop()
            if self.backend == "unicorn":                               # which would stop before the instruction and do it once more
                cpu.reg_write(UC_ARM64_REG_PC, cpu.reg_read(UC_ARM64_REG_PC) + 4)
        elif fn_id == 0xC4000003 and self.backend == "hvf":             # CPU_ON: which, where, with what in x0
            core, entry, context = (cpu.reg_read(UC_ARM64_REG_X0 + k) for k in (1, 2, 3))
            require(0 < core < self.cores, f"processor {core:#x} shall start, which the MADT does not name")
            code = self.psci(core)
            if code is None:
                self.started.append(core)
                code = cpu.core_start(core, entry, context)
            cpu.reg_write(UC_ARM64_REG_X0, code & 0xFFFFFFFFFFFFFFFF)
        elif fn_id >> 31 & 1:
            self.other_calls.append(fn_id)

    def enforce_4level_mmu_tables(self) -> dict:
        """Check what the CPU translates with: the image's own tables, W^X, and the exact pages EL0 may touch."""
        cpu = self.cpu
        require(cpu.sysreg("SCTLR_EL1") & 0x8100D == 0x8100D, "MMU, caches, stack alignment checks and WXN are not all on")
        root = cpu.sysreg("TTBR0_EL1") & 0x0000FFFFFFFFF000
        require(root == WS_ALLOC_BASE + 0x00100000, "TTBR0_EL1 is not the image's table")
        pages = walk_tables(cpu.mem_read, root)
        count = {"rox": 0, "rwnx": 0, "mmio": 0, "dma": 0}
        user = {}
        for va, d in pages.items():
            require(va == d & 0x0000FFFFFFFFF000, f"expected an identity mapping, got {va:#x} -> {d:#x}")
            el1, el0 = page_permissions(d, False)
            kind = (d >> 2) & 7
            require(not any(p & UC_PROT_WRITE and p & UC_PROT_EXEC for p in (el1, el0)), f"page {va:#x} is writable and executable: {d:#x}")
            require(not (el1 & UC_PROT_EXEC and el0 & UC_PROT_EXEC), f"page {va:#x} is executable at both levels: {d:#x}")
            executable = (el1 | el0) & UC_PROT_EXEC
            require(kind == 1 or not executable, f"page {va:#x} is executable device or DMA memory: {d:#x}")
            count["rox" if executable else {0: "mmio", 1: "rwnx", 2: "dma"}[kind]] += 1
            if el0:
                user[va - WS_ALLOC_BASE] = el0
        rx, rw = UC_PROT_READ | UC_PROT_EXEC, UC_PROT_READ | UC_PROT_WRITE
        want = {0x201000: rx, 0x202000: rx, 0x204000: rw}
        if "program_begin" in self.syms:                # the program: its pages in the image, the kernel's checked code, its stack, its arena
            sy, image = self.syms, EFI_LOAD_BASE - WS_ALLOC_BASE
            at, room, n = sy["WS_EL0_CHECKED_OFF"], sy["WS_EL0_CHECKED_BYTES"], sy["kernel_end"] - sy["kernel_begin"]
            want |= {at + a: rx for a in range(0, room, 4096)}
            require(bytes(cpu.mem_read(WS_ALLOC_BASE + at, room)) == bytes(cpu.mem_read(EFI_LOAD_BASE + sy["kernel_begin"], n)).ljust(room, b"\0"),
                    "the code that the program calls is not the kernel's")
            want |= {image + a: rx for a in range(sy["program_begin"], sy["program_end"], 4096)}
            for what in ("WS_PRG_STACK", "WS_ARENA"):
                want |= {sy[what + "_OFF"] + a: rw for a in range(0, sy[what + "_BYTES"], 4096)}
                require(WS_ALLOC_BASE + sy[what + "_OFF"] - 4096 not in pages and WS_ALLOC_BASE + sy[what + "_OFF"] + sy[what + "_BYTES"] not in pages, "the program's memory has no guards")
        require(user == want, f"EL0 can reach more or less than its code and stack: {sorted(set(user.items()) ^ set(want.items()))[:8]}")
        for off, what in ((0, "kernel stack guard"), (0x040000, "Gen1 code"), (0x200000, "EL0 lower guard"), (0x203000, "EL0 code/stack guard"),
                          (0x205000, "EL0 stack guard"), (0x23F000, "EL0 upper guard")):
            require(WS_ALLOC_BASE + off not in pages, f"the {what} page is mapped")
        require(page_permissions(pages[WS_ALLOC_BASE + 0x080000], True) == (rx, 0), "the Gen2 kernel is not read-only and executable at EL1 alone")
        require(all(page_permissions(pages[WS_ALLOC_BASE + off], True) == (UC_PROT_READ, 0) for off in range(0x100000, 0x200000, 0x1000)), "the page tables can be written")
        if "jobs_begin" in self.syms:
            self._enforce_job_tables(pages)
        self.mmu_enforced = True
        return {
            "mapped_4k_pages": len(pages),
            "rox_pages": count["rox"],
            "rwnx_pages": count["rwnx"],
            "mmio_pages": count["mmio"],
            "dma_noncacheable_pages": count["dma"],
            "el0_pages": len(user),
            "guard_pages_unmapped": True,
            "gen1_unmapped": True,
            "gen2_strict_rox": True,
        }

    def job_blocks(self) -> list[int]:
        """The memory for jobs that has a processor of its own"""
        at, sy = self.state_at + self.syms["ST_JOB"], self.syms
        (n,) = struct.unpack("<I", self.cpu.mem_read(at + sy["JOB_BLOCKS"], 4))
        return list(struct.unpack(f"<{n}Q", self.cpu.mem_read(at + sy["JOB_BLOCK_AT"], 8 * n)))

    def _enforce_job_tables(self, kernel: dict[int, int]) -> None:
        """A job translates with other tables. They have the kernel's code, a stack, a state and a box, none of which EL0 can reach, the code of the tools and the
        job's memory, and nothing else. Another processor always has such tables, with a stack and a state of its own, its page for the test of the barriers, and nothing of the
        first one's. The kernel's own tables have the boxes, the state of the other processors, and of the rest of that memory nothing."""
        cpu, sy = self.cpu, self.syms
        at = self.state_at + sy["ST_JOB"]
        word = lambda a: struct.unpack("<Q", cpu.mem_read(a, 8))[0]  # noqa: E731
        blocks = self.job_blocks()
        root, base, arena = word(at + sy["PRG_TTBR"]), blocks[0] if blocks else word(at + sy["JOB_BASE"]), word(at + sy["JOB_ARENA_BYTES"])
        require((base != 0) == (self.jobs >= 128 and self.backend == "hvf" and self.gic != "none") and (root != 0) == (base != 0), "there is memory for jobs without tables for it, or none although the firmware has some")
        rx, rw, no = UC_PROT_READ | UC_PROT_EXEC, UC_PROT_READ | UC_PROT_WRITE, 0
        span = lambda a, n, el1, el0: {p: (el1, el0) for p in range(a, a + n, 4096)}  # noqa: E731
        image, ws, state, state_bytes = EFI_LOAD_BASE, WS_ALLOC_BASE, sy["WS_STATE_OFF"], sy["WS_NVME_OFF"] - sy["WS_STATE_OFF"]
        box = lambda m: span(m, sy["JOB_BOX_BYTES"], rw, no) if m else {}  # noqa: E731
        reach = box(base)
        for m in blocks:
            reach |= {**box(m), **span(m + sy["JOB_CPU_OFF"] + state, state_bytes, rw, no)}
        require({p: page_permissions(d, True) for p, d in kernel.items() if p >= JOBS_BASE} == reach, "the kernel's tables have more of a job's memory than the box")
        if not base:
            return
        def holds(root: int, m: int, w: int, more: dict) -> None:
            want = {**span(image, sy["program_begin"], rx, no), **span(image + sy["jobs_begin"], sy["jobs_end"] - sy["jobs_begin"], UC_PROT_READ, rx),
                    **span(w + sy["WS_STACK_BASE"], sy["WS_STACK_TOP"] - sy["WS_STACK_BASE"], rw, no), **span(ws + sy["WS_STAGE2_OFF"], state - sy["WS_STAGE2_OFF"], rx, no),
                    **span(w + state, state_bytes, rw, no), **box(m), **more,
                    **span(m + sy["JOB_STACK_OFF"], sy["JOB_STACK_BYTES"], rw, rw), **span(m + sy["JOB_ARENA_OFF"], arena, rw, rw)}
            pages = walk_tables(cpu.mem_read, root & 0x0000FFFFFFFFF000)
            require(all(p == d & 0x0000FFFFFFFFF000 for p, d in pages.items()), "a job's tables are no identity mapping")
            have = {p: page_permissions(d, True) for p, d in pages.items()}
            require(have == want, f"a job can reach more or less than its own: {[(hex(p), a) for p, a in sorted(set(have.items()) ^ set(want.items()))[:8]]}")
        holds(root, base, ws, {})
        for m in blocks:
            w = m + sy["JOB_CPU_OFF"]
            root = word(w + state + sy["CPU_TTBR"])
            require(root != 0, "there are no tables for another processor")
            holds(root, m, w, {**span(w + sy["WS_EL0_CODE_OFF"], sy["WS_EL0_CODE_BYTES"], UC_PROT_READ, rx), **span(w + sy["WS_EL0_STACK_OFF"], sy["WS_EL0_STACK_BYTES"], rw, rw)})

    @staticmethod
    def _efi_desc(kind: int, base: int, pages: int, attr: int) -> bytes:
        return struct.pack("<IIQQQQ", kind, 0, base, 0, pages, attr) + b"\x00" * 8

    def _memory_map(self) -> bytes:
        wb, rt = 8, 1 << 63
        return b"".join(
            self._efi_desc(*d)
            for d in (
                (11, UART_MMIO, 16, 1),
                (2, WS_ALLOC_BASE, WS_ALLOC_SIZE >> 12, wb),
                (4, UEFI_MEM_BASE, 0x80, wb),
                (5, RT_CODE, 1, wb | rt),
                (6, RT_DATA, 1, wb | rt),
                (4, RT_DATA + 0x1000, 0x7E, wb),
                (1, EFI_LOAD_BASE, self.efi_map_sz >> 12, wb),
            )
        )

    def _var_key(self, op: str, name_ptr: int, guid_ptr: int) -> tuple[int, tuple[bytes, str]]:
        if self.nvram is None:
            return EFI_UNSUPPORTED, (b"", "")
        if self.nvram_faults.get(op):
            return self.nvram_faults[op], (b"", "")
        raw = bytearray()
        while True:
            ch = bytes(self.cpu.mem_read(name_ptr + len(raw), 2))
            if ch == b"\x00\x00":
                break
            raw += ch
        return 0, (bytes(self.cpu.mem_read(guid_ptr, 16)), raw.decode("utf-16-le"))

    def _on_uefi_call(self, cpu: Uc, address: int, size: int, data) -> None:
        name = self.trampolines.get(address)
        if not name:
            return
        if self.exited_boot_services:
            require(name.startswith("RT."), f"UEFI call {name} invoked after ExitBootServices!")
            if self.runtime == "error":
                cpu.reg_write(UC_ARM64_REG_X0, EFI_UNSUPPORTED)
                return
        x0 = cpu.reg_read(UC_ARM64_REG_X0)
        x1 = cpu.reg_read(UC_ARM64_REG_X1)
        x2 = cpu.reg_read(UC_ARM64_REG_X2)
        x3 = cpu.reg_read(UC_ARM64_REG_X3)
        x4 = cpu.reg_read(UC_ARM64_REG_X4)

        if name == "ConOut.OutputString":
            chars = []
            off = 0
            while True:
                (ch,) = struct.unpack("<H", cpu.mem_read(x1 + off, 2))
                if ch == 0:
                    break
                chars.append(chr(ch))
                off += 2
            self.uefi_out.append("".join(chars))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.SetWatchdogTimer":
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.AllocatePages":
            pages = cpu.reg_read(UC_ARM64_REG_X2)
            if cpu.reg_read(UC_ARM64_REG_X1) == 1:              # code: the workspace, which comes first
                base, room = WS_ALLOC_BASE, WS_ALLOC_SIZE >> 12
            else:                                               # data: memory for jobs, not at a multiple of 2 MiB
                base, room = JOBS_BASE + 0x101000 + self.blocks_given * self.block_room, (self.jobs << 8) + 512 if self.jobs and self.blocks_given < max(1, self.blocks) else 0
                self.blocks_given += pages <= room
            if pages <= room:
                cpu.mem_write(x3, struct.pack("<Q", base))
            cpu.reg_write(UC_ARM64_REG_X0, 0 if pages <= room else EFI_OUT_OF_RESOURCES)
        elif name == "BS.LocateHandleBuffer":
            guid = bytes(cpu.mem_read(x1, 16))
            if guid == GUID_BLOCK_IO:
                if not self.block_io:
                    cpu.reg_write(UC_ARM64_REG_X0, EFI_NOT_FOUND)
                    return
                cpu.mem_write(x3, struct.pack("<Q", 1))
                cpu.mem_write(x4, struct.pack("<Q", self.blk_hbuf))
            else:
                cpu.mem_write(x3, struct.pack("<Q", 2))
                cpu.mem_write(x4, struct.pack("<Q", self.hbuf_addr))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.HandleProtocol":
            guid = bytes(cpu.mem_read(x1, 16))
            proto_ptr = self.blk_proto if guid == GUID_BLOCK_IO else self.pci_handles[x0][1]
            cpu.mem_write(x2, struct.pack("<Q", proto_ptr))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.LocateProtocol":
            if bytes(cpu.mem_read(x0, 16)) == GUID_RNG and self.rng != "absent":
                cpu.mem_write(x2, struct.pack("<Q", self.rng_proto))
                cpu.reg_write(UC_ARM64_REG_X0, 0)
            else:
                cpu.reg_write(UC_ARM64_REG_X0, EFI_NOT_FOUND)
        elif name == "BS.FreePool":
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "Rng.GetRNG":
            if self.rng == "error":
                cpu.reg_write(UC_ARM64_REG_X0, EFI_DEVICE_ERROR)
                return
            cpu.mem_write(x3, b"\x00" * x2 if self.rng == "constant" else secrets.token_bytes(x2))
            self.rng_bytes_served += x2
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "RT.GetTime":
            t = self.clock and time.gmtime(self.clock() if callable(self.clock) else self.clock)
            if t:                                       # EFI_TIME, UTC
                cpu.mem_write(x0, struct.pack("<HBBBBBBIhBB", t.tm_year, t.tm_mon, t.tm_mday, t.tm_hour, t.tm_min, t.tm_sec, 0, 0, 0, 0, 0))
            cpu.reg_write(UC_ARM64_REG_X0, 0 if t else EFI_DEVICE_ERROR)
        elif name == "RT.GetVariable":
            # (Name*, Guid*, Attributes*, DataSize*, Data*)
            status, key = self._var_key("get", x0, x1)
            if status == 0 and key not in self.nvram:
                status = EFI_NOT_FOUND
            if status == 0:
                attrs, value = self.nvram[key]
                if self.exited_boot_services and not attrs & 4:
                    cpu.reg_write(UC_ARM64_REG_X0, EFI_NOT_FOUND)
                    return
                (room,) = struct.unpack("<Q", cpu.mem_read(x3, 8))
                cpu.mem_write(x3, struct.pack("<Q", len(value)))
                if room < len(value):
                    status = EFI_BUFFER_TOO_SMALL
                else:
                    cpu.mem_write(x4, value)
                    if x2:
                        cpu.mem_write(x2, struct.pack("<I", attrs))
            cpu.reg_write(UC_ARM64_REG_X0, status)
        elif name == "RT.SetVariable":
            # (Name*, Guid*, Attributes, DataSize, Data*)
            status, key = self._var_key("set", x0, x1)
            if status == 0 and self.exited_boot_services and (x2 & 5 != 5 or not self.nvram.get(key, (4, b""))[0] & 4):
                status = EFI_INVALID_PARAMETER       # after ExitBootServices only NV+RT variables can be written
            if status == 0:
                value = bytes(cpu.mem_read(x4, x3)) if x3 else b""
                self.nvram_writes.append((key[1], x2 & 0xFFFFFFFF, value))
                if self.journal is not None:
                    self.journal.append(("var", key, x2 & 0xFFFFFFFF, value))
                if value:
                    self.nvram[key] = (x2 & 0xFFFFFFFF, value)
                else:
                    self.nvram.pop(key, None)
            cpu.reg_write(UC_ARM64_REG_X0, status)
        elif name == "BlockIo.ReadBlocks":
            # (This, MediaId, LBA, BufferSize, Buffer*)
            end = x2 * 512 + x3
            if x1 & 0xFFFFFFFF != 7 or x3 % 512 or end > self.nvme_nsze * 512 or end > len(self.disk):
                cpu.reg_write(UC_ARM64_REG_X0, EFI_INVALID_PARAMETER)
                return
            cpu.mem_write(x4, bytes(self.disk[x2 * 512 : end]))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "PciIo.Pci.Read":
            dev = self.pciio_owner[x0]
            dwords = [0] * 16
            if dev == "ena":
                dwords[0] = (0xEC20 << 16) | 0x1D0F
                dwords[1] = 0x00100006
                dwords[2] = 0x02000000
                dwords[4] = ENA_MMIO | 0x4
                dwords[6] = ENA_MEM | 0x8 if self.bar_len["ena_mem"] else 0
            else:
                dwords[0] = (0x8061 << 16) | 0x1D0F
                dwords[1] = 0x00100006
                dwords[2] = 0x01080200
                dwords[4] = NVME_MMIO | 0x4
            start_dw = x2 // 4
            buf = b"".join(struct.pack("<I", dwords[start_dw + i]) for i in range(x3))
            cpu.mem_write(x4, buf)
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name in ("PciIo.Pci.Write", "PciIo.Attributes"):
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "PciIo.GetLocation":
            dev = self.pciio_owner[x0]
            bus, slot = (0, 5) if dev == "ena" else (0, 4)
            cpu.mem_write(x1, struct.pack("<Q", 0))
            cpu.mem_write(x2, struct.pack("<Q", bus))
            cpu.mem_write(x3, struct.pack("<Q", slot))
            cpu.mem_write(x4, struct.pack("<Q", 0))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "PciIo.GetBarAttributes":
            dev = self.pciio_owner[x0]
            if (dev, x1) in self.bar_silent:
                cpu.reg_write(UC_ARM64_REG_X0, EFI_UNSUPPORTED)
                return
            desc_addr = self.bar_descs[dev]
            bar_idx = x1
            mmio_base = (ENA_MMIO if dev == "ena" else NVME_MMIO) if bar_idx == 0 else 0
            mmio_len = self.bar_len[dev] if bar_idx == 0 else 0
            if dev == "ena" and bar_idx == 2 and self.bar_len["ena_mem"]:
                mmio_base, mmio_len = ENA_MEM, self.bar_len["ena_mem"]
            desc = bytearray(46)
            desc[0] = 0x8A
            struct.pack_into("<H", desc, 1, 43)
            struct.pack_into("<Q", desc, 14, mmio_base)
            struct.pack_into("<Q", desc, 38, mmio_len)
            cpu.mem_write(desc_addr, bytes(desc))
            cpu.mem_write(x3, struct.pack("<Q", desc_addr))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.GetMemoryMap":
            mmap = self._memory_map()
            (room,) = struct.unpack("<Q", cpu.mem_read(x0, 8))
            cpu.mem_write(x0, struct.pack("<Q", len(mmap)))
            if room < len(mmap):
                cpu.reg_write(UC_ARM64_REG_X0, EFI_BUFFER_TOO_SMALL)
                return
            cpu.mem_write(x1, mmap)
            cpu.mem_write(x2, struct.pack("<Q", 0xAD4A2027))
            cpu.mem_write(x3, struct.pack("<Q", 48))
            cpu.mem_write(x4, struct.pack("<I", 1))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.ExitBootServices":
            require(x1 == 0xAD4A2027, "wrong ExitBootServices MapKey")
            self.exited_boot_services = True
            if self.runtime == "fault":              # firmware that touches memory the OS was never told about
                bad = 0x10000009 | (0x40000 << 5)    # adr x9, . - 1 MiB
                self.cpu.mem_write(RT_CODE + 0x40, struct.pack("<I", bad))
            cpu.reg_write(UC_ARM64_REG_X0, 0)

    def _on_uart_read(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        if addr == UART_MMIO + 0x18:
            cpu.mem_write(addr, struct.pack("<I", 0))

    def _on_uart_write(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        if addr == UART_MMIO:
            self.uart_out.append(value & 0xFF)
            if self.corrupt and self.uart_out == b"F":
                cpu.emu_stop()
            elif self.stop_on_ready and b"[PORTAL] LIVE TLS13=:443" in self.uart_out and self.uart_out.endswith(b"\n"):
                self.ready_reached = True
                cpu.emu_stop()

    def _dma_note(self, addr: int, size: int) -> None:
        if self.dma_log is not None:
            self.dma_log.update(range(addr & ~0xFFF, addr + size, 4096))

    def _dma_read(self, addr: int, size: int) -> bytearray:
        self._dma_note(addr, size)
        return self.cpu.mem_read(addr, size)

    def _dma_write(self, addr: int, data: bytes) -> None:
        self._dma_note(addr, len(data))
        self.cpu.mem_write(addr, data)

    def _on_nvme_read(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        off = addr - NVME_MMIO
        if off == 0x00:
            cpu.mem_write(addr, struct.pack("<Q", self.nvme_cap))
        elif off == 0x14:
            cpu.mem_write(addr, struct.pack("<I", self.nvme_cc))
        elif off == 0x1C:
            cpu.mem_write(addr, struct.pack("<I", self.nvme_csts))

    def _on_nvme_write(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        off = addr - NVME_MMIO
        if off == 0x14:
            self.nvme_cc = value & 0xFFFFFFFF
            self.nvme_csts = 1 if (self.nvme_cc & 1) or self.nvme_stuck else 0
            if not (self.nvme_cc & 1):
                self.nvme_acq_tail = 0
                self.nvme_acq_phase = 1
                self.nvme_iocq_tail = 0
                self.nvme_iocq_phase = 1
        elif off == 0x24:
            self.nvme_depth["admin"] = (value & 0xFFF) + 1
        elif off == 0x28:
            self.nvme_asq = value
        elif off == 0x30:
            self.nvme_acq = value
        elif off == 0x1000:
            depth = self.nvme_depth["admin"]
            slot = (value - 1) % depth
            sqe = bytes(self._dma_read(self.nvme_asq + slot * 64, 64))
            cdw0, nsid = struct.unpack_from("<II", sqe, 0)
            prp1 = struct.unpack_from("<Q", sqe, 24)[0]
            opc = cdw0 & 0xFF
            status = 0
            if opc == 0x06:
                ident = bytearray(4096)
                cns = sqe[40]
                if cns == 1:                         # controller: MDTS 32 pages, one namespace, volatile write cache
                    ident[77] = 5
                    struct.pack_into("<I", ident, 516, 1)
                    ident[525] = 1 if self.nvme_vwc else 0
                elif nsid == 1:
                    struct.pack_into("<QQQ", ident, 0, self.nvme_nsze, self.nvme_nsze, self.nvme_nsze)
                    struct.pack_into("<I", ident, 128, self.nvme_lba_format)
                else:
                    status = 0x0B
                self._dma_write(prp1, bytes(ident))
            elif opc == 0x05:
                self.nvme_iocq = prp1
                self.nvme_iocq_tail, self.nvme_iocq_phase = 0, 1
                self.nvme_depth["io"] = (struct.unpack_from("<I", sqe, 40)[0] >> 16) + 1
            elif opc == 0x01:
                self.nvme_iosq = prp1
            self._nvme_complete("admin", {"sqhd": (slot + 1) % depth, "sqid": 0, "cid": (cdw0 >> 16) & 0xFFFF, "status": status}, sqe)
        elif off == 0x1008:
            depth = self.nvme_depth["io"]
            slot = (value - 1) % depth
            sqe = bytes(self._dma_read(self.nvme_iosq + slot * 64, 64))
            cdw0 = struct.unpack_from("<I", sqe, 0)[0]
            prp1 = struct.unpack_from("<Q", sqe, 24)[0]
            slba = struct.unpack_from("<Q", sqe, 40)[0]
            cdw12 = struct.unpack_from("<I", sqe, 48)[0]
            opc = cdw0 & 0xFF
            nlb = 0 if opc == 0 else (cdw12 & 0xFFFF) + 1
            self.nvme_log.append((opc, slba, nlb))
            status = (self.nvme_io_fault(opc, slba, nlb) or 0) if self.nvme_io_fault else 0
            if not status and opc in (1, 2) and slba + nlb > self.nvme_nsze:
                status = 0x80                        # LBA Out of Range
            if not status:
                if opc == 0x02:
                    self._dma_write(prp1, b"".join(self._sector(slba + i) for i in range(nlb)))
                elif opc == 0x01:
                    data = bytes(self._dma_read(prp1, nlb * 512))
                    if self.journal is not None:
                        self.journal.append(("write", slba, data))
                    for i in range(nlb):
                        self.nvme_cache[slba + i] = data[i * 512 : (i + 1) * 512]
                    if not self.nvme_vwc or cdw12 & (1 << 30):    # no cache, or Force Unit Access
                        self._nvme_flush(range(slba, slba + nlb))
                elif opc == 0x00:
                    self._nvme_flush(list(self.nvme_cache))
                    if self.journal is not None:
                        self.journal.append(("flush",))
                else:
                    status = 0x01
            self._nvme_complete("io", {"sqhd": (slot + 1) % depth, "sqid": 1, "cid": (cdw0 >> 16) & 0xFFFF, "status": status}, sqe)

    def _sector(self, lba: int) -> bytes:
        return self.nvme_cache.get(lba) or bytes(self.disk[lba * 512 : lba * 512 + 512]).ljust(512, b"\x00")

    def _nvme_flush(self, lbas) -> None:
        for lba in lbas:
            data = self.nvme_cache.pop(lba, None)
            if data is not None:
                self.disk[lba * 512 : lba * 512 + 512] = data

    def power_cut(self) -> bytearray:
        """The disk as the next boot finds it when power is lost now: unflushed writes are gone."""
        self.nvme_cache.clear()
        return self.disk

    def _nvme_complete(self, queue: str, cqe: dict, sqe: bytes) -> None:
        posted = self.nvme_cqe_fault(queue, dict(cqe), sqe) if self.nvme_cqe_fault else None
        for c in [cqe] if posted is None else posted:
            self.nvme_post(queue, **c)

    def nvme_post(self, queue: str, sqhd: int, sqid: int, cid: int, status: int = 0, phase: int | None = None) -> None:
        """Post one completion. `status` is the 15-bit NVMe status field; `phase` overrides the correct phase bit."""
        pre = "nvme_acq" if queue == "admin" else "nvme_iocq"
        base, tail, ph = getattr(self, pre), getattr(self, pre + "_tail"), getattr(self, pre + "_phase")
        self.cpu.mem_write(base + tail * 16, struct.pack("<IIHHHH", 0, 0, sqhd, sqid, cid, (status << 1) | (ph if phase is None else phase)))
        depth = self.nvme_depth[queue]
        setattr(self, pre + "_tail", (tail + 1) % depth)
        if tail == depth - 1:
            setattr(self, pre + "_phase", ph ^ 1)

    def _ena_reg_val(self, off: int) -> int:
        if off == 0x00:
            return 0x0200
        if off == 0x08:
            return (48 << 8) | (5 << 1)
        if off == 0x58:
            return self.ena_stat
        return 0

    def _on_ena_read(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        cpu.mem_write(addr, struct.pack("<I", 0xFFFFFFFF))

    def _ena_error(self, what: str) -> None:
        if len(self.ena_errors) < 32:
            self.ena_errors.append(what)

    def _on_ena_mem_write(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        off = addr - ENA_MEM
        lo = self.ena_dev["llq_off"]
        if not self.ena_llq or not lo <= off <= lo + 32 * 128 - size:
            self._ena_error(f"write of {size} bytes at {off:#x} of the memory BAR, outside the queue")

    def _on_ena_write(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        off = addr - ENA_MMIO
        val = value & 0xFFFFFFFF
        if off + size > self.bar_len["ena"]:
            self._ena_error(f"write at {off:#x}, beyond the end of the register BAR")
        if off == 0x60:
            self.ena_mmio_resp_lo = val
        elif off == 0x64:
            self.ena_mmio_resp_hi = val
        elif off == 0x5C:
            req_id = val & 0xFFFF
            reg_off = (val >> 16) & 0xFFFF
            resp_addr = (self.ena_mmio_resp_hi << 32) | self.ena_mmio_resp_lo
            self._dma_write(resp_addr, struct.pack("<HHI", req_id, reg_off, self._ena_reg_val(reg_off)))
        elif off == 0x54:
            self.ena_ctrl = val
            self.ena_stat = 0x09 if (val & 1) else 0x01
            if val & 1:                              # reset: every queue is gone and all DMA stops
                self.ena_acq_tail = 0
                self.ena_acq_phase = 1
                self.ena_tx_cq_tail = 0
                self.ena_tx_cq_phase = 1
                self.ena_tx_sq_head = 0
                self.ena_rx_cq_tail = 0
                self.ena_rx_cq_phase = 1
                self.ena_rx_sq_head = 0
                self.ena_rx_sq_tail = 0
                self.ena_tx_sq_base = self.ena_rx_sq_base = 0
                self.ena_llq = False
                self.ena_tx_held.clear()
                self.ena_rx_held.clear()
                self.ena_rx_ring.clear()
        elif off == 0x10:
            self.ena_aq_base = (self.ena_aq_base & 0xFFFFFFFF00000000) | val
        elif off == 0x14:
            self.ena_aq_base = (self.ena_aq_base & 0xFFFFFFFF) | (val << 32)
        elif off == 0x20:
            self.ena_acq_base = (self.ena_acq_base & 0xFFFFFFFF00000000) | val
        elif off == 0x24:
            self.ena_acq_base = (self.ena_acq_base & 0xFFFFFFFF) | (val << 32)
        elif off == 0x2C:
            self._ena_admin(val)
        elif off == self.ena_dev["tx_db"] and self.ena_tx_sq_base | self.ena_llq:
            self._ena_tx(val)
            self._deliver_pending_rx()
        elif off == self.ena_dev["rx_db"] and self.ena_rx_sq_base:
            self._ena_rx_posted(val)
            self._deliver_pending_rx()
        elif off not in (0x18, 0x28, 0x34, 0x38, 0x3C):
            self._ena_error(f"write of {val:#x} to register {off:#x}, which is no doorbell")

    def _ena_admin(self, val: int) -> None:
        if self.ena_ctrl & 1:
            self._ena_error("an admin command while the device is held in reset")
            return
        slot = (val - 1) & 15
        cmd = bytes(self._dma_read(self.ena_aq_base + slot * 64, 64))
        cmd_id = struct.unpack_from("<H", cmd, 0)[0] & 0x0FFF
        opcode, feature = cmd[2], 0
        self.ena_admin_log.append(opcode)
        rsp = bytearray(64)
        struct.pack_into("<HBBHH", rsp, 0, cmd_id, 0, self.ena_acq_phase, 0, (slot + 1) & 15)
        if opcode == 8:
            feature = cmd[17]
            if feature == 1:
                struct.pack_into("<IIIIII", rsp, 8, 1, 2, 16 if self.bar_len["ena_mem"] else 0, 0, 48, 48)
                rsp[32:38] = self.ena_dev["mac"]
                struct.pack_into("<I", rsp, 40, 1500)
            elif feature == 4:
                queues, depth, header, entry, descs, stride, accel, burst = self.ena_dev["llq"]
                struct.pack_into("<IIHHHHHHHHHHHH", rsp, 8, queues, depth, header, 0, entry, 0, descs, 0, stride, 0, 0, 0, accel, burst)
        elif opcode == 9:
            feature = cmd[17]
        elif opcode == 3:
            words = cmd[5]
            cq_addr = struct.unpack_from("<I", cmd, 12)[0] | (struct.unpack_from("<H", cmd, 16)[0] << 32)
            if words == 2:
                self.ena_tx_cq_base = cq_addr
                cq_id, depth = 0, self.ena_dev["tx_cq_depth"]
            else:
                self.ena_rx_cq_base = cq_addr
                cq_id, depth = 1, self.ena_dev["rx_cq_depth"]
            struct.pack_into("<HHIII", rsp, 8, cq_id, depth, 0, 0, 0)
        elif opcode == 1:
            direction = feature = cmd[4] >> 5
            sq_addr = struct.unpack_from("<I", cmd, 12)[0] | (struct.unpack_from("<H", cmd, 16)[0] << 32)
            if direction == 1:
                self.ena_llq = cmd[6] & 15 == 3
                self.ena_tx_sq_base = sq_addr
                struct.pack_into("<HHII", rsp, 8, 0, 0, self.ena_dev["tx_db"], self.ena_dev["llq_off"])
            else:
                self.ena_rx_sq_base = sq_addr
                struct.pack_into("<HHI", rsp, 8, 1, 0, self.ena_dev["rx_db"])
        posted = self.ena_admin_fault(opcode, feature, bytearray(rsp)) if self.ena_admin_fault else None
        for r in [rsp] if posted is None else posted:
            self.ena_post_admin(bytes(r))

    def ena_post_admin(self, rsp: bytes) -> None:
        self._dma_write(self.ena_acq_base + self.ena_acq_tail * 64, rsp)
        self.ena_acq_tail = (self.ena_acq_tail + 1) & 15
        if self.ena_acq_tail == 0:
            self.ena_acq_phase ^= 1

    def _ena_tx(self, val: int) -> None:
        if (val - self.ena_tx_sq_head) & 0xFFFF > 32:
            self._ena_error(f"TX doorbell {val:#x} moves more than one ring ahead of {self.ena_tx_sq_head:#x}")
            return
        while self.ena_tx_sq_head != val & 0xFFFF:
            idx = self.ena_tx_sq_head & 31
            header = b""
            if self.ena_llq:
                entry = bytes(self.cpu.mem_read(ENA_MEM + self.ena_dev["llq_off"] + idx * 128, 128))
                desc = entry[16:32]
                header = entry[32 : 32 + (struct.unpack_from("<I", desc, 12)[0] >> 24)]
            else:
                desc = bytes(self._dma_read(self.ena_tx_sq_base + idx * 16, 16))
            len_ctrl, meta_ctrl, addr_lo, addr_hi_hdr = struct.unpack("<IIII", desc)
            plen = len_ctrl & 0xFFFF
            req_id = ((meta_ctrl >> 22) & 0x3FF) | (((len_ctrl >> 16) & 0x3F) << 10)
            paddr = addr_lo | ((addr_hi_hdr & 0xFFFF) << 32)
            if req_id in self.ena_tx_held:
                self._ena_error(f"TX request id {req_id} used again before its completion")
            self.ena_tx_held.add(req_id)
            frame = header + (bytes(self._dma_read(paddr, plen)) if plen else b"")
            self.ena_tx_sq_head = (self.ena_tx_sq_head + 1) & 0xFFFF
            cqe = {"req_id": req_id, "status": 0}
            posted = self.ena_tx_fault(dict(cqe)) if self.ena_tx_fault else None
            for c in [cqe] if posted is None else posted:
                self.ena_post_tx(**c)
            if self.tx_log is not None:
                self.tx_log.append(frame)
            self._vpc_handle_egress(frame)

    def ena_post_tx(self, req_id: int, status: int = 0, flags: int = 0) -> None:
        self.ena_tx_held.discard(req_id)
        cqe = struct.pack("<HBBHH", req_id & 0xFFFF, status, flags & ~1 | self.ena_tx_cq_phase, 0, self.ena_tx_sq_head)
        self._dma_write(self.ena_tx_cq_base + self.ena_tx_cq_tail * 8, cqe)
        self.ena_tx_cq_tail = (self.ena_tx_cq_tail + 1) & 31
        if self.ena_tx_cq_tail == 0:
            self.ena_tx_cq_phase ^= 1

    def _ena_rx_posted(self, val: int) -> None:
        if (val - self.ena_rx_sq_tail) & 0xFFFF > 32:
            self._ena_error(f"RX doorbell {val:#x} moves more than one ring ahead of {self.ena_rx_sq_tail:#x}")
            return
        while self.ena_rx_sq_tail != val & 0xFFFF:
            desc = bytes(self._dma_read(self.ena_rx_sq_base + (self.ena_rx_sq_tail & 31) * 16, 16))
            max_len, _, _, req_id, _, addr_lo, addr_hi, _ = struct.unpack("<HBBHHIHH", desc)
            if req_id in self.ena_rx_held:
                self._ena_error(f"RX buffer {req_id} posted while the device still holds it")
            self.ena_rx_held[req_id] = (addr_lo | addr_hi << 32, max_len)
            self.ena_rx_ring.append(req_id)
            self.ena_rx_sq_tail = (self.ena_rx_sq_tail + 1) & 0xFFFF

    def inject_rx_frame(self, frame: bytes) -> None:
        self.pending_rx_frames.append(frame)
        self._deliver_pending_rx()

    def _deliver_pending_rx(self) -> None:
        while self.pending_rx_frames and self.ena_rx_ring:
            frame = self.pending_rx_frames.pop(0)
            req_id = self.ena_rx_ring.pop(0)
            paddr, max_len = self.ena_rx_held.pop(req_id)
            data = frame[:max_len]
            self._dma_write(paddr, data)
            self.ena_rx_sq_head = (self.ena_rx_sq_head + 1) & 0xFFFF
            cqe = {"flags": (1 << 30) | (1 << 27) | (1 << 26), "len": len(data), "req_id": req_id, "offset": 0}
            posted = self.ena_rx_fault(dict(cqe)) if self.ena_rx_fault else None
            for c in [cqe] if posted is None else posted:
                self.ena_post_rx(**c)

    def ena_post_rx(self, flags: int, len: int, req_id: int, offset: int = 0) -> None:
        status = (flags & ~(1 << 24)) | (self.ena_rx_cq_phase << 24)
        cqe = struct.pack("<IHHIHBB", status & 0xFFFFFFFF, len & 0xFFFF, req_id & 0xFFFF, 0, 0, offset & 0xFF, 0)
        self._dma_write(self.ena_rx_cq_base + self.ena_rx_cq_tail * 16, cqe)
        self.ena_rx_cq_tail = (self.ena_rx_cq_tail + 1) & 31
        if self.ena_rx_cq_tail == 0:
            self.ena_rx_cq_phase ^= 1

    def run_for(self, seconds: float) -> None:
        """Let the idle kernel run on: its timers follow the clock of the CPU."""
        self.idle_until = time.monotonic() + seconds
        self.step_os(int((seconds + 1) * 2_000_000_000))

    def _vpc_deliver(self, what: str, reply: bytes) -> None:
        frames = self.vpc_fault(what, reply) if self.vpc_fault else None
        for frame in [reply] if frames is None else frames:
            self.inject_rx_frame(frame)

    def _vpc_handle_egress(self, frame: bytes) -> None:
        if len(frame) < 14:
            return
        ethertype = struct.unpack_from(">H", frame, 12)[0]
        if ethertype == 0x86DD:  # IPv6
            self.client_rx_frames.append(frame)
            return
        if ethertype == 0x0806 and len(frame) >= 42:
            oper = struct.unpack_from(">H", frame, 20)[0]
            sip = struct.unpack_from(">I", frame, 28)[0]
            tip = struct.unpack_from(">I", frame, 38)[0]
            if oper == 1 and tip == GW_IP:
                reply = (
                    OUR_MAC
                    + GW_MAC
                    + struct.pack(">H", 0x0806)
                    + struct.pack(">HHBBH", 1, 0x0800, 6, 4, 2)
                    + GW_MAC
                    + struct.pack(">I", GW_IP)
                    + OUR_MAC
                    + struct.pack(">I", sip)
                )
                self._vpc_deliver("arp", reply)
            elif oper == 2:
                self.client_rx_frames.append(frame)
            return
        if ethertype != 0x0800 or len(frame) < 34:
            return
        ihl = (frame[14] & 0x0F) * 4
        tot_len = struct.unpack_from(">H", frame, 16)[0]
        proto = frame[23]
        src_ip, dst_ip = struct.unpack_from(">II", frame, 26)
        ip_payload = frame[14 + ihl : 14 + tot_len]

        if proto == 17 and len(ip_payload) >= 248:
            sport, dport = struct.unpack_from(">HH", ip_payload, 0)
            if sport == 68 and dport == 67:
                bootp = ip_payload[8:]
                xid = struct.unpack_from(">I", bootp, 4)[0]
                opts = bootp[240:]
                mtype, i = 0, 0
                while i < len(opts) and opts[i] != 255:
                    if opts[i] == 0:
                        i += 1
                        continue
                    code, olen = opts[i], opts[i + 1]
                    if code == 53:
                        mtype = opts[i + 2]
                    i += 2 + olen
                if mtype in (1, 3):
                    reply_type = 2 if mtype == 1 else 5
                    rep = bytearray(240)
                    rep[0], rep[1], rep[2] = 2, 1, 6
                    struct.pack_into(">I", rep, 4, xid)
                    struct.pack_into(">I", rep, 16, OUR_IP)
                    rep[28:34] = OUR_MAC
                    rep[236:240] = b"\x63\x82\x53\x63"
                    ropts = (
                        bytes([53, 1, reply_type])
                        + bytes([54, 4])
                        + struct.pack(">I", GW_IP)
                        + bytes([1, 4])
                        + struct.pack(">I", SUBNET_MASK)
                        + bytes([3, 4])
                        + struct.pack(">I", GW_IP)
                        + b"\xff"
                    )
                    udp_body = bytes(rep) + ropts
                    udp_hdr = struct.pack(">HHHH", 67, 68, 8 + len(udp_body), 0)
                    self._vpc_deliver("offer" if mtype == 1 else "ack", build_ip4_pkt(GW_MAC, OUR_MAC, GW_IP, 0xFFFFFFFF, 17, udp_hdr + udp_body))
                return

        if proto == 6 and dst_ip == IMDS_IP and len(ip_payload) >= 20:
            sport, _, seq, _, off_b, flags = struct.unpack_from(">HHIIBB", ip_payload, 0)
            thlen = (off_b >> 4) * 4
            tdata = ip_payload[thlen:]
            if flags & 0x02:
                self.imds_sport = sport
                self.imds_peer_seq = (seq + 1) & 0xFFFFFFFF
                synack = build_tcp_pkt(GW_MAC, OUR_MAC, IMDS_IP, src_ip, 80, sport, self.imds_seq, self.imds_peer_seq, 0x12)
                self.imds_seq += 1
                self._imds_deliver("SYN", synack)
            elif tdata:
                self.imds_peer_seq = (seq + len(tdata)) & 0xFFFFFFFF
                req_text = tdata.decode("latin-1")
                if req_text.startswith("PUT /latest/api/token "):
                    body = IMDS_TOKEN.encode("ascii")
                    status = "200 OK"
                elif req_text.startswith("GET /latest/meta-data/instance-id "):
                    require(f"X-aws-ec2-metadata-token: {IMDS_TOKEN}" in req_text, "missing IMDSv2 token")
                    body = INSTANCE_ID.encode("ascii")
                    status = "200 OK"
                elif req_text.startswith("GET /latest/user-data "):
                    if self.user_data is not None:
                        body = self.user_data
                        status = "200 OK"
                    else:
                        body = b"not found"
                        status = "404 Not Found"
                else:
                    body = b"bad"
                    status = "400 Bad Request"
                http_resp = f"HTTP/1.1 {status}\r\nContent-Length: {len(body)}\r\nConnection: close\r\n\r\n".encode("ascii") + body
                pkt = build_tcp_pkt(GW_MAC, OUR_MAC, IMDS_IP, src_ip, 80, sport, self.imds_seq, self.imds_peer_seq, 0x19, http_resp)
                self.imds_seq += len(http_resp) + 1
                self._imds_deliver(req_text, pkt)
            return

        self.client_rx_frames.append(frame)

    def _imds_deliver(self, request: str, reply: bytes) -> None:
        frames = self.imds_fault(request, reply) if self.imds_fault else None
        for frame in [reply] if frames is None else frames:
            self.inject_rx_frame(frame)

    def boot(self) -> str:
        entry = EFI_LOAD_BASE + 0x1000
        # On Unicorn this is ten minutes (COUNTED in tools/uc_cpu.py). The first start of an image takes its SHA-256, 40 seconds on a fast processor that has
        # nothing else to do. Cut off, it keeps nothing for the next start (_on_big_hash), which is then as slow: on GitHub dozens of tests failed like that.
        self.cpu.emu_start(entry, UEFI_MEM_BASE + 0xFF000, count=6_000_000_000 if self.backend == "unicorn" else 1_000_000_000)
        return self.uart_out.decode("latin-1")

    def step_os(self, instructions: int = 1_500_000) -> None:
        with self.busy:
            pc = self.cpu.reg_read(UC_ARM64_REG_PC)
            self.stop_on_ready = False
            self.saw_poll_since_step = False
            self.cpu.emu_start(pc, UEFI_MEM_BASE + 0xFF000, count=instructions)

    def call(self, *args, **kw) -> int:
        with self.busy:
            return self._call(*args, **kw)

    def _call(self, name: str, *args: int, count: int = 1_000_000_000) -> int:
        """Call one assembly function of the idle kernel, on its stack, and return x0."""
        cpu, back = self.cpu, EFI_LOAD_BASE + 0x1000        # _start: nothing jumps there
        regs = [UC_ARM64_REG_X0 + i for i in range(29)] + [UC_ARM64_REG_X29, UC_ARM64_REG_LR, UC_ARM64_REG_SP, UC_ARM64_REG_PC, UC_ARM64_REG_NZCV]     # it may stand between a comparison and its jump
        saved = [cpu.reg_read(r) for r in regs]
        for i, a in enumerate(args):
            cpu.reg_write(UC_ARM64_REG_X0 + i, a)
        cpu.reg_write(UC_ARM64_REG_X0 + 19, self.state_at)      # what assembly expects; compiled code uses these two for its own values
        cpu.reg_write(UC_ARM64_REG_X0 + 20, struct.unpack("<Q", cpu.mem_read(self.state_at + 0x3E00, 8))[0])      # CPU_X20
        cpu.reg_write(UC_ARM64_REG_LR, back)
        self.saw_poll_since_step = False            # a delay inside the function is not the idle loop
        self.stop_on_ready = False
        cpu.emu_start(EFI_LOAD_BASE + self.syms[name], back, count=count)
        if cpu.halted:
            return -1                               # the kernel stopped the machine; its console says why
        require(cpu.reg_read(UC_ARM64_REG_PC) == back and cpu.reg_read(UC_ARM64_REG_SP) == saved[31], f"{name} did not return")
        out = cpu.reg_read(UC_ARM64_REG_X0)
        self.call_x1 = cpu.reg_read(UC_ARM64_REG_X0 + 1)    # the second result of functions that have one
        for r, v in zip(regs, saved):
            cpu.reg_write(r, v)
        return out

    def _client_segments(self, port: int, sport: int):
        """Take the frames sent so far; yield (sequence number, flags, payload) of those that belong to this connection.

        A slow host lets the kernel's timers run out, so segments of earlier connections still arrive."""
        while self.client_rx_frames:
            pkt = self.client_rx_frames.pop(0)
            if len(pkt) < 54 or pkt[12:14] != b"\x08\x00" or pkt[23] != 6:
                continue
            seg = pkt[14 + (pkt[14] & 0x0F) * 4 : 14 + struct.unpack_from(">H", pkt, 16)[0]]
            if struct.unpack_from(">HH", seg) == (port, sport):
                yield struct.unpack_from(">I", seg, 4)[0], seg[13], seg[(seg[12] >> 4) * 4 :]

    def _client_syn_ack(self, port: int, sport: int) -> int:
        """The server's initial sequence number."""
        for seq, flags, _ in self._client_segments(port, sport):
            if flags & 0x12 == 0x12:
                return seq
        raise RuntimeError(f"missing SYN-ACK on TCP :{port}")

    @staticmethod
    def _in_order(seq: int, flags: int, payload: bytes, expected: int) -> tuple[bytes, bool]:
        """(new bytes, FIN reached) of a segment, as any TCP receiver sees it: what came before is dropped, a gap waits."""
        known = (expected - seq) & 0xFFFFFFFF
        if known > len(payload):
            return b"", False
        return payload[known:], bool(flags & 0x01)

    def http_exchange(
        self,
        raw_http_request: bytes,
        sport: int,
        segment_size: int = 1200,
    ) -> tuple[int, dict[str, str], bytes]:
        """Fast multi-segment Ethernet/IPv4/TCP :80 exchange over simulated Nitro ENA."""
        self.client_rx_frames.clear()
        c_seq = 0x100000 + sport * 19
        self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 80, c_seq, 0, 0x02))
        self.step_os(400_000)
        s_seq = self._client_syn_ack(80, sport)
        c_seq += 1
        s_next = (s_seq + 1) & 0xFFFFFFFF

        for off in range(0, len(raw_http_request), segment_size):
            chunk = raw_http_request[off : off + segment_size]
            bye = self.bye and off + segment_size >= len(raw_http_request)
            self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 80, c_seq, s_next, 0x18 | bye, chunk))
            c_seq = (c_seq + len(chunk) + bye) & 0xFFFFFFFF
            self.step_os(300_000_000)
        self._while_it_rests()

        resp_buf = bytearray()
        saw_fin = False
        while True:
            got_any = False
            for seq, flags, payload in self._client_segments(80, sport):
                fresh, fin = (b"", False) if saw_fin else self._in_order(seq, flags, payload, s_next)
                resp_buf.extend(fresh)
                s_next = (s_next + len(fresh) + fin) & 0xFFFFFFFF
                saw_fin = saw_fin or fin
                got_any = got_any or bool(payload)
            if saw_fin or not got_any:
                break
            self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 80, c_seq, s_next, 0x10))
            self.step_os(30_000_000)
        if saw_fin and resp_buf:
            self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 80, c_seq, s_next, 0x10))
            self.step_os(400_000)
        # Never invent a reply. A power request is answered before the PSCI call
        # (ST_PENDING_POWER_OP is executed post-TX), so silence here is a failure to report.
        require(bool(resp_buf), "empty TCP :80 HTTP response" + (f" (PSCI calls so far: {self.psci_calls})" if self.psci_calls else ""))
        head, body = bytes(resp_buf).split(b"\r\n\r\n", 1)
        lines = head.decode("latin-1").split("\r\n")
        status = int(lines[0].split()[1])
        headers = {}
        for line in lines[1:]:
            k, v = line.split(":", 1)
            headers[k.strip().lower()] = v.strip()
        return status, headers, body

    def tls13_exchange(
        self,
        raw_http_request: bytes,
        sport: int,
        segment_size: int = 700,
        ca_pem: str | None = None,
        server_hostname: str = "adamant.baifai.dev",
    ) -> tuple[int, dict[str, str], bytes, str, str]:
        """Drive a real OpenSSL 3.6.2 TLS 1.3 connection over multi-segment Ethernet/IPv4/TCP :443!"""
        self.client_rx_frames.clear()
        c_seq = 0x200000 + sport * 31

        # 1. TCP 3-way handshake on port 443
        self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 443, c_seq, 0, 0x02))
        self.step_os(400_000)
        s_seq = self._client_syn_ack(443, sport)
        c_seq += 1
        s_next = (s_seq + 1) & 0xFFFFFFFF

        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        if ca_pem is not None:
            ctx.verify_mode = ssl.CERT_REQUIRED
            ctx.check_hostname = True
            ctx.load_verify_locations(cadata=ca_pem)
        else:
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
        ctx.set_alpn_protocols(["h2", "http/1.1"])
        ctx.minimum_version = ssl.TLSVersion.TLSv1_3
        ctx.maximum_version = ssl.TLSVersion.TLSv1_3
        in_bio = ssl.MemoryBIO()
        out_bio = ssl.MemoryBIO()
        ssl_obj = ctx.wrap_bio(in_bio, out_bio, server_hostname=server_hostname)

        def drain_tcp_into_bio() -> bool:
            nonlocal s_next
            saw_fin = False
            for seq, flags, payload in self._client_segments(443, sport):
                fresh, fin = (b"", False) if saw_fin else self._in_order(seq, flags, payload, s_next)
                in_bio.write(fresh)
                s_next = (s_next + len(fresh) + fin) & 0xFFFFFFFF
                saw_fin = saw_fin or fin
            return saw_fin

        def flush_bio_over_tcp(step_budget: int = 300_000_000, bye: bool = False) -> None:
            nonlocal c_seq
            wire = out_bio.read()
            for off in range(0, len(wire), segment_size):
                chunk = wire[off : off + segment_size]
                fin = bye and off + segment_size >= len(wire)
                self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 443, c_seq, s_next, 0x18 | fin, chunk))
                c_seq = (c_seq + len(chunk) + fin) & 0xFFFFFFFF
                self.step_os(step_budget)

        # 2. TLS 1.3 Handshake (multi-segment ClientHello -> ServerHello..Finished -> ClientFinished)
        for _ in range(6):
            try:
                ssl_obj.do_handshake()
                flush_bio_over_tcp(120_000_000)
                break
            except ssl.SSLWantReadError:
                flush_bio_over_tcp(120_000_000)
                drain_tcp_into_bio()
        else:
            raise RuntimeError("TLS 1.3 handshake did not complete")

        tls_ver = ssl_obj.version() or ""
        cipher_name = (ssl_obj.cipher() or ("",))[0]
        alpn_sel = ssl_obj.selected_alpn_protocol()
        require(tls_ver == "TLSv1.3" and cipher_name == "TLS_CHACHA20_POLY1305_SHA256", f"bad TLS: {tls_ver} {cipher_name}")
        require(alpn_sel == "http/1.1", f"expected RFC 7301 ALPN 'http/1.1', got {alpn_sel!r}")

        # 3. Encrypt & send HTTP/MCP/ACP request over TLS 1.3
        ssl_obj.write(raw_http_request)
        flush_bio_over_tcp(450_000_000, self.bye)
        saw_fin = drain_tcp_into_bio()

        # 4. Decrypt response across ACK-paced TCP window bursts until clean close_notify / EOF
        plain = bytearray()
        while True:
            try:
                chunk = ssl_obj.read(65536)
                if not chunk:
                    break
                plain.extend(chunk)
            except ssl.SSLWantReadError:
                if not self.client_rx_frames and not saw_fin:
                    self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 443, c_seq, s_next, 0x10))
                    self.step_os(40_000_000)
                if not self.client_rx_frames:
                    self.step_os(8_000_000)
                self._while_it_rests()
                if not self.client_rx_frames:
                    break
                if drain_tcp_into_bio():
                    saw_fin = True
        if saw_fin:
            self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 443, c_seq, s_next, 0x10))
            self.step_os(400_000)

        head, body = bytes(plain).split(b"\r\n\r\n", 1)
        lines = head.decode("latin-1").split("\r\n")
        status = int(lines[0].split()[1])
        headers = {}
        for line in lines[1:]:
            k, v = line.split(":", 1)
            headers[k.strip().lower()] = v.strip()
        return status, headers, body, tls_ver, cipher_name
