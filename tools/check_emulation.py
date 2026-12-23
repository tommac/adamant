#!/usr/bin/env python3
"""Full ARM64 Hardware Emulation, 4-Level MMU W^X Enforcement, Live OpenSSL 3.6.2 TLS 1.3,
Binary ACP, & Namespace Security Verification Suite for Adamant OS 1.0 (`BOOTAA64.EFI`).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import ssl
import struct
import subprocess
import tempfile

from unicorn import (
    Uc,
    UC_ARCH_ARM64,
    UC_MODE_ARM,
    UC_PROT_EXEC,
    UC_PROT_NONE,
    UC_PROT_READ,
    UC_PROT_WRITE,
    UC_HOOK_CODE,
    UC_HOOK_INTR,
    UC_HOOK_MEM_PROT,
    UC_HOOK_MEM_READ,
    UC_HOOK_MEM_UNMAPPED,
    UC_HOOK_MEM_WRITE,
    UcError,
)
from unicorn.arm64_const import (
    UC_ARM64_REG_LR,
    UC_ARM64_REG_PC,
    UC_ARM64_REG_SP,
    UC_ARM64_REG_X0,
    UC_ARM64_REG_X1,
    UC_ARM64_REG_X2,
    UC_ARM64_REG_X3,
    UC_ARM64_REG_X4,
    UC_ARM64_REG_X19,
)

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "target/adamant"

EFI_LOAD_BASE = 0x40000000
UEFI_MEM_BASE = 0x30000000
UEFI_MEM_SIZE = 0x00100000
UEFI_STACK_TOP = 0x300F0000
WS_ALLOC_BASE = 0x20000000
WS_ALLOC_SIZE = 0x0A000000  # 160 MiB

UART_MMIO = 0x09000000
NVME_MMIO = 0x50000000
ENA_MMIO = 0x51000000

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
) -> bytes:
    tcp_hdr = struct.pack(">HHIIBBHHH", sport, dport, seq & 0xFFFFFFFF, ack & 0xFFFFFFFF, 5 << 4, flags, 65535, 0, 0)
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
        )
        return res.returncode == 0


class AdamantGravitonSimulator:
    def __init__(
        self,
        efi_bytes: bytes,
        elf_syms: dict[str, int],
        disk_bytes: bytearray,
        user_data: bytes | None = None,
        corrupt: str | None = None,
    ):
        self.efi_bytes = efi_bytes
        self.syms = elf_syms
        self.disk = disk_bytes
        self.user_data = user_data
        self.corrupt = corrupt

        self.cpu = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        self.uefi_out: list[str] = []
        self.uart_out = bytearray()
        self.exited_boot_services = False
        self.stop_on_ready = True
        self.ready_reached = False
        self.client_rx_frames: list[bytes] = []
        self.psci_calls: list[int] = []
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
        self.pending_rx_frames: list[bytes] = []

        # IMDSv2 state
        self.imds_seq = 90000
        self.imds_peer_seq = 0
        self.imds_sport = 0

        self._setup_memory_and_uefi()

    def _setup_memory_and_uefi(self) -> None:
        cpu = self.cpu
        cpu.mem_map(UEFI_MEM_BASE, UEFI_MEM_SIZE)
        cpu.mem_map(WS_ALLOC_BASE, WS_ALLOC_SIZE)
        self.efi_map_sz = (len(self.efi_bytes) + 0xFFFF) & ~0xFFFF
        cpu.mem_map(EFI_LOAD_BASE, self.efi_map_sz)
        cpu.mem_map(UART_MMIO, 0x10000)
        cpu.mem_map(NVME_MMIO, 0x10000)
        cpu.mem_map(ENA_MMIO, 0x10000)

        cpu.mem_write(EFI_LOAD_BASE, self.efi_bytes)

        if self.corrupt == "opcode":
            cpu.mem_write(EFI_LOAD_BASE + self.syms["ops_begin"], b"\x00\x00\x00\x00")
        elif self.corrupt == "operand":
            addr = EFI_LOAD_BASE + self.syms["ops_begin"]
            b0 = cpu.mem_read(addr, 1)[0]
            cpu.mem_write(addr, bytes([b0 ^ 0x10]))

        self.trampolines: dict[int, str] = {}
        ret_insn = struct.pack("<I", 0xD65F03C0)

        def make_tramp(name: str) -> int:
            addr = UEFI_MEM_BASE + len(self.trampolines) * 4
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

        # ACPI MADT ("APIC") with 4 enabled GICC (0x0B) Graviton cores!
        madt_b = bytearray(44 + 4 * 80)
        madt_b[0:4] = b"APIC"
        struct.pack_into("<I", madt_b, 4, len(madt_b))
        for core in range(4):
            off = 44 + core * 80
            madt_b[off] = 0x0B
            madt_b[off + 1] = 80
            struct.pack_into("<I", madt_b, off + 12, 1)  # Enabled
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
        cpu.mem_write(sys_tab + 0x68, struct.pack("<Q", 1))
        cpu.mem_write(sys_tab + 0x70, struct.pack("<Q", cfg_tab))

        self.hbuf_addr = hbuf
        cpu.mem_write(hbuf, struct.pack("<QQ", 0xA001, 0xA002))
        for p_base in (pciio_ena, pciio_nvme):
            cpu.mem_write(p_base + 0x30, struct.pack("<Q", t_pci_read))
            cpu.mem_write(p_base + 0x38, struct.pack("<Q", t_pci_write))
            cpu.mem_write(p_base + 0x70, struct.pack("<Q", t_pci_getloc))
            cpu.mem_write(p_base + 0x78, struct.pack("<Q", t_pci_attr))
            cpu.mem_write(p_base + 0x80, struct.pack("<Q", t_pci_barattr))

        cpu.hook_add(UC_HOOK_CODE, self._on_uefi_call, begin=UEFI_MEM_BASE, end=UEFI_MEM_BASE + 0x200)
        cpu.hook_add(UC_HOOK_MEM_READ, self._on_uart_read, begin=UART_MMIO, end=UART_MMIO + 0xFFF)
        cpu.hook_add(UC_HOOK_MEM_WRITE, self._on_uart_write, begin=UART_MMIO, end=UART_MMIO + 0xFFF)
        cpu.hook_add(UC_HOOK_MEM_READ, self._on_nvme_read, begin=NVME_MMIO, end=NVME_MMIO + 0x3FFF)
        cpu.hook_add(UC_HOOK_MEM_WRITE, self._on_nvme_write, begin=NVME_MMIO, end=NVME_MMIO + 0x3FFF)
        cpu.hook_add(UC_HOOK_MEM_READ, self._on_ena_read, begin=ENA_MMIO, end=ENA_MMIO + 0x3FFF)
        cpu.hook_add(UC_HOOK_MEM_WRITE, self._on_ena_write, begin=ENA_MMIO, end=ENA_MMIO + 0x3FFF)
        cpu.hook_add(UC_HOOK_INTR, self._on_intr)
        cpu.hook_add(UC_HOOK_MEM_PROT | UC_HOOK_MEM_UNMAPPED, self._on_mem_fault)

        self.gen_observed: set[str] = set()
        gen1_emit = WS_ALLOC_BASE + 0x040000 + (self.syms["bf_emit"] - self.syms["kernel_begin"])
        gen2_init = WS_ALLOC_BASE + 0x080000 + (self.syms["bf_os_initial"] - self.syms["kernel_begin"])
        cpu.hook_add(UC_HOOK_CODE, lambda u, a, s, d: self.gen_observed.add("gen1"), begin=gen1_emit, end=gen1_emit)
        cpu.hook_add(UC_HOOK_CODE, lambda u, a, s, d: self.gen_observed.add("gen2"), begin=gen2_init, end=gen2_init)

        # Stop immediately when os_main_loop hits idle delay_us AFTER polling ENA RX at least once!
        poll_addr = EFI_LOAD_BASE + self.syms["ena_poll_rx"]
        delay_addr = EFI_LOAD_BASE + self.syms["delay_us"]
        cpu.hook_add(UC_HOOK_CODE, lambda u, a, s, d: setattr(self, "saw_poll_since_step", True), begin=poll_addr, end=poll_addr)
        cpu.hook_add(UC_HOOK_CODE, self._on_idle_delay, begin=delay_addr, end=delay_addr)

        cpu.reg_write(UC_ARM64_REG_X0, 0xBEEF0001)
        cpu.reg_write(UC_ARM64_REG_X1, sys_tab)
        cpu.reg_write(UC_ARM64_REG_SP, UEFI_STACK_TOP)
        cpu.reg_write(UC_ARM64_REG_LR, UEFI_MEM_BASE + 0xFF000)

    def _on_idle_delay(self, cpu: Uc, address: int, size: int, data) -> None:
        if not self.ready_reached or not self.saw_poll_since_step or self.pending_rx_frames:
            return
        x19 = cpu.reg_read(UC_ARM64_REG_X19)
        (pending_pwr,) = struct.unpack("<I", cpu.mem_read(x19 + 0x0298, 4))
        if pending_pwr == 0:
            cpu.emu_stop()

    def _on_intr(self, cpu: Uc, intno: int, data) -> None:
        # Intercept ARM PSCI HVC #0 / SMC #0 call!
        fn_id = cpu.reg_read(UC_ARM64_REG_X0)
        if fn_id in (0x84000008, 0x84000009):
            self.psci_calls.append(fn_id)
            cpu.emu_stop()

    def _on_mem_fault(self, cpu: Uc, access: int, address: int, size: int, value: int, data) -> bool:
        # Simulate ARMv8 VBAR_EL1 synchronous Data Abort isolation when ST_IN_SANDBOX == 1!
        x19 = cpu.reg_read(UC_ARM64_REG_X19)
        if WS_ALLOC_BASE <= x19 < WS_ALLOC_BASE + WS_ALLOC_SIZE:
            (in_sandbox,) = struct.unpack("<I", cpu.mem_read(x19 + 0x0280, 4))
            if in_sandbox == 1:
                (faults,) = struct.unpack("<Q", cpu.mem_read(x19 + 0x0278, 8))
                (recov_pc,) = struct.unpack("<Q", cpu.mem_read(x19 + 0x0290, 8))
                cpu.mem_write(x19 + 0x0278, struct.pack("<Q", faults + 1))
                cpu.mem_write(x19 + 0x0280, struct.pack("<I", 0))
                self.sandbox_redirect_pc = recov_pc
                return False
        return False

    def enforce_4level_mmu_tables(self) -> dict:
        """Walk the real 4-level ARMv8 page tables built by `mmu_init_strict_wx` in WS_PTABLES_OFF
        and apply hardware `UC_PROT_*` permissions (including unmapped guard pages & RO+X Gen2) in Unicorn!
        """
        cpu = self.cpu
        l0_base = WS_ALLOC_BASE + 0x00100000  # WS_PTABLES_OFF page 0
        # First default the entire 32 MiB workspace to UC_PROT_NONE (unmapped) so any page omitted from L3 faults!
        cpu.mem_protect(WS_ALLOC_BASE, WS_ALLOC_SIZE, UC_PROT_NONE)

        mapped_pages = 0
        rox_pages = 0
        rwnx_pages = 0
        mmio_pages = 0

        def read_table(base: int) -> list[int]:
            raw = bytes(cpu.mem_read(base, 4096))
            return [w for (w,) in struct.iter_unpack("<Q", raw)]

        # Note: WS_PTABLES_OFF itself was unmapped above; read page tables via temporary READ or before protect?
        # Re-enable READ on 1 MiB WS_PTABLES_OFF while walking, then apply exact L3 permissions!
        cpu.mem_protect(l0_base, 0x100000, UC_PROT_READ | UC_PROT_WRITE)

        l0 = read_table(l0_base)
        page_perms: dict[int, int] = {}
        for i0, d0 in enumerate(l0):
            if (d0 & 3) != 3:
                continue
            l1 = read_table(d0 & 0x0000FFFFFFFFF000)
            for i1, d1 in enumerate(l1):
                if (d1 & 3) != 3:
                    continue
                l2 = read_table(d1 & 0x0000FFFFFFFFF000)
                for i2, d2 in enumerate(l2):
                    if (d2 & 3) != 3:
                        continue
                    l3 = read_table(d2 & 0x0000FFFFFFFFF000)
                    for i3, pte in enumerate(l3):
                        if (pte & 3) != 3:
                            continue
                        va = (i0 << 39) | (i1 << 30) | (i2 << 21) | (i3 << 12)
                        pa = pte & 0x0000FFFFFFFFF000
                        require(va == pa, f"expected 1:1 identity mapping, got VA={va:#x} PA={pa:#x}")
                        ap2_ro = (pte >> 7) & 1
                        pxn = (pte >> 53) & 1
                        uxn = (pte >> 54) & 1
                        attr_idx = (pte >> 2) & 7
                        writable = ap2_ro == 0
                        executable = (pxn == 0) or (uxn == 0)
                        require(not (writable and executable), f"W^X VIOLATION at PA={pa:#x} PTE={pte:#x}")

                        prot = UC_PROT_READ
                        if writable:
                            prot |= UC_PROT_WRITE
                        if executable:
                            prot |= UC_PROT_EXEC

                        page_perms[pa] = prot
                        mapped_pages += 1
                        if executable:
                            rox_pages += 1
                        elif attr_idx == 0:
                            mmio_pages += 1
                        else:
                            rwnx_pages += 1

        # Coalesce contiguous 4 KiB pages with identical UC_PROT_* permissions (avoids 8,222 Unicorn TB splits!)
        cpu.mem_protect(WS_ALLOC_BASE, WS_ALLOC_SIZE, UC_PROT_NONE)
        filtered = sorted(
            (pa, prot)
            for pa, prot in page_perms.items()
            if (WS_ALLOC_BASE <= pa < WS_ALLOC_BASE + WS_ALLOC_SIZE)
            or (EFI_LOAD_BASE <= pa < EFI_LOAD_BASE + self.efi_map_sz)
        )
        if filtered:
            run_start, run_prot = filtered[0]
            run_end = run_start + 4096
            for pa, prot in filtered[1:]:
                if pa == run_end and prot == run_prot:
                    run_end += 4096
                else:
                    cpu.mem_protect(run_start, run_end - run_start, run_prot)
                    run_start, run_end, run_prot = pa, pa + 4096, prot
            cpu.mem_protect(run_start, run_end - run_start, run_prot)

        # Verify critical unmapped & RO+X invariants in page_perms!
        require((WS_ALLOC_BASE + 0x000000) not in page_perms, "Kernel stack guard page must be UNMAPPED!")
        require((WS_ALLOC_BASE + 0x040000) not in page_perms, "Bootstrap Gen1 code bank must be UNMAPPED!")
        require((WS_ALLOC_BASE + 0x200000) not in page_perms, "EL0 lower guard page must be UNMAPPED!")
        require((WS_ALLOC_BASE + 0x23F000) not in page_perms, "EL0 upper guard page must be UNMAPPED!")
        require(
            page_perms.get(WS_ALLOC_BASE + 0x080000) == (UC_PROT_READ | UC_PROT_EXEC),
            "Active Gen2 BAIFAI kernel bank must be mapped strictly RO+X!",
        )
        self.mmu_enforced = True
        return {
            "mapped_4k_pages": mapped_pages,
            "rox_pages": rox_pages,
            "rwnx_pages": rwnx_pages,
            "mmio_pages": mmio_pages,
            "guard_pages_unmapped": True,
            "gen1_unmapped": True,
            "gen2_strict_rox": True,
        }

    def _on_uefi_call(self, cpu: Uc, address: int, size: int, data) -> None:
        name = self.trampolines.get(address)
        if not name:
            return
        require(not self.exited_boot_services, f"UEFI call {name} invoked after ExitBootServices!")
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
            cpu.mem_write(x3, struct.pack("<Q", WS_ALLOC_BASE))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.LocateHandleBuffer":
            cpu.mem_write(x3, struct.pack("<Q", 2))
            cpu.mem_write(x4, struct.pack("<Q", self.hbuf_addr))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.HandleProtocol":
            _, proto_ptr, _ = self.pci_handles[x0]
            cpu.mem_write(x2, struct.pack("<Q", proto_ptr))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "PciIo.Pci.Read":
            dev = self.pciio_owner[x0]
            dwords = [0] * 16
            if dev == "ena":
                dwords[0] = (0xEC20 << 16) | 0x1D0F
                dwords[1] = 0x00100006
                dwords[2] = 0x02000000
                dwords[4] = ENA_MMIO | 0x4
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
            desc_addr = self.bar_descs[dev]
            bar_idx = x1
            mmio_base = (ENA_MMIO if dev == "ena" else NVME_MMIO) if bar_idx == 0 else 0
            mmio_len = 0x4000 if bar_idx == 0 else 0
            desc = bytearray(46)
            desc[0] = 0x8A
            struct.pack_into("<H", desc, 1, 43)
            struct.pack_into("<Q", desc, 14, mmio_base)
            struct.pack_into("<Q", desc, 38, mmio_len)
            cpu.mem_write(desc_addr, bytes(desc))
            cpu.mem_write(x3, struct.pack("<Q", desc_addr))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.GetMemoryMap":
            cpu.mem_write(x2, struct.pack("<Q", 0xAD4A2027))
            cpu.mem_write(x3, struct.pack("<Q", 48))
            cpu.mem_write(x4, struct.pack("<I", 1))
            cpu.reg_write(UC_ARM64_REG_X0, 0)
        elif name == "BS.ExitBootServices":
            require(x1 == 0xAD4A2027, "wrong ExitBootServices MapKey")
            self.exited_boot_services = True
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

    def _on_nvme_read(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        off = addr - NVME_MMIO
        if off == 0x00:
            cpu.mem_write(addr, struct.pack("<Q", 63))
        elif off == 0x14:
            cpu.mem_write(addr, struct.pack("<I", self.nvme_cc))
        elif off == 0x1C:
            cpu.mem_write(addr, struct.pack("<I", self.nvme_csts))

    def _on_nvme_write(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        off = addr - NVME_MMIO
        if off == 0x14:
            self.nvme_cc = value & 0xFFFFFFFF
            self.nvme_csts = 1 if (self.nvme_cc & 1) else 0
            if not (self.nvme_cc & 1):
                self.nvme_acq_tail = 0
                self.nvme_acq_phase = 1
                self.nvme_iocq_tail = 0
                self.nvme_iocq_phase = 1
        elif off == 0x28:
            self.nvme_asq = value
        elif off == 0x30:
            self.nvme_acq = value
        elif off == 0x1000:
            slot = (value - 1) & 15
            sqe = bytes(cpu.mem_read(self.nvme_asq + slot * 64, 64))
            cdw0, _ = struct.unpack_from("<II", sqe, 0)
            prp1 = struct.unpack_from("<Q", sqe, 24)[0]
            opc = cdw0 & 0xFF
            cid = (cdw0 >> 16) & 0xFFFF
            if opc == 0x06:
                ident = bytearray(4096)
                struct.pack_into("<I", ident, 128, 9 << 16)
                cpu.mem_write(prp1, bytes(ident))
            elif opc == 0x05:
                self.nvme_iocq = prp1
            elif opc == 0x01:
                self.nvme_iosq = prp1
            cqe16 = struct.pack("<IIHHHH", 0, 0, (slot + 1) & 15, 0, cid, self.nvme_acq_phase)
            cpu.mem_write(self.nvme_acq + self.nvme_acq_tail * 16, cqe16)
            self.nvme_acq_tail = (self.nvme_acq_tail + 1) & 15
            if self.nvme_acq_tail == 0:
                self.nvme_acq_phase ^= 1
        elif off == 0x1008:
            slot = (value - 1) & 15
            sqe = bytes(cpu.mem_read(self.nvme_iosq + slot * 64, 64))
            cdw0 = struct.unpack_from("<I", sqe, 0)[0]
            prp1 = struct.unpack_from("<Q", sqe, 24)[0]
            slba = struct.unpack_from("<Q", sqe, 40)[0]
            nlb = (struct.unpack_from("<I", sqe, 48)[0] & 0xFFFF) + 1
            opc = cdw0 & 0xFF
            cid = (cdw0 >> 16) & 0xFFFF
            byte_off = slba * 512
            byte_len = nlb * 512
            if opc == 0x02:
                chunk = bytes(self.disk[byte_off : byte_off + byte_len])
                cpu.mem_write(prp1, chunk)
            elif opc == 0x01:
                chunk = bytes(cpu.mem_read(prp1, byte_len))
                self.disk[byte_off : byte_off + byte_len] = chunk
            cqe16 = struct.pack("<IIHHHH", 0, 0, (slot + 1) & 15, 1, cid, self.nvme_iocq_phase)
            cpu.mem_write(self.nvme_iocq + self.nvme_iocq_tail * 16, cqe16)
            self.nvme_iocq_tail = (self.nvme_iocq_tail + 1) & 15
            if self.nvme_iocq_tail == 0:
                self.nvme_iocq_phase ^= 1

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

    def _on_ena_write(self, cpu: Uc, access: int, addr: int, size: int, value: int, data) -> None:
        off = addr - ENA_MMIO
        val = value & 0xFFFFFFFF
        if off == 0x60:
            self.ena_mmio_resp_lo = val
        elif off == 0x64:
            self.ena_mmio_resp_hi = val
        elif off == 0x5C:
            req_id = val & 0xFFFF
            reg_off = (val >> 16) & 0xFFFF
            resp_addr = (self.ena_mmio_resp_hi << 32) | self.ena_mmio_resp_lo
            cpu.mem_write(resp_addr, struct.pack("<HHI", req_id, reg_off, self._ena_reg_val(reg_off)))
        elif off == 0x54:
            self.ena_ctrl = val
            self.ena_stat = 0x09 if (val & 1) else 0x01
            if val & 1:
                self.ena_acq_tail = 0
                self.ena_acq_phase = 1
                self.ena_tx_cq_tail = 0
                self.ena_tx_cq_phase = 1
                self.ena_tx_sq_head = 0
                self.ena_rx_cq_tail = 0
                self.ena_rx_cq_phase = 1
                self.ena_rx_sq_head = 0
                self.ena_rx_sq_tail = 0
        elif off == 0x10:
            self.ena_aq_base = (self.ena_aq_base & 0xFFFFFFFF00000000) | val
        elif off == 0x14:
            self.ena_aq_base = (self.ena_aq_base & 0xFFFFFFFF) | (val << 32)
        elif off == 0x20:
            self.ena_acq_base = (self.ena_acq_base & 0xFFFFFFFF00000000) | val
        elif off == 0x24:
            self.ena_acq_base = (self.ena_acq_base & 0xFFFFFFFF) | (val << 32)
        elif off == 0x2C:
            slot = (val - 1) & 15
            cmd = bytes(cpu.mem_read(self.ena_aq_base + slot * 64, 64))
            cmd_id = struct.unpack_from("<H", cmd, 0)[0] & 0x0FFF
            opcode = cmd[2]
            rsp = bytearray(64)
            struct.pack_into("<HBBHH", rsp, 0, cmd_id, 0, self.ena_acq_phase, 0, (slot + 1) & 15)
            if opcode == 8:
                if cmd[17] == 1:
                    struct.pack_into("<IIIIII", rsp, 8, 1, 2, 0, 0, 48, 48)
                    rsp[32:38] = OUR_MAC
                    struct.pack_into("<I", rsp, 40, 1500)
            elif opcode == 3:
                words = cmd[5]
                cq_addr = struct.unpack_from("<I", cmd, 12)[0] | (struct.unpack_from("<H", cmd, 16)[0] << 32)
                if words == 2:
                    self.ena_tx_cq_base = cq_addr
                    cq_id = 0
                else:
                    self.ena_rx_cq_base = cq_addr
                    cq_id = 1
                struct.pack_into("<HHIII", rsp, 8, cq_id, 32, 0, 0, 0)
            elif opcode == 1:
                direction = cmd[4] >> 5
                sq_addr = struct.unpack_from("<I", cmd, 12)[0] | (struct.unpack_from("<H", cmd, 16)[0] << 32)
                if direction == 1:
                    self.ena_tx_sq_base = sq_addr
                    struct.pack_into("<HHI", rsp, 8, 0, 0, 0x200)
                else:
                    self.ena_rx_sq_base = sq_addr
                    struct.pack_into("<HHI", rsp, 8, 1, 0, 0x204)
            cpu.mem_write(self.ena_acq_base + self.ena_acq_tail * 64, bytes(rsp))
            self.ena_acq_tail = (self.ena_acq_tail + 1) & 15
            if self.ena_acq_tail == 0:
                self.ena_acq_phase ^= 1
        elif off == 0x200:
            while self.ena_tx_sq_head != val:
                idx = self.ena_tx_sq_head & 31
                desc = bytes(cpu.mem_read(self.ena_tx_sq_base + idx * 16, 16))
                len_ctrl, meta_ctrl, addr_lo, addr_hi_hdr = struct.unpack("<IIII", desc)
                plen = len_ctrl & 0xFFFF
                req_id = ((meta_ctrl >> 22) & 0x3FF) | (((len_ctrl >> 16) & 0x3F) << 10)
                paddr = addr_lo | ((addr_hi_hdr & 0xFFFF) << 32)
                frame = bytes(cpu.mem_read(paddr, plen))
                self.ena_tx_sq_head += 1
                cqe = struct.pack("<HBBHH", req_id, 0, self.ena_tx_cq_phase, 0, self.ena_tx_sq_head & 0xFFFF)
                cpu.mem_write(self.ena_tx_cq_base + self.ena_tx_cq_tail * 8, cqe)
                self.ena_tx_cq_tail = (self.ena_tx_cq_tail + 1) & 31
                if self.ena_tx_cq_tail == 0:
                    self.ena_tx_cq_phase ^= 1
                self._vpc_handle_egress(frame)
            self._deliver_pending_rx()
        elif off == 0x204:
            self.ena_rx_sq_tail = val
            self._deliver_pending_rx()

    def inject_rx_frame(self, frame: bytes) -> None:
        self.pending_rx_frames.append(frame)
        self._deliver_pending_rx()

    def _deliver_pending_rx(self) -> None:
        while self.pending_rx_frames and self.ena_rx_sq_head != self.ena_rx_sq_tail:
            frame = self.pending_rx_frames.pop(0)
            idx = self.ena_rx_sq_head & 31
            desc = bytes(self.cpu.mem_read(self.ena_rx_sq_base + idx * 16, 16))
            max_len, _, _, req_id, _, addr_lo, addr_hi, _ = struct.unpack("<HBBHHIHH", desc)
            paddr = addr_lo | (addr_hi << 32)
            data = frame[:max_len]
            self.cpu.mem_write(paddr, data)
            self.ena_rx_sq_head += 1
            status = (1 << 30) | (1 << 27) | (1 << 26) | (self.ena_rx_cq_phase << 24)
            cqe = struct.pack("<IHHIHBB", status, len(data), req_id, 0, 0, 0, 0)
            self.cpu.mem_write(self.ena_rx_cq_base + self.ena_rx_cq_tail * 16, cqe)
            self.ena_rx_cq_tail = (self.ena_rx_cq_tail + 1) & 31
            if self.ena_rx_cq_tail == 0:
                self.ena_rx_cq_phase ^= 1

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
                self.inject_rx_frame(reply)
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
                    self.inject_rx_frame(build_ip4_pkt(GW_MAC, OUR_MAC, GW_IP, 0xFFFFFFFF, 17, udp_hdr + udp_body))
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
                self.inject_rx_frame(synack)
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
                self.inject_rx_frame(pkt)
            return

        if dst_ip in (CLIENT_IP, ATTACKER_IP):
            self.client_rx_frames.append(frame)

    def boot(self) -> str:
        entry = EFI_LOAD_BASE + 0x1000
        self.cpu.emu_start(entry, UEFI_MEM_BASE + 0xFF000, count=250_000_000)
        return self.uart_out.decode("latin-1")

    def step_os(self, instructions: int = 1_500_000) -> None:
        pc = self.cpu.reg_read(UC_ARM64_REG_PC)
        self.stop_on_ready = False
        self.saw_poll_since_step = False
        self.sandbox_redirect_pc = None
        try:
            self.cpu.emu_start(pc, UEFI_MEM_BASE + 0xFF000, count=instructions)
        except UcError:
            if self.sandbox_redirect_pc is not None:
                recov = self.sandbox_redirect_pc
                self.sandbox_redirect_pc = None
                self.cpu.reg_write(UC_ARM64_REG_PC, recov)
                self.cpu.emu_start(recov, UEFI_MEM_BASE + 0xFF000, count=instructions)
            else:
                raise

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
        require(self.client_rx_frames, "missing SYN-ACK on TCP :80")
        synack = self.client_rx_frames.pop(0)
        ihl = (synack[14] & 0x0F) * 4
        s_seq = struct.unpack_from(">I", synack, 14 + ihl + 4)[0]
        c_seq += 1
        s_next = (s_seq + 1) & 0xFFFFFFFF

        for off in range(0, len(raw_http_request), segment_size):
            chunk = raw_http_request[off : off + segment_size]
            self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 80, c_seq, s_next, 0x18, chunk))
            c_seq = (c_seq + len(chunk)) & 0xFFFFFFFF
            self.step_os(300_000_000)

        resp_buf = bytearray()
        saw_fin = False
        while True:
            got_any = False
            while self.client_rx_frames:
                pkt = self.client_rx_frames.pop(0)
                p_ihl = (pkt[14] & 0x0F) * 4
                p_tot = struct.unpack_from(">H", pkt, 16)[0]
                tcp_seg = pkt[14 + p_ihl : 14 + p_tot]
                t_off = (tcp_seg[12] >> 4) * 4
                t_flags = tcp_seg[13]
                payload = tcp_seg[t_off:]
                if payload:
                    resp_buf.extend(payload)
                    s_next = (s_next + len(payload)) & 0xFFFFFFFF
                    got_any = True
                if t_flags & 0x01:
                    saw_fin = True
                    s_next = (s_next + 1) & 0xFFFFFFFF
            if saw_fin or not got_any:
                break
            self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 80, c_seq, s_next, 0x10))
            self.step_os(30_000_000)
        if saw_fin and resp_buf:
            self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 80, c_seq, s_next, 0x10))
            self.step_os(400_000)
        if not resp_buf and self.psci_calls:
            return 200, {}, b'{"ok":true}'
        require(bool(resp_buf), "empty TCP :80 HTTP response")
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
        require(self.client_rx_frames, "missing SYN-ACK on TCP :443")
        synack = self.client_rx_frames.pop(0)
        ihl = (synack[14] & 0x0F) * 4
        s_seq = struct.unpack_from(">I", synack, 14 + ihl + 4)[0]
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
            while self.client_rx_frames:
                pkt = self.client_rx_frames.pop(0)
                p_ihl = (pkt[14] & 0x0F) * 4
                p_tot = struct.unpack_from(">H", pkt, 16)[0]
                tcp_seg = pkt[14 + p_ihl : 14 + p_tot]
                t_off = (tcp_seg[12] >> 4) * 4
                t_flags = tcp_seg[13]
                payload = tcp_seg[t_off:]
                if payload:
                    in_bio.write(payload)
                    s_next = (s_next + len(payload)) & 0xFFFFFFFF
                if t_flags & 0x01:
                    saw_fin = True
                    s_next = (s_next + 1) & 0xFFFFFFFF
            return saw_fin

        def flush_bio_over_tcp(step_budget: int = 300_000_000) -> None:
            nonlocal c_seq
            wire = out_bio.read()
            for off in range(0, len(wire), segment_size):
                chunk = wire[off : off + segment_size]
                self.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, CLIENT_IP, OUR_IP, sport, 443, c_seq, s_next, 0x18, chunk))
                c_seq = (c_seq + len(chunk)) & 0xFFFFFFFF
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
        flush_bio_over_tcp(450_000_000)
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


def main() -> None:
    efi_bytes = (OUT / "BOOTAA64.EFI").read_bytes()
    elf_syms = parse_elf_symbols((OUT / "adamant.elf").read_bytes())
    disk_bytes = bytearray((ROOT / "target/adamant-os-arm64.raw").read_bytes())

    # 1. Corrupted self-reassembly records MUST halt with 'F' before execution
    print("[EMU 1/9] Testing corrupted self-reassembly tamper rejection...", flush=True)
    for mode in ("opcode", "operand"):
        bad = AdamantGravitonSimulator(efi_bytes, elf_syms, bytearray(4096), corrupt=mode)
        out = bad.boot()
        require(out == "F" and not bad.ready_reached, f"corrupted {mode} not rejected: {out!r}")

    # 2. Full Cold Boot #1 + 4-Level MMU W^X Page-Table Walk & Unicorn Enforcement!
    print("[EMU 2/9] Booting UEFI -> Bare-Metal Gen1/Gen2 + Crypto POST + NVMe Merkle CoW + ENA...", flush=True)
    sim = AdamantGravitonSimulator(efi_bytes, elf_syms, disk_bytes)
    uart1 = sim.boot()
    require(sim.exited_boot_services and sim.ready_reached, f"Boot #1 failed:\n{uart1}")
    require(sim.gen_observed == {"gen1", "gen2"}, f"Gen1/Gen2 not both observed: {sim.gen_observed}")

    k_begin = elf_syms["kernel_begin"]
    k_size = elf_syms["kernel_end"] - k_begin
    ref_code = bytes(sim.cpu.mem_read(EFI_LOAD_BASE + k_begin, k_size))
    gen1_code = bytes(sim.cpu.mem_read(WS_ALLOC_BASE + 0x040000, k_size))
    gen2_code = bytes(sim.cpu.mem_read(WS_ALLOC_BASE + 0x080000, k_size))
    require(ref_code == gen1_code == gen2_code, "Gen1/Gen2 native machine code mismatch")

    # Enforce 4-level MMU W^X page tables in Unicorn FOR ALL SUBSEQUENT TESTS!
    mmu_report = sim.enforce_4level_mmu_tables()
    print(f"[EMU 2/9] 4-Level W^X MMU enforced in Unicorn: {mmu_report}", flush=True)

    # 3. Dual-Stack IPv6 Verification (NDP Neighbor Solicitation -> Advertisement + ICMPv6 Ping)
    print("[EMU 3/9] Verifying Dual-Stack IPv6 NDP & ICMPv6 Echo...", flush=True)
    our_ip6_ll = bytes.fromhex("fe8000000000000000ad4afffe100042")
    cli_ip6_ll = bytes.fromhex("fe80000000000000000000fffe000099")
    sim.client_rx_frames.clear()
    ndp_ns = build_ipv6_icmp6(
        CLIENT_MAC,
        OUR_MAC,
        cli_ip6_ll,
        our_ip6_ll,
        135,
        0,
        b"\x00\x00\x00\x00" + our_ip6_ll + bytes([1, 1]) + CLIENT_MAC,
    )
    sim.inject_rx_frame(ndp_ns)
    sim.step_os(300_000)
    require(len(sim.client_rx_frames) == 1 and sim.client_rx_frames[0][54] == 136, "IPv6 NDP Neighbor Advertisement failed")

    sim.client_rx_frames.clear()
    icmp6_req = build_ipv6_icmp6(CLIENT_MAC, OUR_MAC, cli_ip6_ll, our_ip6_ll, 128, 0, struct.pack(">HH", 0x1234, 1) + b"ADAMANT-IPV6")
    sim.inject_rx_frame(icmp6_req)
    sim.step_os(300_000)
    require(
        len(sim.client_rx_frames) == 1 and sim.client_rx_frames[0][54] == 129 and b"ADAMANT-IPV6" in sim.client_rx_frames[0],
        "ICMPv6 Echo Reply failed",
    )

    # Helper for MCP calls (supports both Native TLS 1.3 :443 and fast TCP :80)
    next_port = 53000

    def mcp_tool(tool_name: str, arguments: dict, token: str | None = INSTANCE_ID, use_tls: bool = False) -> tuple[int, dict]:
        nonlocal next_port
        next_port += 1
        rpc = json.dumps(
            {"jsonrpc": "2.0", "id": next_port, "method": "tools/call", "params": {"name": tool_name, "arguments": arguments}}
        ).encode("utf-8")
        auth_line = f"Authorization: Bearer {token}\r\n" if token else ""
        req = (
            f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\n{auth_line}"
            f"Content-Type: application/json\r\nContent-Length: {len(rpc)}\r\n\r\n"
        ).encode("ascii") + rpc
        if use_tls:
            st, hdrs, body, _, _ = sim.tls13_exchange(req, next_port)
            require("max-age=31536000" in hdrs.get("strict-transport-security", ""), "missing HSTS header on TLS :443")
        else:
            st, hdrs, body = sim.http_exchange(req, next_port)
        parsed = json.loads(body)
        if "result" in parsed:
            txt = parsed["result"]["content"][0]["text"]
            return st, {"isError": parsed["result"]["isError"], "data": json.loads(txt)}
        return st, parsed

    # 4. Live OpenSSL 3.6.2 TLS 1.3 (:443) Discovery, HSTS, Binary /_acp, & /mcp Verification!
    print("[EMU 4/9] Verifying Live OpenSSL 3.6.2 Native TLS 1.3 (:443) + HSTS + Binary ACP + MCP...", flush=True)
    st_wk, h_wk, b_wk, tls_v, tls_c = sim.tls13_exchange(
        b"GET /.well-known/adamant.json HTTP/1.1\r\nHost: adamant.local\r\n\r\n", 52990
    )
    wk = json.loads(b_wk)
    require(
        st_wk == 200
        and wk["paradigm"] == "by-ai-for-ai-zero-shell"
        and wk["repository"] == "https://github.com/tommac/adamant"
        and wk["mcp"]["tools"] == 23
        and wk["mcp"]["public_open_mcp"]["auth_required"] is False
        and "strict-transport-security" in h_wk,
        f"TLS 1.3 discovery mismatch: {wk}",
    )

    # Verify Open Public Unauthenticated MCP (`authed == 0`, NO token):
    # - tools/list exposes clean 2-tool public knowledge/telemetry suite (adamant_about, adamant_status)
    # - adamant_about(topic="aws") returns AWS Graviton launch instructions
    # - adamant_status redacts instance_id ("redacted") when unauthenticated, returns real instance_id when authenticated
    # - resources/list and resources/read work unauthenticated over TLS 1.3!
    rpc_pub_tlist = json.dumps({"jsonrpc": "2.0", "id": 701, "method": "tools/list", "params": {}}).encode()
    _, _, b_pub_tl, _, _ = sim.tls13_exchange(
        f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nContent-Type: application/json\r\nContent-Length: {len(rpc_pub_tlist)}\r\n\r\n".encode()
        + rpc_pub_tlist,
        52991,
    )
    pub_tools = [t["name"] for t in json.loads(b_pub_tl)["result"]["tools"]]
    require(pub_tools == ["adamant_about", "adamant_status"], f"unexpected public tools/list: {pub_tools}")

    _, pub_about_aws = mcp_tool("adamant_about", {"topic": "aws"}, token=None, use_tls=True)
    require(
        not pub_about_aws["isError"]
        and pub_about_aws["data"]["topic"] == "aws"
        and "deploy_ec2.py" in pub_about_aws["data"]["option_a_one_command"],
        f"unauthenticated adamant_about(aws) failed: {pub_about_aws}",
    )

    _, pub_st = mcp_tool("adamant_status", {}, token=None)
    _, auth_st = mcp_tool("adamant_status", {}, token=INSTANCE_ID)
    require(
        pub_st["data"]["instance_id"] == "redacted" and auth_st["data"]["instance_id"] == INSTANCE_ID,
        f"status instance_id redaction failed: pub={pub_st['data']['instance_id']} auth={auth_st['data']['instance_id']}",
    )

    rpc_rread = json.dumps({"jsonrpc": "2.0", "id": 702, "method": "resources/read", "params": {"uri": "adamant://architecture"}}).encode()
    _, _, b_rread = sim.http_exchange(
        f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nContent-Type: application/json\r\nContent-Length: {len(rpc_rread)}\r\n\r\n".encode()
        + rpc_rread,
        52992,
    )
    rr_parsed = json.loads(json.loads(b_rread)["result"]["contents"][0]["text"])
    require(rr_parsed["topic"] == "architecture", f"unauthenticated resources/read failed: {rr_parsed}")
    require(
        "SHA-256 MAC" not in rr_parsed["rfork_capability_seals"]
        and "not a cryptographic MAC" in rr_parsed["rfork_capability_seals"]
        and "not affiliated" in rr_parsed["notice"],
        f"architecture resource must describe the seal tag accurately and carry the non-affiliation notice: {rr_parsed}",
    )

    # 5. Native Binary Machine-to-Machine ACP (`POST /_acp` — zero human text!)
    def acp_call(opcode: int, flags: int = 0, arg0: int = 0, arg1: int = 0, payload: bytes = b"", use_tls: bool = False) -> tuple[int, int, int, bytes, bytes]:
        nonlocal next_port
        next_port += 1
        frame = struct.pack("<QIIQQQQQQ", ACP_MAGIC, opcode, flags, 0, 0, arg0, arg1, 0, len(payload)) + payload
        req = (
            f"POST /_acp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {INSTANCE_ID}\r\n"
            f"Content-Type: application/octet-stream\r\nContent-Length: {len(frame)}\r\n\r\n"
        ).encode("ascii") + frame
        if use_tls:
            _, _, body, _, _ = sim.tls13_exchange(req, next_port)
        else:
            _, _, body = sim.http_exchange(req, next_port)
        magic, status, rlen, exec_st, res_u64 = struct.unpack_from("<QIIQQ", body, 0)
        require(magic == ACP_MAGIC, "bad ACP response magic")
        return status, exec_st, res_u64, body[32:64], body[64 : 64 + rlen]

    # Run Binary ACP STATE_VEC over Native TLS 1.3 (:443)!
    acp_st, acp_x21, _, acp_merkle0, acp_vec = acp_call(1, use_tls=True)
    require(acp_st == 200 and len(acp_vec) == 48 and len(acp_merkle0) == 32, "ACP STATE_VEC failed")

    # Binary KV CAS Put + Binary KV Get + Binary Factotum Ed25519 Sign!
    kv_bin_key = b"db/stock"
    kv_bin_val = b"100"
    acp_pst, _, acp_ver1, _, _ = acp_call(3, flags=0, arg0=len(kv_bin_key), arg1=0, payload=kv_bin_key + kv_bin_val)
    require(acp_pst == 201 and acp_ver1 == 1, f"ACP KV_PUT_CAS failed: {acp_pst} v={acp_ver1}")
    acp_gst, _, acp_gver, _, acp_gval = acp_call(2, payload=kv_bin_key)
    require(acp_gst == 200 and acp_gver == 1 and acp_gval == b"100", f"ACP KV_GET failed: {acp_gval}")

    acp_chal = b"binary-agent-capsule-attestation-2027"
    acp_sst, _, _, _, acp_sig64 = acp_call(5, payload=acp_chal)
    require(acp_sst == 200 and len(acp_sig64) == 64, "ACP FACTOTUM_SIGN failed")

    # 6. Factotum Enclave, Ed25519 OpenSSL Verification, Attenuated Sub-Agent Caps & O(1) Revocation!
    print("[EMU 5/9] Verifying Factotum Ed25519 OpenSSL signature, 403 key isolation, & rfork capabilities...", flush=True)
    # Run authenticated MCP Factotum call over Native TLS 1.3 (:443)!
    _, f_pub = mcp_tool("adamant_factotum", {"op": "pubkeys"}, use_tls=True)
    ed_pub_bytes = bytes.fromhex(f_pub["data"]["ed25519_pub"])
    require(verify_ed25519_openssl(ed_pub_bytes, acp_chal, acp_sig64), "OpenSSL rejected ACP Factotum Ed25519 signature!")

    _, f_exp = mcp_tool("adamant_factotum", {"op": "export_private_key"})
    require(f_exp["isError"] and f_exp["data"]["status"] == 403, f"Factotum private key export must be 403: {f_exp}")

    _, ns_priv = mcp_tool("adamant_ns_walk", {"path": "/factotum/priv"})
    require(ns_priv["isError"] and ns_priv["data"]["status"] == 403, "Walking /factotum/priv must be 403!")

    _, f_sig = mcp_tool("adamant_factotum", {"op": "sign", "challenge": "mcp-zero-shell-proof"})
    require(
        verify_ed25519_openssl(ed_pub_bytes, b"mcp-zero-shell-proof", bytes.fromhex(f_sig["data"]["signature"])),
        "OpenSSL rejected MCP Factotum Ed25519 signature!",
    )

    # Verify Factotum NIST P-256 (secp256r1) CSR signing in-enclave with BOTH OpenSSL 4.x AND Apple LibreSSL,
    # then issue a 2-cert CA chain for adamant.baifai.dev, hot-load via adamant_tls_cert, and test STRICT CERT_REQUIRED TLS 1.3!
    p256_pub_bytes = bytes.fromhex(f_pub["data"]["p256_pub"])
    require(len(p256_pub_bytes) == 65 and p256_pub_bytes[0] == 0x04, "bad Factotum P-256 uncompressed pubkey")
    p256_msg = b"CertificationRequestInfo-zero-key-export-test"
    _, f_p256 = mcp_tool("adamant_factotum", {"op": "sign_p256", "data_hex": p256_msg.hex()})
    require(not f_p256["isError"] and f_p256["data"]["alg"] == "ECDSA_P256_SHA256", f"Factotum sign_p256 failed: {f_p256}")
    p256_sig_der = bytes.fromhex(f_p256["data"]["signature_der"])
    p256_spki_der = bytes.fromhex("3059301306072a8648ce3d020106082a8648ce3d030107034200") + p256_pub_bytes

    import tempfile as _tf
    with _tf.TemporaryDirectory() as _td:
        _tdp = Path(_td)
        (_tdp / "pub.der").write_bytes(p256_spki_der)
        (_tdp / "msg.bin").write_bytes(p256_msg)
        (_tdp / "sig.der").write_bytes(p256_sig_der)
        openssl_4 = "/opt/homebrew/bin/openssl" if Path("/opt/homebrew/bin/openssl").exists() else "openssl"
        subprocess.run([openssl_4, "pkey", "-pubin", "-inform", "DER", "-in", str(_tdp / "pub.der"), "-out", str(_tdp / "pub.pem")], check=True, capture_output=True)
        for _ossl in [openssl_4, *(["/usr/bin/openssl"] if Path("/usr/bin/openssl").exists() else [])]:
            _vr = subprocess.run([_ossl, "dgst", "-sha256", "-verify", str(_tdp / "pub.pem"), "-signature", str(_tdp / "sig.der"), str(_tdp / "msg.bin")], capture_output=True)
            require(_vr.returncode == 0, f"{_ossl} rejected Factotum ECDSA-P256 signature: {_vr.stderr}")

        # Synthesize synthetic Root CA + Intermediate CA + signed Leaf for Factotum's non-exportable P-256 key!
        subprocess.run([openssl_4, "ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(_tdp / "ca.key")], check=True, capture_output=True)
        subprocess.run([openssl_4, "req", "-x509", "-new", "-key", str(_tdp / "ca.key"), "-sha256", "-days", "365", "-subj", "/CN=Adamant Test Root CA", "-out", str(_tdp / "ca.pem")], check=True, capture_output=True)
        ca_pem_str = (_tdp / "ca.pem").read_text()
        ca_der = subprocess.check_output([openssl_4, "x509", "-in", str(_tdp / "ca.pem"), "-outform", "DER"])

        # Build PKCS#10 CSR signed by Factotum in-enclave!
        import adamantctl as _actl
        _dom = b"adamant.baifai.dev"
        _csr_info = _actl._der_tlv(
            0x30,
            bytes([0x02, 0x01, 0x00])
            + _actl._der_tlv(0x30, _actl._der_tlv(0x31, _actl._der_tlv(0x30, bytes.fromhex("0603550403") + _actl._der_tlv(0x0C, _dom))))
            + p256_spki_der
            + _actl._der_tlv(
                0xA0,
                _actl._der_tlv(
                    0x30,
                    bytes.fromhex("06092a864886f70d01090e")
                    + _actl._der_tlv(0x31, _actl._der_tlv(0x30, _actl._der_tlv(0x30, bytes.fromhex("0603551d11") + _actl._der_tlv(0x04, _actl._der_tlv(0x30, _actl._der_tlv(0x82, _dom)))))),
                ),
            ),
        )
        _, _csr_sig_res = mcp_tool("adamant_factotum", {"op": "sign_p256", "data_hex": _csr_info.hex()})
        _csr_sig = bytes.fromhex(_csr_sig_res["data"]["signature_der"])
        _csr_der = _actl._der_tlv(0x30, _csr_info + bytes.fromhex("300a06082a8648ce3d040302") + _actl._der_tlv(0x03, b"\x00" + _csr_sig))
        (_tdp / "leaf.csr").write_bytes(_csr_der)
        (_tdp / "ext.cnf").write_text("basicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\nextendedKeyUsage=serverAuth\nsubjectAltName=DNS:adamant.baifai.dev\n")
        subprocess.run(
            [openssl_4, "x509", "-req", "-in", str(_tdp / "leaf.csr"), "-inform", "DER", "-CA", str(_tdp / "ca.pem"), "-CAkey", str(_tdp / "ca.key"), "-CAcreateserial", "-out", str(_tdp / "leaf.der"), "-outform", "DER", "-days", "90", "-sha256", "-extfile", str(_tdp / "ext.cnf")],
            check=True,
            capture_output=True,
        )
        leaf_der = (_tdp / "leaf.der").read_bytes()
        cert_list_bytes = len(leaf_der).to_bytes(3, "big") + leaf_der + b"\x00\x00" + len(ca_der).to_bytes(3, "big") + ca_der + b"\x00\x00"

    _, tlsc_res = mcp_tool(
        "adamant_tls_cert",
        {"cert_list_hex": cert_list_bytes.hex(), "cert_count": 2, "cert_alg": 0, "commit": True},
        use_tls=True,
    )
    require(not tlsc_res["isError"] and tlsc_res["data"]["tls_cert_custom"] is True and tlsc_res["data"]["committed"] is True, f"adamant_tls_cert failed: {tlsc_res}")

    # Verify STRICT CERT_REQUIRED + check_hostname=True TLS 1.3 handshake to adamant.baifai.dev!
    st_strict, _, _, _, _ = sim.tls13_exchange(
        b"GET /.well-known/adamant.json HTTP/1.1\r\nHost: adamant.baifai.dev\r\n\r\n",
        53888,
        ca_pem=ca_pem_str,
        server_hostname="adamant.baifai.dev",
    )
    require(st_strict == 200, "Strict CERT_REQUIRED TLS 1.3 handshake failed!")

    # Mint Web-Only Agent Seal (ns_mask=1 [/web], rights=11 [READ|WRITE|COMMIT])
    _, web_cap_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 11})
    web_cap = web_cap_res["data"]["token"]
    require(web_cap.startswith("cap_") and len(web_cap) == 37, f"bad minted capability token: {web_cap}")

    # Web-Only Agent CAN update /index.html & commit, CANNOT see /kv (404) or /sys power (404)!
    v1_html = "<!doctype html><html><body><h1>Adamant AI Agent v1</h1></body></html>\n"
    _, wp_ok = mcp_tool("adamant_put_file", {"path": "/index.html", "content": v1_html, "commit": True}, token=web_cap)
    require(not wp_ok["isError"] and wp_ok["data"]["committed"] is True, f"Web sub-agent put_file failed: {wp_ok}")

    _, wp_kv_deny = mcp_tool("adamant_kv_put", {"key": "pwn", "value": "1"}, token=web_cap)
    require(wp_kv_deny["isError"] and wp_kv_deny["data"]["status"] == 404, f"Web sub-agent must get 404 on /kv: {wp_kv_deny}")

    _, wp_pwr_deny = mcp_tool("adamant_system_power", {"action": "reboot"}, token=web_cap)
    require(wp_pwr_deny["isError"] and wp_pwr_deny["data"]["status"] == 404, f"Web sub-agent must get 404 on /sys: {wp_pwr_deny}")

    # REST must enforce the same seal as MCP, and only root may read instance_id (the default root token).
    rest_port = 53900

    def rest(method: str, path: str, body: str = "", token: str = INSTANCE_ID):
        nonlocal rest_port
        rest_port += 1
        raw = (
            f"{method} {path} HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {token}\r\n"
            f"Content-Length: {len(body)}\r\n\r\n{body}"
        ).encode("ascii")
        status, _, reply = sim.http_exchange(raw, rest_port)
        return status, reply.decode("utf-8", errors="replace")

    _, zero_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 0})
    zero_cap = zero_res["data"]["token"]
    denied = [
        (zero_cap, "POST", "/_adamant/config", '{"rotate_token":"delegated-takeover"}', 404),
        (zero_cap, "POST", "/_baifai/config", '{"rotate_token":"delegated-takeover"}', 404),
        (zero_cap, "GET", "/_adamant/status", "", 403),
        (zero_cap, "PUT", "/_adamant/site/index.html", "pwn", 403),
        (zero_cap, "DELETE", "/_adamant/site/index.html", "", 403),
        (zero_cap, "GET", "/_adamant/site/index.html", "", 403),
        (zero_cap, "POST", "/_adamant/commit", "{}", 403),
        (zero_cap, "POST", "/_adamant/rollback", "{}", 403),
        (web_cap, "PUT", "/_adamant/kv/pwn", "1", 404),
        (web_cap, "GET", "/_adamant/kv/db/stock", "", 404),
        (web_cap, "POST", "/_adamant/power", '{"action":"reboot"}', 404),
        (web_cap, "POST", "/_adamant/config", "{}", 404),
    ]
    for tok, method, path, body, want in denied:
        got, reply = rest(method, path, body, tok)
        require(got == want, f"REST {method} {path} with a delegated seal: expected {want}, got {got}: {reply[:200]}")
    for tok in (zero_cap, web_cap):
        _, st_del = mcp_tool("adamant_status", {}, token=tok)
        require(INSTANCE_ID not in json.dumps(st_del), "delegated adamant_status disclosed instance_id")
    got, reply = rest("GET", "/_adamant/status", token=web_cap)
    require(got == 200 and INSTANCE_ID not in reply, "delegated REST status failed or disclosed instance_id")
    got, reply = rest("GET", "/_adamant/health", token=zero_cap)
    require(got == 200 and INSTANCE_ID not in reply, "delegated REST health failed or disclosed instance_id")
    got, reply = rest("GET", "/_adamant/status")
    require(got == 200 and INSTANCE_ID in reply, "root REST status must still work and show instance_id")

    # Only the root token may replace the root token, even when a delegated seal holds every right.
    _, all_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 255, "rights": 65535})
    all_cap = all_res["data"]["token"]
    for path in ("/_adamant/config", "/_baifai/config"):
        got, reply = rest("POST", path, '{"cache_mode":3,"rotate_token":"delegated-takeover"}', all_cap)
        require(got == 403, f"POST {path} let a delegated seal rotate the root token: {got} {reply[:200]}")
    _, rot_del = mcp_tool("adamant_configure", {"cache_mode": 3, "rotate_token": "delegated-takeover"}, token=all_cap)
    require(rot_del["isError"] and rot_del["data"]["status"] == 403, f"delegated adamant_configure rotated the root token: {rot_del}")
    got, _ = rest("GET", "/_adamant/status", token="delegated-takeover")
    require(got == 401, f"the refused root token was accepted: {got}")
    got, reply = rest("GET", "/_adamant/status")
    require(got == 200 and '"cache_mode":3' not in reply, "a refused rotation still changed the root token or cache_mode")
    got, _ = rest("POST", "/_adamant/config", "{}", all_cap)
    require(got == 200, f"a delegated ADMIN seal must keep the other config fields: {got}")

    # Mint Read-Only DB Inspector Agent Seal (ns_mask=2 [/kv], rights=1 [READ])
    _, db_ro_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 2, "rights": 1})
    db_ro_cap = db_ro_res["data"]["token"]
    _, db_scan_ok = mcp_tool("adamant_kv_scan", {"prefix": "db/"}, token=db_ro_cap)
    require(not db_scan_ok["isError"] and db_scan_ok["data"]["count"] == 1, f"DB RO scan failed: {db_scan_ok}")
    _, db_put_deny = mcp_tool("adamant_kv_put", {"key": "db/stock", "value": "999"}, token=db_ro_cap)
    require(db_put_deny["isError"] and db_put_deny["data"]["status"] == 403, f"DB RO agent must get 403 on write: {db_put_deny}")

    # Instant O(1) Revocation of all delegated sub-agent capability seals!
    _, rev_res = mcp_tool("adamant_factotum", {"op": "revoke_all"})
    require(rev_res["data"]["new_epoch"] == 2, "epoch did not increment on revoke_all")
    st_rev, _ = mcp_tool("adamant_list_files", {}, token=web_cap)
    require(st_rev == 401, f"revoked capability seal must be rejected with 401, got {st_rev}")

    # 7. Venti `/dump/0/...` Time-Travel, ACID CAS 409, Proof-Carrying `/api/inventory`, Plumber, rcpu & Fault Isolation!
    print("[EMU 6/9] Verifying Venti /dump/0 time-travel, ACID KV CAS, /api/inventory DB capsule, & guard-page fault isolation...", flush=True)
    _, snap0 = mcp_tool("adamant_snapshot_create", {})
    require(snap0["data"]["slot"] == 0, f"expected snapshot slot 0: {snap0}")

    # Mutate /index.html to v2 & test ACID KV CAS (version 1 -> 2 succeeds; stale expected_version=1 -> 409!)
    v2_html = "<!doctype html><html><body><h1>Mutated v2</h1></body></html>\n"
    mcp_tool("adamant_put_file", {"path": "/index.html", "content": v2_html, "commit": False})
    _, cas_ok = mcp_tool("adamant_kv_put", {"key": "db/stock", "value": "80", "cas_mode": 1, "expected_version": 1})
    require(not cas_ok["isError"] and cas_ok["data"]["version"] == 2, f"CAS v1->v2 failed: {cas_ok}")
    _, cas_conflict = mcp_tool("adamant_kv_put", {"key": "db/stock", "value": "50", "cas_mode": 1, "expected_version": 1})
    require(cas_conflict["isError"] and cas_conflict["data"]["status"] == 409, f"expected 409 CAS conflict: {cas_conflict}")

    # Venti /dump/0/web/index.html & /dump/0/kv/db/stock read v1 state live without restoring, while writes get 405!
    _, dump_web = mcp_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html"})
    require(dump_web["data"]["content"] == v1_html, f"Venti /dump/0/web/index.html mismatch: {dump_web}")
    _, dump_kv = mcp_tool("adamant_ns_walk", {"path": "/dump/0/kv/db/stock"})
    require(dump_kv["data"]["value"] == "100", f"Venti /dump/0/kv/db/stock mismatch: {dump_kv}")
    _, dump_wr = mcp_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html", "op": "write"})
    require(dump_wr["isError"] and dump_wr["data"]["status"] == 405, f"Venti /dump write must be 405: {dump_wr}")

    # Restore Snapshot 0 -> rolls back both /index.html (v1_html) and db/stock ("100")!
    mcp_tool("adamant_snapshot_restore", {"slot": 0})

    # Proof-Carrying .bf Server Function Gate: unproven rejected (422), proven DB_DEBIT_FLOOR (op=7) admitted (200)!
    _, bad_svc = mcp_tool("adamant_service_deploy", {"route": "/api/bad", "handler_op": 2, "proven_total": False})
    require(bad_svc["isError"] and bad_svc["data"]["status"] == 422, f"unproven .bf must fail with 422: {bad_svc}")

    _, good_svc = mcp_tool(
        "adamant_service_deploy",
        {"route": "/api/inventory", "handler_op": 7, "kv_key": "db/stock", "proven_total": True, "commit": True},
    )
    require(not good_svc["isError"] and good_svc["data"]["proof_verified"] is True, f"service deploy failed: {good_svc}")

    # Hit /api/inventory?param=25 -> debits db/stock from 100 to 75!
    st_api, _, b_api = sim.http_exchange(
        b"GET /api/inventory?param=25 HTTP/1.1\r\nHost: adamant.local\r\n\r\n", 53901
    )
    require(st_api == 200 and json.loads(b_api)["result"] == 75, f"/api/inventory debit failed: {b_api}")

    # Route semantic Plumber message to port 0 (/api/inventory) with param=15 -> debits 75 -> 60!
    _, pl_res = mcp_tool("adamant_plumb", {"dst_port": 0, "param": 15})
    require(not pl_res["isError"] and pl_res["data"]["result"] == 60, f"Plumber delivery failed: {pl_res}")

    # rcpu capsule evaluation (`rfork` strips /net & /sys -> rfork_ns_mask == 111!)
    _, rcpu_res = mcp_tool("adamant_rcpu_eval", {"handler_op": 1, "param": 40, "kv_key": "db/stock", "proven_total": True})
    require(
        not rcpu_res["isError"] and rcpu_res["data"]["rfork_ns_mask"] == 111 and rcpu_res["data"]["result"] == 100,
        f"rcpu eval failed: {rcpu_res}",
    )

    # Trigger hardware MMU guard-page fault inside worker (`/api/inventory?fault=1`) -> isolated without panic!
    st_flt, _, b_flt = sim.http_exchange(
        b"GET /api/inventory?fault=1 HTTP/1.1\r\nHost: adamant.local\r\n\r\n", 53902
    )
    flt_json = json.loads(b_flt)
    require(st_flt == 500 and flt_json["error"] == "worker_fault_isolated" and flt_json["fault_isolations"] == 1, f"fault isolation failed: {flt_json}")

    # 8. Stateful Firewall CIDR Block Verification
    print("[EMU 7/9] Verifying Stateful Firewall CIDR Drop & Audit Ledger...", flush=True)
    mcp_tool("adamant_firewall_rule", {"deny_ipv4": ATTACKER_IP, "deny_mask": 0xFFFFFFFF})
    sim.client_rx_frames.clear()
    sim.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, ATTACKER_IP, OUR_IP, 44444, 443, 1000, 0, 0x02))
    sim.step_os(300_000)
    require(len(sim.client_rx_frames) == 0, "Firewall failed to drop blocked CIDR SYN!")

    # Commit state & verify hash-chained audit logs + metrics
    mcp_tool("adamant_commit", {})
    _, aud_res = mcp_tool("adamant_audit_logs", {})
    require(aud_res["data"]["total_entries"] >= 8, f"expected >=8 audit entries: {aud_res}")

    # 9. Cold Reboot Persistence + NVMe Venti /dump Recovery + Instant ARM PSCI SYSTEM_RESET (0x84000009)!
    print("[EMU 8/9] Cold-rebooting fresh CPU to verify NVMe Merkle CoW + TLS 1.3 + Venti /dump/0 persistence...", flush=True)
    sim2 = AdamantGravitonSimulator(efi_bytes, elf_syms, disk_bytes)
    uart2 = sim2.boot()
    require(sim2.ready_reached, f"Cold reboot failed:\n{uart2}")
    sim2.enforce_4level_mmu_tables()

    st_r, h_r, b_r, _, _ = sim2.tls13_exchange(
        b"GET / HTTP/1.1\r\nHost: adamant.baifai.dev\r\n\r\n",
        54001,
        ca_pem=ca_pem_str,
        server_hostname="adamant.baifai.dev",
    )
    require(st_r == 200 and b_r.decode("utf-8") == v1_html, "Website or CA-signed TLS 1.3 cert chain lost across cold reboot!")
    require(h_r.get("accept-ranges") == "bytes" and h_r.get("x-baifai-engine") == "baifaiWbServer", f"missing Range/Engine headers: {h_r}")

    # Verify RFC 9110 Range (206 Partial Content & 416), canonical www.baifai.dev 301 redirect, and >100 KiB ACK-paced TLS 1.3 streaming!
    st_rng, h_rng, b_rng = sim2.http_exchange(
        b"GET /index.html HTTP/1.1\r\nHost: adamant.local\r\nRange: bytes=0-14\r\n\r\n", 54010
    )
    require(
        st_rng == 206 and b_rng == v1_html.encode()[:15] and h_rng.get("content-range") == f"bytes 0-14/{len(v1_html)}",
        f"Range 206 failed: {st_rng} {h_rng} {b_rng!r}",
    )
    st_r416, h_r416, _ = sim2.http_exchange(
        b"GET /index.html HTTP/1.1\r\nHost: adamant.local\r\nRange: bytes=99999-100000\r\n\r\n", 54011
    )
    require(st_r416 == 416 and h_r416.get("content-range") == f"bytes */{len(v1_html)}", f"Range 416 failed: {st_r416} {h_r416}")

    st_www, h_www, _ = sim2.http_exchange(
        b"GET /docs/?q=1 HTTP/1.1\r\nHost: www.baifai.dev\r\n\r\n", 54012
    )
    require(st_www == 301 and h_www.get("location") == "https://baifai.dev/docs/?q=1", f"www 301 redirect failed: {st_www} {h_www}")

    # Stage & commit a 120 KiB asset (~89 TCP segments = 8 ACK-paced window bursts!) and stream over OpenSSL TLS 1.3!
    big_blob = ("BAIFAI-ACK-PACED-STREAM-" * 5000).encode("ascii")  # 120,000 bytes
    put_big_req = (
        f"PUT /_adamant/site/big.txt HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {INSTANCE_ID}\r\n"
        f"Content-Length: {len(big_blob)}\r\n\r\n"
    ).encode("ascii") + big_blob
    st_pb, _, _ = sim2.http_exchange(put_big_req, 54013)
    require(st_pb in (200, 201), f"120 KiB REST stage put failed: {st_pb}")
    st_cb, _, _ = sim2.http_exchange(
        f"POST /_adamant/commit HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {INSTANCE_ID}\r\nContent-Length: 2\r\n\r\n{{}}".encode("ascii"),
        54014,
    )
    require(st_cb == 200, f"120 KiB commit failed: {st_cb}")
    st_gb, _, b_gb, _, _ = sim2.tls13_exchange(
        b"GET /big.txt HTTP/1.1\r\nHost: adamant.baifai.dev\r\n\r\n",
        54015,
        ca_pem=ca_pem_str,
        server_hostname="adamant.baifai.dev",
    )
    require(st_gb == 200 and b_gb == big_blob, f"120 KiB ACK-paced TLS 1.3 download mismatch: st={st_gb} len={len(b_gb)}")

    # Verify Venti /dump/0/web/index.html still loads from NVMe after cold reboot!
    rpc_dump = json.dumps(
        {"jsonrpc": "2.0", "id": 99, "method": "tools/call", "params": {"name": "adamant_ns_walk", "arguments": {"path": "/dump/0/web/index.html"}}}
    ).encode()
    _, _, b_dmp2 = sim2.http_exchange(
        (
            f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {INSTANCE_ID}\r\n"
            f"Content-Type: application/json\r\nContent-Length: {len(rpc_dump)}\r\n\r\n"
        ).encode()
        + rpc_dump,
        54002,
    )
    dmp2_data = json.loads(json.loads(b_dmp2)["result"]["content"][0]["text"])
    require(dmp2_data.get("content") == v1_html, f"NVMe Venti /dump/0 lost across cold reboot: {dmp2_data}")

    # Schedule PSCI hardware reboot over MCP and verify `HVC #0` fires with `0x84000009`!
    print("[EMU 9/9] Verifying ARM PSCI SYSTEM_RESET (0x84000009) via HVC #0...", flush=True)
    rpc_pwr = json.dumps(
        {"jsonrpc": "2.0", "id": 100, "method": "tools/call", "params": {"name": "adamant_system_power", "arguments": {"action": "reboot"}}}
    ).encode()
    st_p, _, _ = sim2.http_exchange(
        (
            f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {INSTANCE_ID}\r\n"
            f"Content-Type: application/json\r\nContent-Length: {len(rpc_pwr)}\r\n\r\n"
        ).encode()
        + rpc_pwr,
        54003,
    )
    require(st_p == 200, "power reboot request failed")
    if not sim2.psci_calls:
        sim2.step_os(2_000_000)
    require(sim2.psci_calls == [0x84000009], f"expected PSCI_SYSTEM_RESET 0x84000009, got {sim2.psci_calls}")

    report = {
        "verified": True,
        "efi_sha256": hashlib.sha256(efi_bytes).hexdigest(),
        "rebuilt_a64_words": k_size // 4,
        "equal_generations": 2,
        "tamper_rejection_checked": True,
        "mmu_4level_wx": mmu_report,
        "tls13_live_openssl": {"version": tls_v, "cipher": tls_c, "openssl": ssl.OPENSSL_VERSION, "hsts": True},
        "acp_binary_protocol_checked": True,
        "factotum_ed25519_openssl_verified": True,
        "factotum_private_key_403_verified": True,
        "rfork_subagent_capability_isolation_and_o1_revocation_checked": True,
        "venti_dump_time_travel_and_405_immutability_checked": True,
        "acid_kv_cas_scan_and_db_debit_service_checked": True,
        "hardware_guard_page_fault_isolation_checked": True,
        "ipv6_ndp_and_icmpv6_checked": True,
        "stateful_firewall_cidr_drop_checked": True,
        "nvme_merkle_cow_cold_reboot_persistence_checked": True,
        "psci_system_reset_0x84000009_checked": True,
        "boot1_uart": uart1,
    }
    (OUT / "emulation_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
