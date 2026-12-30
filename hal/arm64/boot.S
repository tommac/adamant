// ============================================================================
// Adamant OS 1.0 — ARM64 UEFI-to-Bare-Metal AI-Native Executive (AWS Graviton)
// Policy in BAIFAI; the hardware layer is handwritten AArch64 assembly, which is tested and not proven.
// 0 bytes C, 0 bytes Rust, 0 bytes Go, 0 bytes Linux, 0 shells, 0 SSH daemons.
//
// Boot Pipeline:
//   1. UEFI \_start -> locate image bounds, disable watchdog, allocate 32 MiB
//   2. Discover ACPI SPCR/DSDT/FDT UART, FACP PSCI conduit, MADT SMP cores,
//      and PCIe Amazon ENA (1d0f:ec20/ec21) + EBS NVMe (class 01:08:02)
//   3. ExitBootServices -> terminate firmware, switch to guarded kernel stack
//   4. Two-Generation BAIFAI Self-Reassembly (Gen1 == Gen2 == Reference)
//   5. Hardware 4-Level ARMv8 MMU W^X Activation (Gen2 RO+X, guard pages unmapped)
//   6. VBAR_EL1 Fault-Isolating Exception Vectors & Cryptographic RFC POST
//   7. Factotum Ephemeral Ed25519/X25519 Enclave & X.509v3 TLS 1.3 Certificate
//   8. 256-Bit SHA-256 Merkle CoW NVMe Recovery & Signed A/B Slot Confirmation
//   9. Dual-Stack IPv4/IPv6 ENA Bringup, DHCPv4, ARP, & IMDSv2 Hardware Identity
//  10. Zero-Shell TLS 1.3 (:443) + HTTP (:80) Beacon, Binary /_acp, & /mcp
// ============================================================================

.section .text.boot,"ax"
.global _start

#include "state.inc"
#ifdef ADAMANT_PROGRAM
// From the MADT, x2 = record, w9 = its type, w10 = its length. Uses w9, x11, x12.
.macro gic_madt_record
    cmp  w9, #0x0C              // distributor
    b.ne 1f
    cmp  w10, #24
    b.lo 3f
    ldrb w11, [x2, #20]         // version, 0 = look yourself
    cmp  w11, #3
    b.lo 3f
    ldur x11, [x2, #8]
    str  x11, [x19, #ST_GICD]
    b    3f
1:  cmp  w9, #0x0E              // redistributors of all CPUs
    b.ne 2f
    cmp  w10, #16
    b.lo 3f
    ldr  x11, [x19, #ST_GICR]
    cbnz x11, 3f
    ldur x11, [x2, #4]
    ldur w12, [x2, #12]
    str  x11, [x19, #ST_GICR]
    str  x12, [x19, #(ST_GICR + 8)]
    b    3f
2:  cmp  w9, #0x0B              // a CPU that has its own
    b.ne 3f
    cmp  w10, #76
    b.lo 3f
    ldur x11, [x2, #68]
    mrs  x12, mpidr_el1
    eor  x11, x11, x12
    and  x11, x11, #0xffffff
    cbnz x11, 3f
    ldur x11, [x2, #60]
    cbz  x11, 3f
    mov  x12, #0x20000
    str  x11, [x19, #ST_GICR]
    str  x12, [x19, #(ST_GICR + 8)]
3:
.endm
#endif

// Entry point invoked by UEFI firmware: x0 = ImageHandle, x1 = EFI_SYSTEM_TABLE*
_start:
    stp  x29, x30, [sp, #-128]!
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]

    mov  x22, x0                // ImageHandle
    mov  x23, x1                // SystemTable
    ldr  x24, [x23, #0x60]      // BootServices

    // UEFI requires the MMU on. Without it memory behaves like a device and nothing could be protected.
    mov  x20, #0
    bl   boot_entry_class
    cbz  x0, uefi_abort

    // 1. Disable 5-minute UEFI watchdog timer: BootServices->SetWatchdogTimer(0, 0, 0, 0)
    ldr  x9, [x24, #0x100]
    cbz  x9, 1f
    mov  x0, #0
    mov  x1, #0
    mov  x2, #0
    mov  x3, #0
    blr  x9
1:
    // 2. Emit UEFI handoff trace via ConOut->OutputString
    addr x0, u16_uefi_hello
    bl   uefi_puts

    // 3. Allocate 32 MiB (8192 * 4 KiB) workspace below 4 GiB (fallback: any 64-bit address)
    mov  x9, #0xffffffff
    str  x9, [sp, #96]
    ldr  x10, [x24, #0x28]      // BootServices->AllocatePages
    mov  x0, #1                 // AllocateMaxAddress
    mov  x1, #1                 // EfiLoaderCode
    mov  x2, #WS_PAGES
    add  x3, sp, #96
    blr  x10
    cbz  x0, 2f

    str  xzr, [sp, #96]
    ldr  x10, [x24, #0x28]
    mov  x0, #0                 // AllocateAnyPages
    mov  x1, #1
    mov  x2, #WS_PAGES
    add  x3, sp, #96
    blr  x10
    cbnz x0, uefi_abort

2:  ldr  x25, [sp, #96]         // x25 = 160 MiB Workspace physical base
    mov  x9, x25
    mov  x11, #WS_ZERO_BYTES
    add  x10, x25, x11
3:  stp  xzr, xzr, [x9], #16
    cmp  x9, x10
    b.lo 3b
#ifndef ADAMANT_PROGRAM
    // Zero 256B superblock header of each of the 8 snapshot banks
    mov  x12, #0
    mov  x13, #COW_BANK_BYTES
31: madd x14, x12, x13, x10
    stp  xzr, xzr, [x14, #0]
    stp  xzr, xzr, [x14, #16]
    stp  xzr, xzr, [x14, #128]
    add  x12, x12, #1
    cmp  x12, #8
    b.lo 31b
#endif

    mov  x9, #WS_STATE_OFF
    add  x19, x25, x9
    str  x25, [x19, #ST_WS_BASE]

    // Record loaded PE32+ image physical span for 4-level MMU RO+X mapping
    addr x9, _start
    bic  x9, x9, #0xfff
    sub  x9, x9, #0x1000        // include 4 KiB PE32+ header page below _start (0x1000)
    addr x10, image_end
    add  x10, x10, #0xfff
    bic  x10, x10, #0xfff
    sub  x10, x10, x9
    str  x9,  [x19, #ST_EFI_IMAGE_BASE]
    str  x10, [x19, #ST_EFI_IMAGE_SIZE]

    // Safe defaults for Nitro/Graviton PSCI & SMP before ACPI scan
    mov  w9, #1
    str  w9, [x19, #ST_PSCI_USE_HVC]
    str  w9, [x19, #ST_SMP_CORES]

    // 4. Discover UART (SPCR/DSDT/FDT), FACP PSCI conduit, & MADT SMP cores
    bl   uefi_find_acpi_and_uart

    // 5. Discover Amazon ENA (0x1d0f:0xec20/0xec21) & EBS NVMe (class 0x010802)
    bl   uefi_find_pci_devices

    // Entropy, then the sealing key: both need firmware services.
    mov  x20, #0
    bl   uefi_collect_entropy
    cbz  x0, uefi_abort
    bl   uefi_seal_load
    cbz  x0, uefi_abort
#ifdef ADAMANT_PROGRAM
    bl   uefi_read_clock
#endif

    addr x0, u16_uefi_exit
    bl   uefi_puts

    // 6. GetMemoryMap + ExitBootServices (retry once per UEFI specification)
    mov  w26, #2
4:  mov  x9, #0x10000           // 64 KiB memory map buffer in WS_SCRATCH_COW_OFF
    str  x9, [sp, #96]
    str  xzr, [sp, #104]        // MapKey
    str  xzr, [sp, #112]        // DescriptorSize
    str  wzr, [sp, #120]        // DescriptorVersion

    ldr  x10, [x24, #0x38]      // BootServices->GetMemoryMap
    add  x0, sp, #96
    mov  x11, #WS_SCRATCH_COW_OFF
    add  x1, x25, x11
    add  x2, sp, #104
    add  x3, sp, #112
    add  x4, sp, #120
    blr  x10
    cbnz x0, 5f

    mov  x11, #WS_SCRATCH_COW_OFF
    add  x0, x25, x11
    ldr  x1, [sp, #96]
    ldr  x2, [sp, #112]
    mov  x3, x23
    bl   uefi_capture_runtime

    ldr  x10, [x24, #0xE8]      // BootServices->ExitBootServices
    mov  x0, x22
    ldr  x1, [sp, #104]
    blr  x10
    cbz  x0, bare_metal_entry
5:  subs w26, w26, #1
    b.ne 4b

uefi_abort:
    mov  x0, #-1
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp], #128
    ret

uefi_puts:
    stp  x29, x30, [sp, #-16]!
    ldr  x9, [x23, #0x40]       // ConOut
    cbz  x9, 1f
    ldr  x10, [x9, #0x08]       // OutputString
    cbz  x10, 1f
    mov  x1, x0
    mov  x0, x9
    blr  x10
1:  ldp  x29, x30, [sp], #16
    ret

// Scan ACPI 2.0 XSDT for SPCR (UART), FACP (PSCI HVC/SMC + DSDT fallback), & APIC/MADT (SMP cores)
uefi_find_acpi_and_uart:
    ldr  x9, [x23, #0x68]       // NumberOfTableEntries
    ldr  x10, [x23, #0x70]      // ConfigurationTable
    cbz  x9, 9f
    cbz  x10, 9f

    // EFI_ACPI_20_TABLE_GUID: 8868e871-e4f1-11d3-bc22-0080c73c8881
    movz x11, #0xe871
    movk x11, #0x8868, lsl #16
    movk x11, #0xe4f1, lsl #32
    movk x11, #0x11d3, lsl #48
    movz x12, #0x22bc
    movk x12, #0x8000, lsl #16
    movk x12, #0x3cc7, lsl #32
    movk x12, #0x8188, lsl #48

1:  ldp  x13, x14, [x10, #0]
    cmp  x13, x11
    b.ne 2f
    cmp  x14, x12
    b.eq 3f
2:  add  x10, x10, #24
    subs x9, x9, #1
    b.ne 1b
    b    8f

3:  ldr  x13, [x10, #16]        // RSDP
    cbz  x13, 9f
    ldur x14, [x13, #24]        // XsdtAddress
    cbz  x14, 9f
    ldr  w15, [x14, #0]         // "XSDT" = 0x54445358
    movz w16, #0x5358
    movk w16, #0x5444, lsl #16
    cmp  w15, w16
    b.ne 9f
    ldr  w15, [x14, #4]         // XSDT Length
    cmp  w15, #44
    b.lo 9f
    sub  w15, w15, #36
    lsr  w15, w15, #3
    add  x14, x14, #36
    mov  x7, #0                 // saved FACP pointer

    // Signatures: "SPCR" = 0x52435053, "FACP" = 0x50434146, "APIC" = 0x43495041
    movz w16, #0x5053
    movk w16, #0x5243, lsl #16
    movz w6,  #0x4146
    movk w6,  #0x5043, lsl #16
    movz w5,  #0x5041
    movk w5,  #0x4349, lsl #16

4:  cbz  w15, 5f
    ldur x17, [x14]
    add  x14, x14, #8
    sub  w15, w15, #1
    cbz  x17, 4b
    ldr  w0, [x17, #0]

    // Check FACP (FADT): record pointer & extract ArmBootArch (+129) PSCI_USE_HVC bit 1
    cmp  w0, w6
    b.ne 402f
    mov  x7, x17
    ldr  w1, [x17, #4]
    cmp  w1, #132
    b.lo 4b
    ldurh w1, [x17, #129]
    tbz  w1, #0, 4b             // bit 0 = PSCI_COMPLIANT
    ubfx w2, w1, #1, #1         // bit 1 = PSCI_USE_HVC
    str  w2, [x19, #ST_PSCI_USE_HVC]
    b    4b

402:// Check APIC (MADT): count enabled GICC entries (Type 0x0B)
    cmp  w0, w5
    b.ne 405f
    ldr  w1, [x17, #4]          // MADT Length
    cmp  w1, #46
    b.lo 4b
    add  x2, x17, #44           // Interrupt Controller Structures start at +44
    add  x3, x17, w1, uxtw      // MADT end
    mov  w4, #0                 // core count
403:add  x9, x2, #16
    cmp  x9, x3
    b.hi 404f
    ldrb w9,  [x2, #0]          // Type
    ldrb w10, [x2, #1]          // Record Length
    cmp  w10, #2
    b.lo 404f
#ifdef ADAMANT_PROGRAM
    gic_madt_record
    ldrb w9,  [x2, #0]
#endif
    cmp  w9, #0x0B              // GIC CPU Interface (GICC)
    b.ne 4035f
    cmp  w10, #16
    b.lo 4035f
    ldur w11, [x2, #12]         // Flags (bit 0 = Enabled)
    and  w11, w11, #1
    add  w4, w4, w11
4035:add x2, x2, w10, uxtw
    b    403b
404:cbz  w4, 4b
    str  w4, [x19, #ST_SMP_CORES]
    b    4b

405:// Check SPCR
    cmp  w0, w16
    b.ne 4b
    ldur x0, [x17, #44]         // SPCR SerialPort.Address
    cbz  x0, 4b
    str  x0, [x19, #ST_UART_BASE]
    ldrb w1, [x17, #36]
    mov  w2, #1                 // PL011 / SBSA
    cmp  w1, #0
    b.eq 41f
    cmp  w1, #1
    b.eq 41f
    cmp  w1, #18
    b.eq 41f
    cmp  w1, #19
    b.ne 42f
41: mov  w2, #2                 // NS16550
42: str  w2, [x19, #ST_UART_KIND]
    ldrb w3, [x17, #41]
    lsr  w3, w3, #3
    cmp  w3, #4
    mov  w4, #1
    csel w3, w3, w4, eq
    str  w3, [x19, #ST_UART_STRIDE]
    b    4b                     // continue scanning remaining XSDT entries for FACP/MADT!

5:  ldr  x0, [x19, #ST_UART_BASE]
    cbnz x0, 9f
    // Fallback 2: FACP -> DSDT "ARMH0011"
    cbz  x7, 8f
    ldr  w9, [x7, #4]
    mov  x10, #0
    cmp  w9, #148
    b.lo 51f
    ldur x10, [x7, #140]
51: cbnz x10, 52f
    ldr  w10, [x7, #40]
52: cbz  x10, 8f
    ldr  w11, [x10, #4]
    cmp  w11, #64
    b.lo 8f
    sub  w11, w11, #24
    add  x12, x10, #36
    add  x13, x10, x11

    movz x14, #0x5241
    movk x14, #0x484d, lsl #16
    movk x14, #0x3030, lsl #32
    movk x14, #0x3131, lsl #48
53: cmp  x12, x13
    b.hs 8f
    ldur x15, [x12]
    add  x12, x12, #1
    cmp  x15, x14
    b.ne 53b
    mov  w16, #96
54: cbz  w16, 53b
    cmp  x12, x13
    b.hs 8f
    ldrb w0, [x12]
    ldurb w1, [x12, #1]
    ldurb w2, [x12, #2]
    orr  w1, w1, w2, lsl #8
    cmp  w0, #0x86
    b.ne 55f
    cmp  w1, #0x0009
    b.ne 56f
    ldur w0, [x12, #4]
    b    57f
55: cmp  w0, #0x87
    b.ne 56f
    cmp  w1, #0x0017
    b.ne 56f
    ldur w0, [x12, #10]
    b    57f
56: add  x12, x12, #1
    sub  w16, w16, #1
    b    54b
57: cbz  x0, 53b
    str  x0, [x19, #ST_UART_BASE]
    mov  w1, #1
    str  w1, [x19, #ST_UART_KIND]
    str  w1, [x19, #ST_UART_STRIDE]
    b    9f

8:  // Fallback 3: Flattened Device Tree (EFI_DTB_TABLE_GUID) "pl011@<hex>"
    ldr  x9, [x23, #0x68]
    ldr  x10, [x23, #0x70]
    cbz  x9, 9f
    movz x11, #0x21d5
    movk x11, #0xb1b6, lsl #16
    movk x11, #0xf19c, lsl #32
    movk x11, #0x41a5, lsl #48
    movz x12, #0x0b83
    movk x12, #0x15d9, lsl #16
    movk x12, #0x692c, lsl #32
    movk x12, #0xe0aa, lsl #48
81: ldp  x13, x14, [x10, #0]
    cmp  x13, x11
    b.ne 82f
    cmp  x14, x12
    b.eq 83f
82: add  x10, x10, #24
    subs x9, x9, #1
    b.ne 81b
    b    9f
83: ldr  x13, [x10, #16]
    cbz  x13, 9f
    ldr  w14, [x13, #0]
    movz w15, #0x0dd0
    movk w15, #0xedfe, lsl #16
    cmp  w14, w15
    b.ne 9f
    ldr  w14, [x13, #4]
    rev  w14, w14
    cmp  w14, #64
    b.lo 9f
    cmp  w14, #0x100000
    mov  w15, #0x100000
    csel w14, w14, w15, lo
    sub  w14, w14, #16
    add  x15, x13, x14
84: cmp  x13, x15
    b.hs 9f
    ldur w0, [x13, #0]
    ldurh w1, [x13, #4]
    add  x13, x13, #1
    movz w2, #0x6c70
    movk w2, #0x3130, lsl #16
    cmp  w0, w2
    b.ne 84b
    mov  w2, #0x4031
    cmp  w1, w2
    b.ne 84b
    add  x16, x13, #5
    mov  x0, #0
85: ldrb w1, [x16], #1
    cbz  w1, 87f
    cmp  w1, #'0'
    b.lo 87f
    cmp  w1, #'9'
    b.hi 86f
    sub  w1, w1, #'0'
    lsl  x0, x0, #4
    orr  x0, x0, x1
    b    85b
86: orr  w1, w1, #0x20
    cmp  w1, #'a'
    b.lo 87f
    cmp  w1, #'f'
    b.hi 87f
    sub  w1, w1, #('a' - 10)
    lsl  x0, x0, #4
    orr  x0, x0, x1
    b    85b
87: cbz  x0, 84b
    str  x0, [x19, #ST_UART_BASE]
    mov  w1, #1
    str  w1, [x19, #ST_UART_KIND]
    str  w1, [x19, #ST_UART_STRIDE]
9:  ret

// Enumerate EFI_PCI_IO_PROTOCOL handles to discover ENA & NVMe physical MMIO BARs
uefi_find_pci_devices:
    stp  x29, x30, [sp, #-144]!
    stp  x25, x26, [sp, #16]
    stp  x27, x28, [sp, #32]

    str  xzr, [sp, #48]
    str  xzr, [sp, #56]
    ldr  x9, [x24, #0x138]      // LocateHandleBuffer
    cbz  x9, 9f
    mov  x0, #2
    addr x1, guid_pci_io
    mov  x2, #0
    add  x3, sp, #48
    add  x4, sp, #56
    blr  x9
    cbnz x0, 9f

    ldr  x25, [sp, #48]
    ldr  x26, [sp, #56]
    mov  x27, #0

1:  cmp  x27, x25
    b.hs 9f
    ldr  x0, [x26, x27, lsl #3]
    str  xzr, [sp, #64]
    ldr  x9, [x24, #0x98]       // HandleProtocol
    addr x1, guid_pci_io
    add  x2, sp, #64
    blr  x9
    cbnz x0, 8f
    ldr  x28, [sp, #64]
    cbz  x28, 8f

    ldr  x9, [x28, #0x30]       // PciIo->Pci.Read
    mov  x0, x28
    mov  x1, #2
    mov  x2, #0
    mov  x3, #10
    add  x4, sp, #72
    blr  x9
    cbnz x0, 8f

    ldr  w9, [sp, #72]
    and  w10, w9, #0xffff
    lsr  w11, w9, #16
    ldr  w12, [sp, #80]
    lsr  w12, w12, #8

    mov  w13, #0x1d0f
    cmp  w10, w13
    b.ne 3f
    mov  w13, #0xec20
    cmp  w11, w13
    b.eq 2f
    mov  w13, #0xec21
    cmp  w11, w13
    b.eq 2f
    mov  w13, #0x0ec2
    cmp  w11, w13
    b.ne 3f

2:  bl   pci_enable_device
    ldr  x9, [x28, #0x70]       // GetLocation
    cbz  x9, 21f
    mov  x0, x28
    add  x1, sp, #112
    add  x2, sp, #120
    add  x3, sp, #128
    add  x4, sp, #136
    blr  x9
    cbnz x0, 21f
    ldr  w9, [sp, #120]
    ldr  w10, [sp, #128]
    ldr  w11, [sp, #136]
    lsl  w9, w9, #8
    orr  w9, w9, w10, lsl #3
    orr  w9, w9, w11
    str  w9, [x19, #ST_ENA_BDF]
21: mov  w0, #0
    bl   pci_get_bar_phys
    cbz  x0, 22f
    str  x0, [x19, #ST_ENA_REGS]
    str  x1, [x19, #ST_ENA_BAR_LEN]
22: mov  w0, #2
    bl   pci_get_bar_phys
    str  x0, [x19, #ST_ENA_MEM]
    str  x1, [x19, #ST_ENA_MEM_LEN]
    b    8f

3:  movz w13, #0x0802
    movk w13, #0x0001, lsl #16
    cmp  w12, w13
    b.ne 8f
    ldr  x9, [x19, #ST_NVME_REGS]
    cbnz x9, 8f
    bl   pci_enable_device
    mov  w0, #0
    bl   pci_get_bar_phys
    str  x0, [x19, #ST_NVME_REGS]
    str  x1, [x19, #ST_NVME_BAR_LEN]

8:  add  x27, x27, #1
    b    1b

9:  ldp  x27, x28, [sp, #32]
    ldp  x25, x26, [sp, #16]
    ldp  x29, x30, [sp], #144
    ret

pci_enable_device:
    stp  x29, x30, [sp, #-32]!
    ldr  x9, [x28, #0x78]
    cbz  x9, 1f
    mov  x0, x28
    mov  x1, #1
    mov  x2, #0x06
    mov  x3, #0
    blr  x9
1:  str  wzr, [sp, #16]
    ldr  x9, [x28, #0x30]
    mov  x0, x28
    mov  x1, #2
    mov  x2, #4
    mov  x3, #1
    add  x4, sp, #16
    blr  x9
    ldr  w9, [sp, #16]
    orr  w9, w9, #0x06
    str  w9, [sp, #16]
    ldr  x9, [x28, #0x38]
    mov  x0, x28
    mov  x1, #2
    mov  x2, #4
    mov  x3, #1
    add  x4, sp, #16
    blr  x9
    ldp  x29, x30, [sp], #32
    ret

// w0 = BAR index, x28 = EFI_PCI_IO. Returns x0 = physical base (0 = none), x1 = length (0 = firmware did not say).
pci_get_bar_phys:
    stp  x29, x30, [sp, #-32]!
    str  w0, [sp, #16]
    str  xzr, [sp, #24]
    ldr  x9, [x28, #0x80]
    cbz  x9, 2f
    mov  w1, w0
    mov  x0, x28
    mov  x2, #0
    add  x3, sp, #24
    blr  x9
    cbnz x0, 2f
    ldr  x10, [sp, #24]
    cbz  x10, 2f
    ldrb w11, [x10, #0]
    cmp  w11, #0x8a
    b.ne 2f
    ldur x12, [x10, #38]
    cbz  x12, 3f
    ldur x0, [x10, #14]
    mov  x1, x12
    b    91f
2:  ldr  w9, [sp, #16]
    add  x10, sp, #120
    ldr  w11, [x10, x9, lsl #2]
    tbz  w11, #0, 21f
    b    3f
21: and  w12, w11, #0x6
    bic  w13, w11, #0xf
    mov  w0, w13
    cmp  w12, #0x4
    b.ne 9f
    add  w9, w9, #1
    ldr  w14, [x10, x9, lsl #2]
    orr  x0, x0, x14, lsl #32
    b    9f
3:  mov  x0, #0
9:  mov  x1, #0
91: ldp  x29, x30, [sp], #32
    ret

// ============================================================================
// Pure Bare-Metal Entry (UEFI Firmware Terminated via ExitBootServices)
// ============================================================================
// Which hand-over is this? UEFI leaves an identity map with the MMU on, at EL1 or EL2. Anything else is refused: without
// the MMU there is no W^X, no guard page and no EL0 to isolate a service in. x0 = 1 (EL1), 2 (EL2) or 0.
boot_entry_class:
    str  x30, [sp, #-16]!
    mrs  x0, CurrentEL
    ubfx x0, x0, #2, #2
    mov  x1, #0
    mov  x2, #0
    cmp  x0, #1
    b.ne 1f
    mrs  x1, sctlr_el1
    b    2f
1:  cmp  x0, #2
    b.ne 2f
    mrs  x1, sctlr_el2
    mrs  x2, hcr_el2
2:  invoke cpu_entry_class
    ldr  x30, [sp], #16
    ret

bare_metal_entry:
    msr  daifset, #15

    bl   boot_entry_class
    str  w0, [x19, #CPU_ENTRY_CLASS]
    addr x9, str_fail_entry
    cbz  x0, boot_fail

    // The generated code is written and then executed under the firmware's map: WXN has to be off until our own is in place.
    cmp  x0, #2
    b.eq 3f
    mrs  x10, sctlr_el1
    bic  x10, x10, #(1 << 19)
    msr  sctlr_el1, x10
    b    4f
3:  mrs  x10, sctlr_el2
    bic  x10, x10, #(1 << 19)
    msr  sctlr_el2, x10
    str  wzr, [x19, #ST_PSCI_USE_HVC]   // HVC would come back to our own EL2
4:  isb

    // Switch SP to guarded 252 KiB Adamant OS kernel stack (WS + 0x0000 sits unmapped below WS_STACK_BASE!)
    ldr  x25, [x19, #ST_WS_BASE]
    mov  x9, #WS_STACK_TOP
    add  x9, x25, x9
    mov  sp, x9

    mrs  x9, cntfrq_el0
    cbnz x9, 1f
    movz x9, #0x3B9A, lsl #16   // the firmware did not set it: 1 GHz as from Armv8.6 on; on a slower counter every wait is longer
    movk x9, #0xCA00
1:  str  x9, [x19, #ST_TIMER_HZ]
    mrs  x9, cntvct_el0
    str  x9, [x19, #ST_BOOT_TICKS]

    // 1. Two-Generation Native BAIFAI Self-Reassembly (Gen1 -> Gen2, both byte-checked == Reference!)
    mov  x20, #0
    mov  x9, #WS_STAGE1_OFF
    add  x23, x25, x9
    bl   rebuild_kernel
    mov  x9, #WS_STAGE2_OFF
    add  x23, x25, x9
    bl   rebuild_kernel

    // 2. Initialize 64-bit BAIFAI Executive State from Gen2!
    invoke os_initial
    mov  x21, x0
    ldr  w9, [x19, #ST_SMP_CORES]
    cmp  w9, #15
    mov  w10, #15
    csel w9, w9, w10, ls
    bfi  x21, x9, #28, #4       // smp_online

    // 3. Page tables, W^X and EL1. The vectors go in first where they can, so a mistake here is reported.
    bl   el0_prepare_code
    addr x9, str_fail_el0
    cbz  x0, boot_fail
    ldr  w9, [x19, #CPU_ENTRY_CLASS]
    cmp  w9, #1
    b.ne 5f
    bl   cpu_init_el1
5:  bl   mmu_init_strict_wx
    addr x9, str_fail_mmu
    cbz  x0, boot_fail
    mov  x3, #1
    mov  x0, x21
    mov  x1, #1                 // stage 1 = MMU_WX
    mov  x2, #2                 // bit 1 = mmu_wx
    invoke os_boot_advance
    mov  x21, x0

    // 4. Exception vectors, then the EL0 boundary they enforce
    bl   exceptions_init
    addr x9, str_fail_mmu
    cbz  x0, boot_fail
    bl   el0_self_test
#ifdef ADAMANT_PROGRAM
    bl   prog_init
#endif
    mov  x3, #1
    mov  x0, x21
    mov  x1, #2                 // stage 2 = IRQ_GIC
    mov  x2, #4                 // bit 2 = irq
    invoke os_boot_advance
    mov  x21, x0

    // 5. Cryptographic RFC Power-On Self-Test + Factotum Ed25519/X25519 + Dynamic X.509v3 Cert
    bl   crypto_boot_init
    cbz  x0, rebuild_fail
    mov  x3, x0
    mov  x0, x21
    mov  x1, #6                 // stage 6 = CRYPTO/TLS13
    mov  x2, #96                // bit 5 (crypto_post) | bit 6 (tls13)
    invoke os_boot_advance
    mov  x21, x0

    addr x0, str_boot_banner
    bl   uart_puts
    addr x0, str_boot_wx_on
    bl   uart_puts
    addr x0, str_boot_banner2
    bl   uart_puts

    // Which image this is: SHA-256 of all its loaded bytes, `payload_sha256` in proof/build_record.json. The image has no
    // relocations, so what is in memory is what was built. Every volume it writes carries this value under the MAC.
    addr x0, _start
    addr x1, image_data_end
    sub  x1, x1, x0
    staddr x2, ST_IMAGE_SHA256
#ifdef ADAMANT_PROGRAM
    bl   prog_image_sha256
#else
    bl   crypto_sha256
#endif
    addr x0, str_boot_image
    bl   uart_puts
    staddr x0, ST_IMAGE_SHA256
    bl   uart_put_hash
    addr x0, str_crlf
    bl   uart_puts
    ldr  w9, [x19, #CPU_EL0_READY]
    cbnz w9, 6f
    addr x0, str_warn_el0
    bl   uart_puts
6:

    // 6. Bare-Metal NVMe + 256-Bit SHA-256 Merkle CoW Volume Recovery & Signed A/B Boot Slot Check
    bl   nvme_init
    mov  x3, x0
    mov  x0, x21
    mov  x1, #4                 // stage 4 = NVME_COW
    mov  x2, #8                 // bit 3 = nvme
    invoke os_boot_advance
    mov  x21, x0

#ifdef ADAMANT_PROGRAM
    addr x0, str_boot_ptes + 1
    bl   uart_puts
    ldr  w0, [x19, #ST_MMU_PTE_CHECKED]
    bl   uart_put_dec
    addr x0, str_crlf
    bl   uart_puts
    bl   prog_storage
    bl   prog_boot
#else
    bl   storage_boot_recover
    addr x0, str_boot_nvme
    bl   uart_puts
    ldr  w0, [x19, #ST_NVME_ACTIVE_RING]
    bl   uart_put_dec
    addr x0, str_boot_gen
    bl   uart_puts
    ubfx x0, x21, #32, #15
    bl   uart_put_dec
    addr x0, str_boot_ptes
    bl   uart_puts
    ldr  w0, [x19, #ST_MMU_PTE_CHECKED]
    bl   uart_put_dec
    addr x0, str_crlf
    bl   uart_puts

    bl   auth_boot_init
#endif

    // 7. Bare-Metal AWS Nitro ENA NIC + Dual-Stack IPv4/IPv6 + IMDSv2 Hardware Identity
    bl   ena_init
    mov  x22, x0
    mov  x3, x0
    mov  x0, x21
    mov  x1, #5                 // stage 5 = ENA
    mov  x2, #16                // bit 4 = ena
    invoke os_boot_advance
    mov  x21, x0

    cbz  x22, 5f
    addr x0, str_boot_ena
    bl   uart_puts
    bl   uart_put_mac
    addr x0, str_crlf
    bl   uart_puts

    bl   net_boot_bringup
#ifdef ADAMANT_PROGRAM
    bl   prog_tell_id
#endif

    addr x0, str_boot_ip
    bl   uart_puts
    ldr  w0, [x19, #ST_OUR_IP]
    bl   uart_put_ipv4
    addr x0, str_boot_gw
    bl   uart_puts
    ldr  w0, [x19, #ST_GW_IP]
    bl   uart_put_ipv4
    addr x0, str_boot_iid
    bl   uart_puts
    add  x0, x19, #ST_IID_STR
    bl   uart_puts
    addr x0, str_crlf
    bl   uart_puts
    ldr  w9, [x19, #ST_OUR_IP]
    cbnz w9, 5f
    addr x0, str_boot_rx        // no address: what became of the frames that arrived?
    bl   uart_puts
    ldr  x0, [x19, #ST_RX_PKTS]
    bl   uart_put_dec
    addr x0, str_boot_rx_refused
    bl   uart_puts
    ldr  w0, [x19, #ST_ENA_RX_DROPS]
    bl   uart_put_dec
    addr x0, str_boot_rx_csum
    bl   uart_puts
    ldr  w0, [x19, #ST_L4_CSUM_BAD]
    bl   uart_put_dec
    addr x0, str_crlf
    bl   uart_puts

5:
#ifndef ADAMANT_PROGRAM
    addr x0, str_aud_boot
    mov  w1, #17
    mov  w2, #200
    bl   audit_record_event
#endif

    addr x0, str_boot_ready
    bl   uart_puts

    mov  w24, #0                // idle poll counter

// ============================================================================
// Adamant OS Zero-Shell AI Service Loop (Quota Scheduler + Post-TX PSCI Power)
// ============================================================================
os_main_loop:
    bl   ena_reap_tx

    // Check if an authenticated AI agent scheduled an instant PSCI reboot/shutdown
    ldr  w22, [x19, #ST_PENDING_POWER_OP]
    cbz  w22, 01f
    str  wzr, [x19, #ST_PENDING_POWER_OP]
    mov  w0, #5000              // 5 ms TX drain so TLS close_notify + TCP FIN clear ENA
    bl   delay_us
    bl   ena_reap_tx
    mov  w0, w22
    bl   psci_power_call

01: bl   ena_poll_rx
    cbz  w1, 1f
    mov  x22, x0                // pkt_ptr
    mov  w23, w1                // pkt_len

    // Starvation-free O(1) scheduler dispatch via verified BAIFAI bf_sched_pick & bf_sched_next_cursor
    mov  x0, #1
    ubfx x1, x21, #16, #4
    invoke sched_pick
    cbz  x0, 1f
    ubfx x0, x21, #16, #4
    invoke sched_next_cursor
    bfi  x21, x0, #16, #4

    mov  x0, x22
    mov  w1, w23
    bl   net_rx_packet
    bl   ena_refill_rx
    b    os_main_loop

1:  // Pump pending ACK-paced TCP TX windows and run the network timers (net_rx_packet runs them under load)
    add  w24, w24, #1
    tst  w24, #0x3f
    b.ne 11f
    bl   tcp_periodic_tick
11: mov  w0, #20
    bl   delay_us
    b    os_main_loop

// ============================================================================
// Two-Stage BAIFAI Native Instruction Reassembler
// ============================================================================
rebuild_kernel:
    stp  x29, x30, [sp, #-48]!
    stp  x24, x25, [sp, #16]
    stp  x26, x27, [sp, #32]

    addr x24, ops_begin
    addr x25, kernel_begin
    addr x9,  kernel_end
    sub  x26, x9, x25
    mov  x27, #0

1:  ldr  w0, [x24, x27]
    lsr  x1, x27, #2
    invoke emit
    cbz  w0, rebuild_fail
    str  w0, [x23, x27]
    add  x27, x27, #4
    cmp  x27, x26
    b.lo 1b
    dsb  sy

    mov  x27, #0
2:  ldr  w10, [x23, x27]
    ldr  w11, [x25, x27]
    cmp  w10, w11
    b.ne rebuild_fail
    add  x27, x27, #4
    cmp  x27, x26
    b.lo 2b

    // Clean D-cache & invalidate I-cache on hardware (EL1/EL2)
    mrs  x9, CurrentEL
    ubfx x9, x9, #2, #2
    cbz  x9, 35f
    mov  x27, #0
3:  add  x10, x23, x27
    dc   cvau, x10
    add  x27, x27, #64
    cmp  x27, x26
    b.lo 3b
    dsb  sy
    ic   iallu
    dsb  sy
    isb

35: sub  x20, x23, x25
    ldp  x26, x27, [sp, #32]
    ldp  x24, x25, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

rebuild_fail:
    mov  w0, #'F'
    bl   uart_putc
    b    cpu_halt

// x9 = why the kernel refuses to start.
boot_fail:
    mov  x0, x9
    bl   uart_puts
    b    cpu_halt

// ============================================================================
// Bare-Metal PL011 / SBSA / NS16550 UART Telemetry Output
// ============================================================================
uart_putc:
    ldr  x9, [x19, #ST_UART_BASE]
    cbz  x9, 9f
    and  w0, w0, #0xff
    ldr  w12, [x19, #ST_UART_KIND]
    cmp  w12, #2
    b.eq 5f
    mov  w10, #4096
1:  ldr  w11, [x9, #0x18]
    tbz  w11, #5, 2f
    subs w10, w10, #1
    b.ne 1b
2:  str  w0, [x9, #0x00]
    dmb  sy
    b    9f
5:  ldr  w13, [x19, #ST_UART_STRIDE]
    mov  w14, #5
    mul  w14, w14, w13
    mov  w10, #4096
6:  cmp  w13, #4
    b.eq 61f
    ldrb w11, [x9, x14]
    b    62f
61: ldr  w11, [x9, x14]
62: tbnz w11, #5, 7f
    subs w10, w10, #1
    b.ne 6b
7:  cmp  w13, #4
    b.eq 71f
    strb w0, [x9, #0]
    dmb  sy
    b    9f
71: str  w0, [x9, #0]
    dmb  sy
9:  ret

uart_puts:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x0
1:  ldrb w0, [x22], #1
    cbz  w0, 2f
    bl   uart_putc
    b    1b
2:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

uart_put_dec:
    stp  x29, x30, [sp, #-48]!
    add  x9, sp, #16
    mov  x1, x0
    mov  x0, x9
    bl   buf_put_u64
    strb wzr, [x0]
    add  x0, sp, #16
    bl   uart_puts
    ldp  x29, x30, [sp], #48
    ret

uart_put_ipv4:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  w22, w0
    lsr  w0, w22, #24
    bl   uart_put_dec
    mov  w0, #'.'
    bl   uart_putc
    ubfx w0, w22, #16, #8
    bl   uart_put_dec
    mov  w0, #'.'
    bl   uart_putc
    ubfx w0, w22, #8, #8
    bl   uart_put_dec
    mov  w0, #'.'
    bl   uart_putc
    and  w0, w22, #0xff
    bl   uart_put_dec
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

uart_put_mac:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, #0
1:  add  x9, x19, #ST_OUR_MAC_BYTES
    ldrb w10, [x9, x22]
    lsr  w0, w10, #4
    cmp  w0, #10
    add  w11, w0, #'0'
    add  w12, w0, #('a' - 10)
    csel w0, w11, w12, lo
    bl   uart_putc
    add  x9, x19, #ST_OUR_MAC_BYTES
    ldrb w10, [x9, x22]
    and  w0, w10, #15
    cmp  w0, #10
    add  w11, w0, #'0'
    add  w12, w0, #('a' - 10)
    csel w0, w11, w12, lo
    bl   uart_putc
    add  x22, x22, #1
    cmp  x22, #6
    b.hs 2f
    mov  w0, #':'
    bl   uart_putc
    b    1b
2:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

.section .text.boot,"ax"
#include "mmu.S"
.section .text.boot,"ax"
#include "exceptions_psci.S"
.section .text.boot,"ax"
#include "crypto_runtime.S"

#include "uefi_entropy.S"

#include "uefi_seal.S"
.section .text.boot,"ax"
#include "nvme_cow.S"

#include "el0.S"

#ifndef ADAMANT_PROGRAM
#include "svc_runtime.S"
#endif
.section .text.boot,"ax"
#include "ena.S"
.section .text.boot,"ax"
#include "net_dual.S"
.section .text.boot,"ax"
#ifdef ADAMANT_PROGRAM
#include "timer.S"
#include "program.S"
#else
#include "auth.S"
.section .text.boot,"ax"
#include "drafts.S"

#include "services_http_mcp.S"
#endif

.section .rodata.boot,"a"
.balign 8
guid_pci_io:
    .quad 0x4ca568b84cf5b200
    .quad 0x9a02503f3eb2ec9e

.balign 4
u16_uefi_hello:
    .short '[','A','D','A','M','A','N','T','-','U','E','F','I',']',' ','B','o','o','t','i','n','g',' '
    .short 'A','d','a','m','a','n','t',' ','O','S',' ','1','.','2',' ','(','A','R','M','6','4',' ','0','B','-','C',')',13,10,0
u16_uefi_exit:
    .short '[','A','D','A','M','A','N','T','-','U','E','F','I',']',' ','E','x','i','t','B','o','o','t'
    .short 'S','e','r','v','i','c','e','s',' ','-','>',' ','Z','e','r','o','-','S','h','e','l','l',' ','B','a','r','e','-','M','e','t','a','l',13,10,0

str_boot_banner:
    .asciz "ADAMANT-OS/1.2 ARM64 ZERO-SHELL\r\nS[BOOT] GEN1=OK GEN2="
str_boot_wx_on:
    .asciz "RO+X MMU_WX=1"
str_warn_el0:
    .asciz "[WARN] EL0 isolation failed its self-test: deployed services will not run\r\n"
str_fail_entry:
    .asciz "[FAIL] firmware did not hand over at EL1 or EL2 with the MMU on; not starting\r\n"
str_fail_mmu:
    .asciz "[FAIL] the W^X page tables are not in force; not starting\r\n"
str_fail_el0:
    .asciz "[FAIL] the service handler code cannot be moved to EL0; not starting\r\n"
str_boot_banner2:
    .asciz " CRYPTO_POST=OK FACTOTUM=ED25519 (0B C, 0B Rust)\r\n"
str_boot_image:
    .asciz "[IMAGE] sha256="
str_boot_nvme:
    .asciz "[MERKLE-COW] ring="
str_boot_gen:
    .asciz " gen="
str_boot_ptes:
    .asciz " wx_ptes="
str_boot_ena:
    .asciz "[ENA] mac="
str_boot_ip:
    .asciz "[NET] ipv4="
str_boot_gw:
    .asciz " gw="
str_boot_iid:
    .asciz " iid="
str_net_late:
    .asciz "[NET]"
str_boot_rx:
    .asciz "[NET] no address: frames="
str_boot_rx_refused:
    .asciz " refused="
str_boot_rx_csum:
    .asciz " bad_checksum="
str_boot_ready:
    .asciz "[PORTAL] LIVE TLS13=:443 HTTP=:80 ACP=/_acp MCP=/mcp SHELL=NONE\r\n"
str_aud_boot:
    .asciz "boot:adamant_live"
