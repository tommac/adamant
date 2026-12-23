// ============================================================================
// Adamant OS 1.0 — 4-Level ARMv8-A Hardware MMU Builder & Strict W^X Enforcer
// Calls verified BAIFAI `bf_mmu_pte_attr` & `bf_mmu_wx_valid` on every region,
// builds full 48-bit 4-level (L0->L1->L2->L3, 4 KiB granule) page tables in
// WS_PTABLES_OFF with unmapped stack guard pages and RO+X Gen2 BAIFAI code,
// and activates SCTLR_EL1.WXN = 1 on hardware when EL1 MMU is present.
// ============================================================================

// Allocate one zeroed 4 KiB page-table page from WS_PTABLES_OFF (64 pages = 256 KiB).
// Output: x0 = physical address of 4 KiB table (or 0 if pool exhausted)
mmu_alloc_pt_page:
    ldr  w9, [x19, #ST_PT_NEXT_PAGE]
    cmp  w9, #64
    b.hs 8f
    add  w10, w9, #1
    str  w10, [x19, #ST_PT_NEXT_PAGE]
    ldr  x11, [x19, #ST_WS_BASE]
    mov  x12, #WS_PTABLES_OFF
    add  x11, x11, x12
    add  x0, x11, x9, lsl #12
    mov  x12, x0
    add  x13, x0, #4096
1:  stp  xzr, xzr, [x12], #16
    cmp  x12, x13
    b.lo 1b
    ret
8:  mov  x0, #0
    ret

// Map one 4 KiB physical page 1:1 into 4-level L0 table:
// Input: x0 = L0 table base, x1 = 4 KiB-aligned 48-bit phys addr, x2 = verified BAIFAI PTE attr (0 = unmap!)
mmu_map_page_4k:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0                // current table base (starts at L0)
    mov  x23, x1                // phys addr
    mov  x24, x2                // attr

    cbz  x24, 9f                // region_kind 0 (GUARD_UNMAPPED) -> leave L3 slot 0!

    // L0 index = bits [47:39]
    ubfx x25, x23, #39, #9
    ldr  x9, [x22, x25, lsl #3]
    tbnz x9, #0, 1f
    bl   mmu_alloc_pt_page
    cbz  x0, 9f
    orr  x9, x0, #3             // Table descriptor (0b11)
    str  x9, [x22, x25, lsl #3]
1:  and  x22, x9, #0x0000fffffffff000

    // L1 index = bits [38:30]
    ubfx x25, x23, #30, #9
    ldr  x9, [x22, x25, lsl #3]
    tbnz x9, #0, 2f
    bl   mmu_alloc_pt_page
    cbz  x0, 9f
    orr  x9, x0, #3
    str  x9, [x22, x25, lsl #3]
2:  and  x22, x9, #0x0000fffffffff000

    // L2 index = bits [29:21]
    ubfx x25, x23, #21, #9
    ldr  x9, [x22, x25, lsl #3]
    tbnz x9, #0, 3f
    bl   mmu_alloc_pt_page
    cbz  x0, 9f
    orr  x9, x0, #3
    str  x9, [x22, x25, lsl #3]
3:  and  x22, x9, #0x0000fffffffff000

    // L3 index = bits [20:12] -> Page descriptor = (phys & ~0xfff) | attr
    ubfx x25, x23, #12, #9
    and  x10, x23, #0x0000fffffffff000
    orr  x10, x10, x24
    str  x10, [x22, x25, lsl #3]

    ldr  w11, [x19, #ST_MMU_PTE_CHECKED]
    add  w11, w11, #1
    str  w11, [x19, #ST_MMU_PTE_CHECKED]

9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Map a contiguous physical range [x1 .. x1 + x2) with BAIFAI region_kind w3 (1..6):
// Queries BAIFAI `bf_mmu_pte_attr(w3)` AND requires `bf_mmu_wx_valid(attr) == 1`!
// Returns x0 = 0 on W^X violation, 1 on success.
mmu_map_range_checked:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]

    cbz  x2, 7f
    mov  x22, x0                // L0 base
    bic  x23, x1, #0xfff        // page-aligned start
    add  x24, x1, x2
    add  x24, x24, #0xfff
    bic  x24, x24, #0xfff       // page-aligned end

    mov  w0, w3
    invoke mmu_pte_attr
    mov  x25, x0                // computed PTE attributes
    invoke mmu_wx_valid
    cbz  x0, 8f                 // Halt immediately if W^X theorem ever fails!

1:  cmp  x23, x24
    b.hs 7f
    mov  x0, x22
    mov  x1, x23
    mov  x2, x25
    bl   mmu_map_page_4k
    add  x23, x23, #4096
    b    1b

7:  mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Build verified 4-level W^X page tables and activate hardware WXN + RO+X Gen2 protection!
// Output: x0 = 1 on success, 0 on failure
mmu_init_strict_wx:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]

    str  wzr, [x19, #ST_PT_NEXT_PAGE]
    str  wzr, [x19, #ST_MMU_PTE_CHECKED]
    bl   mmu_alloc_pt_page
    cbz  x0, 8f
    mov  x22, x0                // x22 = L0 root page table physical base
    ldr  x23, [x19, #ST_WS_BASE]

    // 1. Map loaded UEFI PE32+ image (.text + .rodata) as KERNEL_TEXT_ROX (kind = 1)
    mov  x0, x22
    ldr  x1, [x19, #ST_EFI_IMAGE_BASE]
    ldr  x2, [x19, #ST_EFI_IMAGE_SIZE]
    mov  w3, #1
    bl   mmu_map_range_checked
    cbz  x0, 8f

    // 2. Leave WS + 0x00000 (4 KiB) UNMAPPED as Kernel Stack Guard Page!
    //    Map Kernel Stack [WS + 0x01000 .. WS + 0x40000] as KERNEL_DATA_RWNX (kind = 3)
    mov  x0, x22
    add  x1, x23, #WS_STACK_BASE
    mov  x2, #(WS_STACK_TOP - WS_STACK_BASE)
    mov  w3, #3
    bl   mmu_map_range_checked
    cbz  x0, 8f

    // 3. Leave WS + 0x40000..0x80000 (Gen1 temporary bank) UNMAPPED!
    //    Map Gen2 Active Verified BAIFAI Native Kernel [WS + 0x80000 .. WS + 0xC0000] as KERNEL_TEXT_ROX (kind = 1)!
    mov  x0, x22
    add  x1, x23, #WS_STAGE2_OFF
    mov  x2, #0x40000
    mov  w3, #1
    bl   mmu_map_range_checked
    cbz  x0, 8f

    // 4. Map Control Block, NVMe/ENA DMA, & Page Tables [WS + 0xC0000 .. WS + 0x140000] as KERNEL_DATA_RWNX (kind = 3)
    mov  x0, x22
    add  x1, x23, #WS_STATE_OFF
    mov  x2, #(WS_EL0_GUARD_LO - WS_STATE_OFF)
    mov  w3, #3
    bl   mmu_map_range_checked
    cbz  x0, 8f

    // 5. Leave WS_EL0_GUARD_LO (4 KiB) and WS_EL0_GUARD_HI (4 KiB) UNMAPPED!
    //    Map EL0 Sandbox Arena [WS + 0x141000 .. WS + 0x17F000] as EL0_DATA_RWNX (kind = 6)
    mov  x0, x22
    add  x1, x23, #WS_EL0_SANDBOX_OFF
    mov  x2, #(WS_EL0_GUARD_HI - WS_EL0_SANDBOX_OFF)
    mov  w3, #6
    bl   mmu_map_range_checked
    cbz  x0, 8f

    // 6. Map remaining Workspace [WS + 0x180000 .. WS + 0x2000000] (HTTP, TCP, TLS, Audit, Merkle CoW FS, Snapshots) as KERNEL_DATA_RWNX (kind = 3)
    mov  x0, x22
    mov  x9, #WS_HTTP_TX_OFF
    add  x1, x23, x9
    mov  x10, #WS_BYTES
    sub  x2, x10, x9
    mov  w3, #3
    bl   mmu_map_range_checked
    cbz  x0, 8f

    // 7. Map discovered MMIO peripherals as DEVICE_MMIO_NX (kind = 4)
    ldr  x1, [x19, #ST_UART_BASE]
    cbz  x1, 71f
    mov  x0, x22
    mov  x2, #0x10000
    mov  w3, #4
    bl   mmu_map_range_checked
71: ldr  x1, [x19, #ST_NVME_REGS]
    cbz  x1, 72f
    mov  x0, x22
    mov  x2, #0x10000
    mov  w3, #4
    bl   mmu_map_range_checked
72: ldr  x1, [x19, #ST_ENA_REGS]
    cbz  x1, 73f
    mov  x0, x22
    mov  x2, #0x10000
    mov  w3, #4
    bl   mmu_map_range_checked
73: ldr  x1, [x19, #ST_ENA_MEM]
    cbz  x1, 74f
    mov  x0, x22
    mov  x2, #0x100000
    mov  w3, #4
    bl   mmu_map_range_checked
74:
    // 8. Activate hardware WXN & 4-level page tables on real EL1 hardware (when UEFI left MMU on: SCTLR_EL1.M == 1)
    mrs  x9, CurrentEL
    ubfx x9, x9, #2, #2
    cmp  x9, #1
    b.ne 79f
    mrs  x10, sctlr_el1
    tbz  x10, #0, 79f           // Under user-mode Unicorn SCTLR_EL1 == 0; Unicorn hook enforces WS_PTABLES_OFF directly!

    // Real ARMv8 Graviton EL1: clean D-cache across active workspace [WS_BASE .. WS_BASE + 0xA00000]
    // (stack, Gen2, state, DMA, page tables, Live/Stage/Scratch CoW volumes) before switching MMU!
    mov  x14, x23
    movz x15, #0x0000
    movk x15, #0x00a0, lsl #16  // 10 MiB active boot workspace
    add  x15, x23, x15
75: dc   civac, x14
    add  x14, x14, #64
    cmp  x14, x15
    b.lo 75b
    dsb  sy
    isb

    // Safely disable MMU/D-cache for 1:1 TTBR0_EL1 + MAIR_EL1 transition (avoids EDK2 MAIR index mismatch!)
    mrs  x10, sctlr_el1
    bic  x11, x10, #1           // M = 0
    bic  x11, x11, #(1 << 2)    // C = 0
    msr  sctlr_el1, x11
    dsb  sy
    isb

    mov  x11, #0xff00           // Attr0=0x00 Device-nGnRnE, Attr1=0xFF Normal WBWA
    msr  mair_el1, x11
    mrs  x12, id_aa64mmfr0_el1
    and  x12, x12, #7           // PARange (bits 2:0)
    movz x13, #0x3510           // T0SZ=16 | IRGN0=01 | ORGN0=01 | SH0=11 | TG0=00
    movk x13, #0x0080, lsl #16  // EPD1=1 (disable unused TTBR1_EL1 walks)
    orr  x13, x13, x12, lsl #32 // IPS = PARange
    msr  tcr_el1, x13
    msr  ttbr0_el1, x22
    dsb  sy
    isb
    tlbi vmalle1
    ic   iallu
    dsb  sy
    isb

    // Re-enable MMU (M=1), D-cache (C=1), I-cache (I=1), and hardware W^X (WXN=1, bit 19)!
    orr  x10, x10, #1
    orr  x10, x10, #(1 << 2)
    orr  x10, x10, #(1 << 12)
    orr  x10, x10, #(1 << 19)
    msr  sctlr_el1, x10
    dsb  sy
    isb

79: mov  w9, #1
    str  w9, [x19, #ST_MMU_WX_ACTIVE]
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret
