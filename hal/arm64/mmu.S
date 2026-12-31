// ============================================================================
// Page tables, and the switch to them.
// Four levels, 4 KiB pages, identity mapped. Every descriptor is approved by bf_mmu_wx_valid before it is stored.
// Anything that cannot be mapped, installed or read back stops the boot: the kernel never runs without W^X.
// ============================================================================

// Kernel SCTLR_EL1: M, C, I, SA, WXN and the RES1 bits. Everything EL0 could be allowed stays trapped (cache
// maintenance, CTR_EL0, DC ZVA, WFI, WFE, DAIF).
.equ KERNEL_SCTLR_LO,       0x180D
.equ KERNEL_SCTLR_HI,       0x30D8
.equ KERNEL_MAIR_LO,        0xFF00          // attr0 = Device-nGnRnE, attr1 = Normal write-back
.equ KERNEL_MAIR_HI,        0x0044          // attr2 = Normal non-cacheable (memory shared with devices)

// One zeroed page-table page from WS_PTABLES_OFF (256 pages). x0 = its address, 0 when the pool is used up.
mmu_alloc_pt_page:
    ldr  w9, [x19, #ST_PT_NEXT_PAGE]
    cmp  w9, #256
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

// Map one page: x0 = L0 table, x1 = page-aligned physical address, x2 = attributes. x0 = 1, or 0 if the descriptor is
// not allowed, the page is already mapped differently, or no table page is left.
mmu_map_page_4k:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    lsr  x9, x23, #48
    cbnz x9, 8f
    cbz  x2, 8f
    orr  x24, x23, x2
    mov  x0, x24
    invoke mmu_wx_valid
    cbz  x0, 8f

    mov  w25, #39
1:  lsr  x9, x23, x25
    and  x9, x9, #511
    add  x22, x22, x9, lsl #3
    ldr  x9, [x22]
    cbnz x9, 2f
    bl   mmu_alloc_pt_page
    cbz  x0, 8f
    orr  x9, x0, #3
    str  x9, [x22]
2:  and  x22, x9, #0x0000fffffffff000
    sub  w25, w25, #9
    cmp  w25, #12
    b.hi 1b

    ubfx x9, x23, #12, #9
    add  x22, x22, x9, lsl #3
    ldr  x9, [x22]
    cbz  x9, 3f
    cmp  x9, x24
    b.ne 8f
    b    7f
3:  str  x24, [x22]
    ldr  w9, [x19, #ST_MMU_PTE_CHECKED]
    add  w9, w9, #1
    str  w9, [x19, #ST_MMU_PTE_CHECKED]
7:  mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Map [x1, x1 + x2) as region kind w3 (bf_mmu_pte_attr) into L0 table x0. x0 = 1, or 0 if any page could not be mapped.
mmu_map_range_checked:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    bic  x23, x1, #0xfff
    adds x24, x1, x2
    b.cs 8f
    cbz  x2, 8f
    adds x24, x24, #0xfff
    b.cs 8f
    bic  x24, x24, #0xfff
    mov  w0, w3
    invoke mmu_pte_attr
    mov  x25, x0
1:  mov  x0, x22
    mov  x1, x23
    mov  x2, x25
    bl   mmu_map_page_4k
    cbz  x0, 9f
    add  x23, x23, #4096
    cmp  x23, x24
    b.lo 1b
    b    9f
8:  mov  x0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Map a device BAR: x0 = L0 table, x1 = base (0 = no device), x2 = length (0 = the firmware did not say), x3 = most we
// use. A BAR of unknown length stays unmapped: ena_init, the low-latency queue and nvme_bringup check the length before
// their first access and do without the device. x0 = 1 / 0.
mmu_map_bar:
    cbz  x1, 1f
    cbz  x2, 1f
    cmp  x2, x3
    csel x2, x2, x3, lo
    mov  w3, #4
    b    mmu_map_range_checked
1:  mov  x0, #1
    ret

// {u32 first page, u32 pages, u32 kind} of the workspace. Pages in no row stay unmapped: the guard below the kernel
// stack, the first-generation code bank, and everything around the two EL0 regions.
.pushsection .rodata.boot,"a"
.balign 8
.balign 4
mmu_ws_map:
    .word WS_STACK_BASE >> 12,     (WS_STACK_TOP - WS_STACK_BASE) >> 12,          3
    .word WS_STAGE2_OFF >> 12,     (WS_STATE_OFF - WS_STAGE2_OFF) >> 12,          1
    .word WS_STATE_OFF >> 12,      (WS_NVME_OFF - WS_STATE_OFF) >> 12,            3
    .word WS_NVME_OFF >> 12,       (WS_PTABLES_OFF - WS_NVME_OFF) >> 12,          7
    .word WS_PTABLES_OFF >> 12,    (WS_EL0_GUARD_LO - WS_PTABLES_OFF) >> 12,      2
    .word WS_EL0_CODE_OFF >> 12,   WS_EL0_CODE_BYTES >> 12,                       5
    .word WS_EL0_STACK_OFF >> 12,  WS_EL0_STACK_BYTES >> 12,                      6
    .word WS_EL0_CHECKED_OFF >> 12, WS_EL0_CHECKED_BYTES >> 12,                   5
    .word WS_POST_GUARD_OFF >> 12, (WS_KERNEL_END - WS_POST_GUARD_OFF) >> 12,     3
    .word WS_PRG_STACK_OFF >> 12,  WS_PRG_STACK_BYTES >> 12,                      6
    .word WS_ARENA_OFF >> 12,      WS_ARENA_BYTES >> 12,                          6
mmu_ws_map_end:
.popsection

// Build the tables, install them, continue at EL1 and check what the CPU holds. x0 = 1 only if all of it worked.
// Entered at EL1 or EL2 with the firmware's MMU on (CPU_ENTRY_CLASS); returns at EL1 either way.
mmu_init_strict_wx:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  wzr, [x19, #ST_MMU_WX_ACTIVE]
    str  wzr, [x19, #ST_PT_NEXT_PAGE]
    str  wzr, [x19, #ST_MMU_PTE_CHECKED]
    bl   mmu_alloc_pt_page
    cbz  x0, 9f
    mov  x22, x0                // L0 table
    str  x22, [x19, #CPU_TTBR]
    ldr  x23, [x19, #ST_WS_BASE]

    ldr  x1, [x19, #ST_EFI_IMAGE_BASE]
    addr x2, program_begin
    sub  x2, x2, x1
    mov  w3, #1
    bl   mmu_map_range_checked
    cbz  x0, 9f
    mov  x0, x22
    addr x1, program_begin
    addr x2, program_end
    sub  x2, x2, x1
    mov  w3, #5                 // the program: EL0 may read and execute it, EL1 executes nothing of it
    bl   mmu_map_range_checked
    cbz  x0, 9f
    mov  x0, x22
    addr x1, sources_after      // what stands before that is mapped with the jobs
    ldr  x9, [x19, #ST_EFI_IMAGE_BASE]
    ldr  x10, [x19, #ST_EFI_IMAGE_SIZE]
    add  x2, x9, x10
    subs x2, x2, x1
    b.eq 11f
    mov  w3, #1
    bl   mmu_map_range_checked
    cbz  x0, 9f
11:

    addr x24, mmu_ws_map
    addr x25, mmu_ws_map_end
1:  ldp  w1, w2, [x24]
    ldr  w3, [x24, #8]
    add  x24, x24, #12
    add  x1, x23, x1, lsl #12
    lsl  x2, x2, #12
    mov  x0, x22
    bl   mmu_map_range_checked
    cbz  x0, 9f
    cmp  x24, x25
    b.lo 1b

    ldr  x1, [x19, #ST_UART_BASE]
    mov  x0, x22
    mov  x2, #0x1000
    mov  x3, x2
    bl   mmu_map_bar
    cbz  x0, 9f
    ldr  x1, [x19, #ST_NVME_REGS]
    ldr  x2, [x19, #ST_NVME_BAR_LEN]
    mov  x0, x22
    mov  x3, #0x10000
    bl   mmu_map_bar
    cbz  x0, 9f
    ldr  x1, [x19, #ST_ENA_REGS]
    ldr  x2, [x19, #ST_ENA_BAR_LEN]
    mov  x0, x22
    mov  x3, #0x10000
    bl   mmu_map_bar
    cbz  x0, 9f
    ldr  x1, [x19, #ST_ENA_MEM]
    ldr  x2, [x19, #ST_ENA_MEM_LEN]
    mov  x0, x22
    mov  x3, #0x100000
    bl   mmu_map_bar
    cbz  x0, 9f

    ldr  x1, [x19, #ST_GICD]
    mov  x0, x22
    mov  x2, #0x10000
    mov  x3, x2
    bl   mmu_map_bar
    cbz  x0, 9f
    ldr  x1, [x19, #ST_GICR]
    ldr  x2, [x19, #(ST_GICR + 8)]
    mov  x0, x22
    mov  x3, #GICR_RANGE_MAX
    bl   mmu_map_bar
    cbz  x0, 9f

    mov  x0, x22
    bl   mmu_map_jobs
    cbz  x0, 9f

    // Firmware's runtime memory last: if it does not fit, only its variable service is lost.
    mov  x0, x22
    bl   mmu_map_runtime
    str  w0, [x19, #ST_RT_READY]

    // Everything written so far, the EL0 code included, has to be visible to table walks, instruction fetches and
    // devices, whatever memory type is used for it next.
    mov  x0, x23
    mov  x1, #WS_ZERO_BYTES
    bl   mmu_clean_range
    ldr  x0, [x19, #ST_EFI_IMAGE_BASE]
    ldr  x1, [x19, #ST_EFI_IMAGE_SIZE]
    bl   mmu_clean_range

    movz x24, #KERNEL_MAIR_LO
    movk x24, #KERNEL_MAIR_HI, lsl #16
    mrs  x9, id_aa64mmfr0_el1
    and  x9, x9, #15            // PARange; 48 bits is the most this table format can address
    mov  x10, #5
    cmp  x9, x10
    csel x9, x9, x10, lo
    movz x25, #0x3510           // T0SZ = 16, inner and outer write-back walks, inner shareable, 4 KiB
    movk x25, #0x8080, lsl #16  // TG1 = 4 KiB, EPD1 = 1: no walks through TTBR1_EL1
    orr  x25, x25, x9, lsl #32
    movz x26, #KERNEL_SCTLR_LO
    movk x26, #KERNEL_SCTLR_HI, lsl #16

    ldr  w9, [x19, #CPU_ENTRY_CLASS]
    cmp  w9, #2
    b.eq 5f

    // EL1. The old and the new tables describe the same memory with different sizes and types, so nothing may be
    // translated between them: the MMU goes off, and no data is touched until it is on again.
    mrs  x9, sctlr_el1
    bic  x9, x9, #1
    bic  x9, x9, #(1 << 2)
    msr  sctlr_el1, x9
    isb
    msr  mair_el1, x24
    msr  tcr_el1, x25
    msr  ttbr0_el1, x22
    msr  ttbr1_el1, xzr
    isb
    tlbi vmalle1
    ic   iallu
    dsb  nsh
    isb
    msr  sctlr_el1, x26
    isb
    b    6f

5:  mov  x0, x22
    mov  x1, x24
    mov  x2, x25
    mov  x3, x26
    bl   cpu_drop_to_el1        // returns at EL1 with the new tables on

6:  bl   cpu_init_el1
    mrs  x0, sctlr_el1
    mrs  x1, ttbr0_el1
    eor  x1, x1, x22
    mrs  x2, tcr_el1
    eor  x2, x2, x25
    mrs  x3, mair_el1
    eor  x3, x3, x24
    invoke mmu_active_ok
    mrs  x9, CurrentEL
    cmp  x9, #(1 << 2)
    csel x0, x0, xzr, eq
    str  w0, [x19, #ST_MMU_WX_ACTIVE]
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Clean and invalidate [x0, x0 + x1) to memory.
mmu_clean_range:
    mrs  x9, ctr_el0
    ubfx x9, x9, #16, #4        // log2 words of the smallest data cache line
    mov  x10, #4
    lsl  x10, x10, x9
    add  x1, x0, x1
    sub  x11, x10, #1
    bic  x0, x0, x11
1:  dc   civac, x0
    add  x0, x0, x10
    cmp  x0, x1
    b.lo 1b
    dsb  sy
    ret

// Leave EL2 for good: x0 = L0 table, x1 = MAIR, x2 = TCR, x3 = SCTLR of EL1. Returns to the caller at EL1 on the same stack.
// With HCR_EL2.E2H set (it cannot be cleared on some CPUs) the EL1 registers are reached under their EL12 names and
// CPTR_EL2 and CNTHCTL_EL2 have another layout.
cpu_drop_to_el1:
    msr  daifset, #15
    mrs  x9, hcr_el2
    and  x9, x9, #(1 << 34)     // keep E2H
    orr  x9, x9, #(1 << 31)     // EL1 is AArch64
    orr  x9, x9, #(3 << 40)     // pointer authentication does not trap
    msr  hcr_el2, x9
    isb
    mrs  x9, midr_el1
    msr  vpidr_el2, x9
    mrs  x9, mpidr_el1
    msr  vmpidr_el2, x9
    msr  cntvoff_el2, xzr
    mrs  x9, id_aa64pfr0_el1
    ubfx x9, x9, #24, #4
    cbz  x9, 11f
    mrs  x9, S3_4_C12_C9_5      // ICC_SRE_EL2: EL1 has the registers of its interrupt controller
    orr  x9, x9, #15
    msr  S3_4_C12_C9_5, x9
    isb
    msr  S3_4_C12_C11_0, xzr    // ICH_HCR_EL2: none of them is virtual
11:
    msr  hstr_el2, xzr
    msr  vttbr_el2, xzr
    mrs  x9, id_aa64dfr0_el1
    ubfx x9, x9, #8, #4         // PMUVer
    sub  x9, x9, #1
    cmp  x9, #14
    mov  x10, #0
    b.hs 1f
    mrs  x10, pmcr_el0
    ubfx x10, x10, #11, #5      // HPMN = all event counters
1:  msr  mdcr_el2, x10
    mrs  x9, id_aa64mmfr0_el1
    ubfx x9, x9, #56, #4        // FEAT_FGT: no fine-grained traps
    cbz  x9, 2f
    msr  S3_4_C1_C1_4, xzr      // HFGRTR_EL2
    msr  S3_4_C1_C1_5, xzr      // HFGWTR_EL2
    msr  S3_4_C1_C1_6, xzr      // HFGITR_EL2
    msr  S3_4_C3_C1_4, xzr      // HDFGRTR_EL2
    msr  S3_4_C3_C1_5, xzr      // HDFGWTR_EL2
2:  addr x9, el2_vector_table
    msr  vbar_el2, x9
    mrs  x9, hcr_el2
    tbnz x9, #34, 3f

    mov  x9, #0x33ff            // RES1 bits, no floating-point trap
    msr  cptr_el2, x9
    mov  x9, #3                 // EL1 reads the physical counter and timer
    msr  cnthctl_el2, x9
    msr  mair_el1, x1
    msr  tcr_el1, x2
    msr  ttbr0_el1, x0
    msr  ttbr1_el1, xzr
    msr  sctlr_el1, x3
    b    4f

3:  mov  x9, #(3 << 20)
    msr  cptr_el2, x9
    mov  x9, #(3 << 10)
    msr  cnthctl_el2, x9
    msr  S3_5_C10_C2_0, x1      // MAIR_EL12
    msr  S3_5_C2_C0_2, x2       // TCR_EL12
    msr  S3_5_C2_C0_0, x0       // TTBR0_EL12
    msr  S3_5_C2_C0_1, xzr      // TTBR1_EL12
    msr  S3_5_C1_C0_0, x3       // SCTLR_EL12

4:  isb
    tlbi alle1
    ic   iallu
    dsb  nsh
    isb
    mov  x9, sp
    msr  sp_el1, x9
    msr  elr_el2, x30
    mov  x9, #0x3c5             // EL1h, everything masked
    msr  spsr_el2, x9
    eret

// Map the runtime regions uefi_capture_runtime recorded, L0 table x0. x0 = 1 when the variable service can be called.
mmu_map_runtime:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    ldr  w23, [x19, #CPU_RT_COUNT]
    cbz  w23, 8f
    mov  x24, #ST_RT_REGIONS
    add  x24, x19, x24
    mov  x25, #0                // 1 once the service's own address is in executable memory
1:  ldp  x1, x2, [x24], #16
    and  w3, w1, #7
    bic  x1, x1, #7
    lsl  x2, x2, #12
    ldr  x9, [x19, #ST_WS_BASE]  // never inside the workspace: its unmapped pages are guards
    mov32 x10, WS_BYTES
    add  x10, x9, x10
    cmp  x1, x10
    b.hs 2f
    add  x11, x1, x2
    cmp  x11, x9
    b.hi 8f
2:  cmp  w3, #1
    b.ne 3f
    ldr  x9, [x19, #ST_RT_SETVAR]
    sub  x9, x9, x1
    cmp  x9, x2
    csinc x25, x25, xzr, hs
3:  mov  x0, x22
    bl   mmu_map_range_checked
    cbz  x0, 8f
    subs w23, w23, #1
    b.ne 1b
    mov  x0, x25
    b    9f
8:  mov  x0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Record firmware's runtime memory. Called between GetMemoryMap and ExitBootServices (x20 = 0):
// x0 = memory map, x1 = its size, x2 = descriptor size, x3 = SystemTable. The memory map names the regions; only the memory
// attributes table says which part is code and which is data, so without it nothing is recorded and the kernel
// runs without the variable service. Changes nothing the firmware can see.
uefi_capture_runtime:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    str  wzr, [x19, #CPU_RT_COUNT]
    str  xzr, [x19, #ST_RT_SETVAR]
    mov  x22, x0
    add  x23, x0, x1
    mov  x24, x2
    mov  x25, x3
    mov  x26, #0                // pages of runtime code and data in the memory map
    cmp  x24, #40
    b.lo 8f
1:  add  x9, x22, x24
    cmp  x9, x23
    b.hi 3f
    ldr  x10, [x22, #32]
    tbz  x10, #63, 2f
    ldr  w9, [x22]
    sub  w9, w9, #5
    cmp  w9, #1
    b.hi 11f
    ldr  x10, [x22, #24]
    add  x26, x26, x10
    b    2f
11: mov  x0, x22
    bl   rt_region_add
    cbz  x0, 8f
2:  add  x22, x22, x24
    b    1b

3:  ldr  x9, [x25, #0x68]       // configuration tables
    ldr  x10, [x25, #0x70]
    movz x11, #0x911d           // EFI_MEMORY_ATTRIBUTES_TABLE_GUID
    movk x11, #0xdcfa, lsl #16
    movk x11, #0x26eb, lsl #32
    movk x11, #0x469f, lsl #48
    movz x12, #0x20a2
    movk x12, #0xb738, lsl #16
    movk x12, #0x46dc, lsl #32
    movk x12, #0x2012, lsl #48
4:  cbz  x9, 8f
    ldp  x13, x14, [x10]
    ldr  x22, [x10, #16]
    add  x10, x10, #24
    sub  x9, x9, #1
    cmp  x13, x11
    ccmp x14, x12, #0, eq
    b.ne 4b
    cbz  x22, 8f
    ldp  w27, w24, [x22, #4]    // entries, descriptor size
    cmp  w24, #40
    b.lo 8f
    add  x22, x22, #16
5:  cbz  w27, 6f
    ldr  w9, [x22]
    sub  w9, w9, #5
    cmp  w9, #1
    b.hi 8f
    mov  x0, x22
    bl   rt_region_add
    cbz  x0, 8f
    ldr  x9, [x22, #24]
    sub  x26, x26, x9
    add  x22, x22, x24
    sub  w27, w27, #1
    b    5b
6:  cbnz x26, 8f                // the two tables disagree on how much there is
    ldr  x9, [x25, #0x58]       // RuntimeServices->SetVariable
    cbz  x9, 8f
    ldr  x9, [x9, #0x58]
    str  x9, [x19, #ST_RT_SETVAR]
    b    9f
8:  str  wzr, [x19, #CPU_RT_COUNT]
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// Append the EFI memory descriptor at x0. x0 = 1, or 0 if it may not be mapped or the list is full.
rt_region_add:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x0
    ldr  w0, [x22]
    ldr  x1, [x22, #32]
    invoke fw_region_kind
    cbz  x0, 9f
    ldr  x9, [x22, #8]
    ldr  x10, [x22, #24]
    mov  x12, x0
    mov  x0, #0
    tst  x9, #0xfff
    b.ne 9f
    cbz  x10, 9f
    lsr  x11, x10, #36
    cbnz x11, 9f
    orr  x9, x9, x12
    ldr  w11, [x19, #CPU_RT_COUNT]
    cmp  w11, #RT_REGIONS_MAX
    b.hs 9f
    mov  x12, #ST_RT_REGIONS
    add  x12, x19, x12
    add  x12, x12, x11, lsl #4
    stp  x9, x10, [x12]
    add  w11, w11, #1
    str  w11, [x19, #CPU_RT_COUNT]
    mov  x0, #1
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Firmware's SetVariable after ExitBootServices: x0 = name16, x1 = guid, w2 = attributes, x3 = size, x4 = data.
// Returns the EFI status, EFI_UNSUPPORTED while ST_RT_READY is 0. A fault inside the firmware ends the call with
// EFI_DEVICE_ERROR and the service is not called again.
uefi_rt_set_variable:
    ldr  w9, [x19, #ST_RT_READY]
    cbz  w9, 8f
    stp  x29, x30, [sp, #-96]!
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    mov  x9, sp
    str  x9, [x19, #CPU_SAVED_SP]
    mov  w9, #CPU_M_FIRMWARE
    str  w9, [x19, #CPU_MODE]
    ldr  x9, [x19, #ST_RT_SETVAR]
    blr  x9
fw_call_end:
    msr  daifset, #15
    mrs  x19, tpidr_el1
    ldr  x9, [x19, #CPU_SAVED_SP]
    mov  sp, x9
    str  wzr, [x19, #CPU_MODE]
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret
8:  mov  x0, #3
    orr  x0, x0, #(1 << 63)
    ret
