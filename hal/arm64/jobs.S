// ============================================================================
// Jobs. The image has more programs than the one that serves: BAIFAI's own tools. That one can start one of them on a task and look later
// what became of it. A job runs at EL0 under page tables of its own, which have nothing but the tools' code, its memory and the four parts of
// the kernel that an exception needs. It gets one task, gives one answer, and can reach no disk, no network, no clock and no random number, so the same
// task has the same answer. The timer ends each slice of its time; between two the network is served. Its memory and its time are fixed when
// it starts, and whatever becomes of it, the first program goes on as before. A machine whose timer cannot interrupt has no jobs.
//   Its calls: 1 next, 2 take, 3 say, 4 log (kept as the answer of a job that traps), 5 clock (0), 10 trap. Every other one is refused.
// ============================================================================

.pushsection .rodata.jobs,"a"
.balign 4096
jobs_begin:
job_tools:
    .incbin "tools.img"
.balign 4096
jobs_end:
// What the image was made of, a file for each source, as the tools read them. The kernel can read it, and puts it before a task that asks for it.
sources_begin:
    .incbin "sources.img"
sources_end:
.balign 4096
sources_after:
.popsection

.equ JOB_SLICE_SHIFT,       11              // a slice is a second >> 11: 488 us
.equ JOB_LOG_MAX,           4096
.equ JOB_SECONDS_MAX,       3600
.equ JOB_WHY_TIME,          65
.equ JOB_WHY_FAULT,         66
.equ JOB_WAIT_MAX,          250000          // us that a look may wait
.equ JOB_TABLE,             16              // most programs that the head of tools.img lists

.equ JOB_RUNNING_HEAD,      15
.pushsection .rodata.boot,"a"
job_running:
    .word 7
    .ascii "running"
.popsection

// Before ExitBootServices: x24 = BootServices. The largest of 1024, 512, 256 and 128 MiB that there is, if there is a timer that can end a slice.
uefi_job_memory:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    ldr  x9, [x19, #ST_GICR]
    cbz  x9, 9f
    mov  x22, #0x40000          // pages
1:  str  xzr, [sp, #32]
    ldr  x10, [x24, #0x28]      // BootServices->AllocatePages
    mov  x0, #0                 // AllocateAnyPages
    mov  x1, #2                 // EfiLoaderData
    add  x2, x22, #512          // and what it takes to start at 2 MiB
    add  x3, sp, #32
    blr  x10
    cbz  x0, 2f
    lsr  x22, x22, #1
    cmp  x22, #0x8000
    b.hs 1b
    b    9f
2:  ldr  x9, [sp, #32]
    mov  x10, #(JOB_BLOCK - 1)
    add  x9, x9, x10
    bic  x9, x9, x10
    staddr x11, ST_JOB
    str  x9, [x11, #JOB_BASE]
    lsl  x9, x22, #12
    mov  x10, #JOB_ARENA_OFF
    sub  x9, x9, x10
    str  x9, [x11, #JOB_ARENA_BYTES]
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Map x2 bytes at x1 in blocks of 2 MiB as region kind w3 into L0 table x0. x0 = 1, or 0 if one of them could not be mapped.
mmu_map_blocks:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0
    mov  x23, x1
    add  x24, x1, x2
    orr  x9, x1, x2
    tst  x9, #(JOB_BLOCK - 1)
    b.ne 8f
    lsr  x9, x24, #48
    cbnz x9, 8f
    mov  w0, w3
    invoke mmu_pte_attr
    mov  x25, x0
1:  orr  x26, x23, x25
    mov  x0, x26
    invoke mmu_wx_valid         // the rule for a page. A block has the same rights in the same bits, and only its bit 1 is another.
    cbz  x0, 8f
    mov  x27, x22
    mov  w3, #39
2:  lsr  x9, x23, x3
    and  x9, x9, #511
    add  x27, x27, x9, lsl #3
    cmp  w3, #21
    b.eq 4f
    ldr  x9, [x27]
    cbnz x9, 3f
    str  x3, [sp, #-16]!
    bl   mmu_alloc_pt_page
    ldr  x3, [sp], #16
    cbz  x0, 8f
    orr  x9, x0, #3
    str  x9, [x27]
3:  and  x27, x9, #0x0000fffffffff000
    sub  w3, w3, #9
    b    2b
4:  ldr  x9, [x27]
    cbnz x9, 8f
    and  x9, x26, #~2
    str  x9, [x27]
    ldr  w9, [x19, #ST_MMU_PTE_CHECKED]
    add  w9, w9, #1
    str  w9, [x19, #ST_MMU_PTE_CHECKED]
    add  x23, x23, #JOB_BLOCK
    cmp  x23, x24
    b.lo 1b
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// While the page tables are built: x0 = the kernel's L0 table. The box goes into that one, the job's tables get what a job needs. x0 = 1 / 0
mmu_map_jobs:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    addr x1, jobs_begin
    addr x2, sources_after
    sub  x2, x2, x1
    mov  w3, #2
    bl   mmu_map_range_checked
    cbz  x0, 9f
    staddr x24, ST_JOB
    ldr  x23, [x24, #JOB_BASE]
    mov  x0, #1
    cbz  x23, 9f
    mov  x0, x22
    mov  x1, x23
    mov  x2, #JOB_BOX_BYTES
    mov  w3, #3
    bl   mmu_map_blocks
    cbz  x0, 9f

    bl   mmu_alloc_pt_page
    cbz  x0, 9f
    mov  x22, x0
    str  x22, [x24, #PRG_TTBR]
    ldr  x1, [x19, #ST_EFI_IMAGE_BASE]  // the kernel's code and constants
    addr x2, program_begin
    sub  x2, x2, x1
    mov  w3, #1
    bl   mmu_map_range_checked
    cbz  x0, 9f
    mov  x0, x22
    addr x1, jobs_begin
    addr x2, jobs_end
    sub  x2, x2, x1
    mov  w3, #5
    bl   mmu_map_range_checked
    cbz  x0, 9f
    ldr  x25, [x19, #ST_WS_BASE]
    mov  x0, x22
    mov  x9, #WS_STACK_BASE
    add  x1, x25, x9
    mov  x2, #(WS_STACK_TOP - WS_STACK_BASE)
    mov  w3, #3
    bl   mmu_map_range_checked
    cbz  x0, 9f
    mov  x0, x22
    mov  x9, #WS_STAGE2_OFF
    add  x1, x25, x9
    mov  x2, #(WS_STATE_OFF - WS_STAGE2_OFF)
    mov  w3, #1
    bl   mmu_map_range_checked
    cbz  x0, 9f
    mov  x0, x22
    mov  x9, #WS_STATE_OFF
    add  x1, x25, x9
    mov  x2, #(WS_NVME_OFF - WS_STATE_OFF)
    mov  w3, #3
    bl   mmu_map_range_checked
    cbz  x0, 9f
    mov  x0, x22
    mov  x1, x23
    mov  x2, #JOB_BOX_BYTES
    mov  w3, #3
    bl   mmu_map_blocks
    cbz  x0, 9f
    mov  x0, x22
    mov  x9, #JOB_STACK_OFF
    add  x1, x23, x9
    mov  x2, #JOB_STACK_BYTES
    mov  w3, #6
    bl   mmu_map_blocks
    cbz  x0, 9f
    mov  x0, x22
    mov  x9, #JOB_ARENA_OFF
    add  x1, x23, x9
    ldr  x2, [x24, #JOB_ARENA_BYTES]
    mov  w3, #6
    bl   mmu_map_blocks
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// After timer_init, w0 = its result, which it keeps: can this machine have jobs?
job_init:
    staddr x11, ST_JOB
    ldr  x9, [x11, #JOB_BASE]
    cmp  w0, #0
    ccmp x9, #0, #4, ne
    cset w9, ne
    str  w9, [x11, #JOB_READY]
    ret

// ---- what the first program asks for ------------------------------------------------------------------------
// 19 number of the program, address and length of its task, seconds that it may compute | what stands before the task << 32: 1 = the sources that are in
// the image, 2 = the image as it runs, as a file with the name "running" -> 0
prog_op_job:
    mov  x23, x0
    mov  x24, x1
    mov  x25, x2
    ldp  w26, w28, [x22, #(PRG_X + 24)]
    cmp  w28, #3
    b.hi prog_refused
    mov  x0, x24
    mov  x1, x25
    bl   prog_shown
    cbz  x0, prog_refused
    staddr x27, ST_JOB
    ldr  w0, [x27, #JOB_STATE]
    mov  x1, x23
    addr x2, job_tools
    ldr  w2, [x2, #4]
    mov  x3, x25
    addr x9, sources_begin
    addr x10, sources_end
    sub  x10, x10, x9
    tst  w28, #1
    csel x10, x10, xzr, ne
    add  x3, x3, x10
    addr x9, _start
    addr x10, image_data_end
    sub  x10, x10, x9
    add  x10, x10, #JOB_RUNNING_HEAD
    tst  w28, #2
    csel x10, x10, xzr, ne
    add  x3, x3, x10
    ldr  w9, [x27, #JOB_READY]
    cmp  w9, #0
    csel x2, x2, xzr, ne
    invoke job_admit
    cbz  x0, 8f
    sub  x9, x26, #1
    mov  x10, #JOB_SECONDS_MAX
    cmp  x9, x10
    b.hs prog_refused
    ldr  x0, [x27, #JOB_BASE]
    tbz  w28, #0, 3f
    addr x1, sources_begin
    addr x2, sources_end
    sub  x2, x2, x1
    bl   job_copy
3:  tbz  w28, #1, 4f
    addr x1, job_running
    mov  x2, #(JOB_RUNNING_HEAD - 4)
    bl   job_copy
    addr x1, _start
    addr x2, image_data_end
    sub  x9, x2, x1
    str  w9, [x0], #4
    addr x2, program_begin
    sub  x2, x2, x1
    bl   job_copy
    addr x1, program_begin
    addr x2, program_end
    sub  x2, x2, x1
    bl   user_get               // the kernel reads what EL0 can read only as EL0 does
    addr x1, program_end
    addr x2, image_data_end
    sub  x2, x2, x1
    bl   job_copy
4:  mov  x1, x24
    mov  x2, x25
    bl   user_get
    ldr  x9, [x27, #JOB_BASE]
    sub  x9, x0, x9
    str  x9, [x27, #JOB_LEN]
    ldr  x9, [x19, #ST_TIMER_HZ]
    mul  x9, x9, x26
    str  x9, [x27, #PRG_LIMIT]
    str  xzr, [x27, #JOB_USED]
    str  wzr, [x27, #JOB_WHY]
    str  wzr, [x27, #JOB_TAKEN]
    str  w23, [x27, #JOB_TOOL]
    ldr  w9, [x27, #JOB_STARTS]
    add  w9, w9, #1
    str  w9, [x27, #JOB_STARTS]

    mov  x9, #0                 // its registers as at the start
1:  str  xzr, [x27, x9]
    add  x9, x9, #8
    cmp  x9, #PRG_REGS_BYTES
    b.lo 1b
    add  x10, x27, #PRG_V
    mov  x9, #0
2:  str  xzr, [x10, x9]
    add  x9, x9, #8
    cmp  x9, #512
    b.lo 2b
    ldr  x9, [x27, #JOB_BASE]
    mov  x10, #JOB_ARENA_OFF
    add  x10, x9, x10
    str  x10, [x27, #PRG_ARENA]
    ldr  x11, [x27, #JOB_ARENA_BYTES]
    stp  x10, x11, [x27, #PRG_X]
    mov  x10, #JOB_STACK_BYTES
    str  x10, [x27, #(PRG_X + 16)]
    mov  x10, #(JOB_STACK_OFF + JOB_STACK_BYTES)
    add  x9, x9, x10
    str  x9, [x27, #PRG_SP]
    addr x9, job_tools
    add  x10, x9, x23, lsl #3
    ldr  w10, [x10, #8]
    add  x9, x9, x10
    str  x9, [x27, #PRG_PC]
    ldr  x9, [x22, #PRG_START_STATE]
    str  x9, [x27, #PRG_PSTATE]
    mov  w9, #1
    str  w9, [x27, #JOB_STATE]
    mov  x0, #0
    b    prog_answer
8:  mov  x0, #-16
    b    prog_answer

// x2 bytes from x1 to x0, which then stands behind them
job_copy:
    subs x2, x2, #16
    b.lo 2f
1:  ldp  x9, x10, [x1], #16
    stp  x9, x10, [x0], #16
    subs x2, x2, #16
    b.hs 1b
2:  adds x2, x2, #16
    b.eq 4f
3:  ldrb w9, [x1], #1
    strb w9, [x0], #1
    subs x2, x2, #1
    b.ne 3b
4:  ret

// 20 address, 64, us that it waits for the end of a job if it runs; much less once another packet waits -> state and why (4 each), microseconds that it has computed (8), bytes of the answer (8), its memory (8), which program, jobs so far (4 each),
// microseconds that it still may (8), how many programs there are, can there be jobs (4 each), 0
prog_op_job_look:
    mov  x23, x0
    mov  x24, x2
    cmp  x1, #64
    b.ne prog_refused
    bl   prog_arena
    cbz  x0, prog_refused
    staddr x27, ST_JOB
    mov32 x9, JOB_WAIT_MAX
    cmp  x24, x9
    csel x24, x24, x9, lo
    ldr  x25, [x19, #ST_TIMER_HZ]
    mul  x24, x24, x25
    mov32 x9, 1000000
    udiv x24, x24, x9
    isb
    mrs  x9, cntvct_el0
    add  x24, x24, x9           // until when
    lsr  x25, x25, #8           // 4 ms
1:  ldr  w9, [x27, #JOB_STATE]
    cmp  w9, #1
    b.ne 3f
    bl   ena_rx_waits
    isb
    mrs  x9, cntvct_el0
    cbz  x0, 2f
    add  x10, x9, x25
    cmp  x10, x24
    csel x24, x10, x24, lo
2:  cmp  x9, x24
    b.hs 3f
    bl   job_slice
    b    1b
3:
    add  x24, x22, #PRG_SECRET          // zero but for a moment, and 48 bytes long: the rest goes on its own
    ldr  w9, [x27, #JOB_STATE]
    ldr  w10, [x27, #JOB_WHY]
    orr  x9, x9, x10, lsl #32
    str  x9, [x24]
    ldr  x0, [x27, #JOB_USED]
    bl   job_us
    str  x0, [x24, #8]
    ldr  w9, [x27, #JOB_STATE]
    ldr  x10, [x27, #JOB_LEN]
    cmp  w9, #2
    csel x10, x10, xzr, eq
    ldr  x11, [x27, #JOB_ARENA_BYTES]
    stp  x10, x11, [x24, #16]
    ldr  w9, [x27, #JOB_TOOL]
    ldr  w10, [x27, #JOB_STARTS]
    orr  x9, x9, x10, lsl #32
    str  x9, [x24, #32]
    ldr  x0, [x27, #PRG_LIMIT]
    bl   job_us
    str  x0, [x24, #40]
    mov  x0, x23
    mov  x1, x24
    mov  x2, #48
    bl   user_put
    stp  xzr, xzr, [x24]
    stp  xzr, xzr, [x24, #16]
    stp  xzr, xzr, [x24, #32]
    addr x9, job_tools
    ldr  w9, [x9, #4]
    ldr  w10, [x27, #JOB_READY]
    orr  x9, x9, x10, lsl #32
    sttr x9, [x0]
    add  x0, x0, #8
    sttr xzr, [x0]
    mov  x0, #0
    b    prog_answer
// Ticks x0 in microseconds
job_us:
    ldr  x10, [x19, #ST_TIMER_HZ]
    udiv x11, x0, x10
    msub x12, x11, x10, x0
    mov32 x13, 1000000
    mul  x11, x11, x13
    mul  x12, x12, x13
    udiv x12, x12, x10
    add  x0, x11, x12
    ret

// 21 address, length, from where: that part of the answer
prog_op_job_take:
    mov  x23, x0
    mov  x24, x1
    mov  x25, x2
    bl   prog_arena
    cbz  x0, prog_refused
    staddr x27, ST_JOB
    ldr  w9, [x27, #JOB_STATE]
    cmp  w9, #2
    b.ne prog_refused
    mov  x0, x25
    mov  x1, x24
    mov  x2, #0
    ldr  x3, [x27, #JOB_LEN]
    invoke prog_inside
    cbz  x0, prog_refused
    ldr  x1, [x27, #JOB_BASE]
    add  x1, x1, x25
    mov  x0, x23
    mov  x2, x24
    bl   user_put
    mov  x0, #0
    b    prog_answer

// 22: whatever it is at, it is over, and its answer goes too
prog_op_job_end:
    staddr x27, ST_JOB
    ldr  w9, [x27, #JOB_STATE]
    cmp  w9, #1
    b.ne 1f
    bl   job_leaves_dirt
1:  str  wzr, [x27, #JOB_STATE]
    str  xzr, [x27, #JOB_LEN]
    mov  x0, #0
    b    prog_answer

// ---- its time -------------------------------------------------------------------------------------------------
// What the main loop does when no packet waits: x0 = 1 when a slice of a job ran.
job_slice:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    staddr x22, ST_JOB
    ldr  x9, [x22, #JOB_DIRT]
    cbnz x9, job_clear
    ldr  w9, [x22, #JOB_STATE]
    mov  x0, #0
    cmp  w9, #1
    b.ne 9f
    ldr  x23, [x19, #ST_TIMER_HZ]
    lsr  x23, x23, #JOB_SLICE_SHIFT
    ldr  x9, [x22, #PRG_LIMIT]
    cmp  x23, x9
    csel x23, x23, x9, lo
    str  x23, [x22, #PRG_LEFT]
job_go_on:
    mov  x0, x22
    bl   ctx_enter
    mov  x24, x0
    cmp  x0, #3
    b.ne 2f
    bl   timer_taken
2:  ldr  x9, [x22, #PRG_LEFT]
    sub  x10, x23, x9
    mov  x23, x9
    ldr  x11, [x22, #JOB_USED]
    add  x11, x11, x10
    str  x11, [x22, #JOB_USED]
    ldr  x1, [x22, #PRG_LIMIT]
    subs x1, x1, x10
    csel x1, xzr, x1, lo
    str  x1, [x22, #PRG_LIMIT]
    mov  x0, x24
    invoke job_event
    cbz  x0, job_call
    cmp  x0, #1
    b.eq 8f                     // the next slice goes on
    mov  w9, #JOB_WHY_TIME
    mov  w10, #JOB_WHY_FAULT
    cmp  x0, #2
    csel w0, w9, w10, eq
    str  xzr, [x22, #JOB_LEN]
job_over:                       // w0 = why
    str  w0, [x22, #JOB_WHY]
    mov  w9, #2
    str  w9, [x22, #JOB_STATE]
    mov  x27, x22
    bl   job_leaves_dirt
8:  mov  x0, #1
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

job_leaves_dirt:                // x27 = ST_JOB
    ldr  x9, [x27, #JOB_BASE]
    mov  x10, #JOB_STACK_OFF
    add  x9, x9, x10
    str  x9, [x27, #JOB_DIRT]
    ret
// Zeros in the next block of its stack and its arena, before anything else runs there
job_clear:
    mov  x23, x9
    ldr  x9, [x22, #PRG_TTBR]
    use_tables x9
    mov  x9, x23
    add  x10, x9, #JOB_BLOCK
1:  sttr xzr, [x9]
    sttr xzr, [x9, #8]
    sttr xzr, [x9, #16]
    sttr xzr, [x9, #24]
    sttr xzr, [x9, #32]
    sttr xzr, [x9, #40]
    sttr xzr, [x9, #48]
    sttr xzr, [x9, #56]
    add  x9, x9, #64
    cmp  x9, x10
    b.lo 1b
    ldr  x9, [x19, #CPU_TTBR]
    use_tables x9
    ldr  x11, [x22, #JOB_BASE]
    mov  x9, #(JOB_STACK_OFF + JOB_STACK_BYTES)
    add  x9, x11, x9
    mov  x12, #JOB_ARENA_OFF
    add  x12, x11, x12
    cmp  x10, x9
    csel x10, x12, x10, eq      // behind the stack comes a guard, and then the arena
    ldr  x9, [x22, #JOB_ARENA_BYTES]
    add  x9, x12, x9
    cmp  x10, x9
    csel x10, x10, xzr, lo
    str  x10, [x22, #JOB_DIRT]
    b    8b

// It calls. x22 = ST_JOB
job_call:
    ldr  x9, [x22, #PRG_PSTATE]
    and  x9, x9, #~(1 << 29)
    str  x9, [x22, #PRG_PSTATE]
    ldr  x9, [x22, #(PRG_X + 128)]
    ldp  x24, x25, [x22, #PRG_X]
    cmp  x9, #1
    b.eq 1f
    cmp  x9, #2
    b.eq 2f
    cmp  x9, #3
    b.eq 3f
    cmp  x9, #4
    b.eq 4f
    cmp  x9, #5
    mov  x0, #0
    b.eq 7f
    cmp  x9, #10
    b.eq 6f
    mov  x0, #-38
    b    7f
1:  ldr  w9, [x22, #JOB_TAKEN]          // next: there is one task, and it has not taken it yet
    mov  w0, #JOB_WHY_FAULT
    cbnz w9, job_over
    ldr  x0, [x22, #JOB_LEN]
    b    7f
2:  ldr  x9, [x22, #JOB_LEN]            // take address, length
    cmp  x25, x9
    b.ne 5f
    ldr  w9, [x22, #JOB_TAKEN]
    cbnz w9, 5f
    bl   job_arena
    cbz  x0, 5f
    mov  w9, #1
    str  w9, [x22, #JOB_TAKEN]
    ldr  x9, [x22, #PRG_TTBR]
    use_tables x9
    mov  x0, x24
    ldr  x1, [x22, #JOB_BASE]
    mov  x2, x25
    bl   user_put
    ldr  x9, [x19, #CPU_TTBR]
    use_tables x9
    mov  x0, #0
    b    7f
3:  mov  x26, #JOB_BOX_BYTES            // say address, length: the answer, and the end
    bl   job_box
    cbz  x0, 5f
    mov  w0, #0
    b    job_over
4:  mov  x26, #JOB_LOG_MAX              // log address, length: the answer if it traps
    ldr  w9, [x22, #JOB_TAKEN]
    cbz  w9, 5f                         // the task is still in the box
    cmp  x25, x26
    csel x25, x25, x26, lo
    bl   job_box
    cbz  x0, 5f
    mov  x0, #0
    b    7f
5:  mov  x0, #-14
7:  str  x0, [x22, #PRG_X]
    ldr  w9, [x22, #JOB_STATE]
    cmp  w9, #1
    b.ne 8b
    b    job_go_on
6:  ldr  w9, [x22, #JOB_TAKEN]          // trap
    cbnz w9, 61f
    str  xzr, [x22, #JOB_LEN]
61: mov  w0, #JOB_WHY_FAULT
    sub  x9, x24, #1
    cmp  x9, #64
    csel w0, w24, w0, lo
    b    job_over

// x0 = 1 when the x25 bytes at x24 are in its arena
job_arena:
    str  x30, [sp, #-16]!
    mov  x0, x24
    mov  x1, x25
    ldr  x2, [x22, #PRG_ARENA]
    ldr  x3, [x22, #JOB_ARENA_BYTES]
    invoke prog_inside
    ldr  x30, [sp], #16
    ret
// The x25 bytes at x24, in its arena or a constant of its program and no more than x26, go into the box. x0 = 1 / 0
job_box:
    str  x30, [sp, #-16]!
    cmp  x25, x26
    b.hi 8f
    mov  x0, x24
    mov  x1, x25
    addr x2, jobs_begin
    addr x3, jobs_end
    sub  x3, x3, x2
    invoke prog_inside
    cbnz x0, 1f
    bl   job_arena
    cbz  x0, 9f
1:  ldr  x9, [x22, #PRG_TTBR]
    use_tables x9
    ldr  x0, [x22, #JOB_BASE]
    mov  x1, x24
    mov  x2, x25
    bl   user_get
    ldr  x9, [x19, #CPU_TTBR]
    use_tables x9
    str  x25, [x22, #JOB_LEN]
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldr  x30, [sp], #16
    ret
