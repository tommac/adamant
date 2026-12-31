// ============================================================================
// How long the program may compute for one message. The virtual timer interrupts it at EL0; the kernel itself never takes
// an interrupt. Only the timer's interrupt (27) of this CPU is on, through a GICv3 whose place the firmware's MADT gives.
// Before anything relies on it, a first interrupt has to arrive. A machine where it doesn't has no limit and says so.
// ============================================================================

.equ GICD_CTLR,             0x0000
.equ GICD_TYPER,            0x0004
.equ GICD_ICENABLER,        0x0180
.equ GICR_WAKER,            0x0014
.equ GICR_TYPER,            0x0008
.equ GICR_SGI,              0x10000
.equ TIMER_INTID,           27
.equ PROG_LIMIT_S,          10                  // seconds of its own time for one message
.equ PROG_START_LIMITS,     12                  // and this many times as much when it starts: it reads its whole disk then

// x0 = 1 when an interrupt of the timer has arrived. Everything else that the firmware left on goes off.
timer_init:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    str  wzr, [x19, #ST_TIMER_IRQ]
    msr  cntv_ctl_el0, xzr
    mrs  x9, id_aa64pfr0_el1
    ubfx x9, x9, #24, #4
    cbz  x9, 8f                 // no GIC registers of the CPU
    ldr  x22, [x19, #ST_GICD]
    cbz  x22, 8f
    ldr  x23, [x19, #ST_GICR]
    ldr  x10, [x19, #(ST_GICR + 8)]
    cbz  x23, 8f
    cmp  x10, #0x20000
    b.lo 8f
    mrs  x9, S3_0_C12_C12_5     // ICC_SRE_EL1
    orr  x9, x9, #7
    msr  S3_0_C12_C12_5, x9
    isb
    mrs  x9, S3_0_C12_C12_5
    tbz  x9, #0, 8f

    // Which redistributor is this CPU's? The number of the CPU is in the upper half of GICR_TYPER.
    mov  x11, #GICR_RANGE_MAX
    cmp  x10, x11
    csel x10, x10, x11, lo
    add  x10, x23, x10
    mrs  x11, mpidr_el1
    and  x12, x11, #0xffffff
    ubfx x11, x11, #32, #8
    orr  x12, x12, x11, lsl #24
1:  add  x9, x23, #0x20, lsl #12
    cmp  x9, x10
    b.hi 8f
    ldr  x9, [x23, #GICR_TYPER]
    lsr  x11, x9, #32
    cmp  x11, x12
    b.eq 2f
    tbnz x9, #4, 8f             // the last one
    mov  x11, #0x20000
    tst  x9, #2                 // GICv4: twice as long
    cinc x9, xzr, ne
    lsl  x11, x11, x9
    add  x23, x23, x11
    b    1b

2:  str  wzr, [x22, #GICD_CTLR]
    bl   gicd_settle
    cbz  w0, 8f
    ldr  w9, [x22, #GICD_TYPER]
    and  w9, w9, #31            // 32 * (n + 1) interrupts, the first 32 are this CPU's
    add  x10, x22, #GICD_ICENABLER
    mov  w11, #-1
3:  cbz  w9, 4f
    add  x10, x10, #4           // no write-back: a hypervisor could not tell what such an access does
    str  w11, [x10]
    sub  w9, w9, #1
    b    3b
4:  mov  w9, #0x13              // affinity routing, group 1
    str  w9, [x22, #GICD_CTLR]
    bl   gicd_settle
    cbz  w0, 8f

    ldr  w9, [x23, #GICR_WAKER]
    and  w9, w9, #~2
    str  w9, [x23, #GICR_WAKER]
    mov  w10, #0x100000
5:  ldr  w9, [x23, #GICR_WAKER]
    tbz  w9, #2, 6f
    subs w10, w10, #1
    b.ne 5b
    b    8f
6:  add  x23, x23, #GICR_SGI
    mov  w11, #-1
    str  w11, [x23, #0x180]     // GICR_ICENABLER0
    str  w11, [x23, #0x280]     // GICR_ICPENDR0
    str  w11, [x23, #0x080]     // GICR_IGROUPR0: group 1
    str  wzr, [x23, #0xD00]     // GICR_IGRPMODR0
    mov  w9, #0x80
    strb w9, [x23, #(0x400 + TIMER_INTID)]
    mov  w9, #(1 << TIMER_INTID)
    str  w9, [x23, #0x100]      // GICR_ISENABLER0
    dsb  sy
    mov  x9, #0xf0
    msr  S3_0_C4_C6_0, x9       // ICC_PMR_EL1
    msr  S3_0_C12_C12_3, xzr    // ICC_BPR1_EL1
    msr  S3_0_C12_C12_4, xzr    // ICC_CTLR_EL1: one write ends an interrupt
    mov  x9, #1
    msr  S3_0_C12_C12_7, x9     // ICC_IGRPEN1_EL1
    isb

    // Does one arrive? It stays pending here, where interrupts are masked.
    mrs  x9, cntvct_el0
    msr  cntv_cval_el0, x9
    ldr  x10, [x19, #ST_TIMER_HZ]
    add  x10, x9, x10, lsr #3
    mov  x9, #1
    msr  cntv_ctl_el0, x9
    isb
7:  mrs  x9, isr_el1
    tbnz x9, #7, 71f
    mrs  x9, cntvct_el0
    cmp  x9, x10
    b.lo 7b
    msr  cntv_ctl_el0, xzr
    b    8f
71: bl   timer_taken
    cmp  w0, #TIMER_INTID
    b.ne 8f
    mov  w9, #1
    str  w9, [x19, #ST_TIMER_IRQ]
8:  ldr  w0, [x19, #ST_TIMER_IRQ]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Wait until the distributor at x22 has taken a change over. w0 = 1 / 0
gicd_settle:
    dsb  sy
    mov  w10, #0x100000
1:  ldr  w9, [x22, #GICD_CTLR]
    tbz  w9, #31, 2f
    subs w10, w10, #1
    b.ne 1b
    mov  w0, #0
    ret
2:  mov  w0, #1
    ret

// There is nothing to do since x26. Sleeps for as long as idle_us says, until the timer wakes the processor; its interrupt stays pending, masked, and is taken here.
// x0 = 1 when it slept. Without the timer's interrupt it never does.
.global idle_sleep
idle_sleep:
    stp  x29, x30, [sp, #-16]!
    ldr  w0, [x19, #ST_TIMER_IRQ]
    cbz  w0, 9f
    ldr  x10, [x19, #ST_TIMER_HZ]
    mov  x11, #1000
    udiv x10, x10, x11          // ticks of a millisecond
    mrs  x9, cntvct_el0
    subs x9, x9, x26
    csel x9, xzr, x9, lo
    udiv x0, x9, x10
    invoke idle_us
    cbz  x0, 9f
    ldr  x10, [x19, #ST_TIMER_HZ]
    mul  x9, x0, x10
    movz x11, #0x4240
    movk x11, #0xF, lsl #16     // 1,000,000
    udiv x9, x9, x11
    mrs  x10, cntvct_el0
    add  x9, x9, x10
    msr  cntv_cval_el0, x9
    mov  x9, #1
    msr  cntv_ctl_el0, x9
    isb
    dsb  sy
    wfi
    bl   timer_taken
    mov  x0, #1
9:  ldp  x29, x30, [sp], #16
    ret

// Take the interrupt that is pending, with the timer off. w0 = its number, 1023 = there is none any more.
timer_taken:
    msr  cntv_ctl_el0, xzr
    isb
    mrs  x0, S3_0_C12_C12_0     // ICC_IAR1_EL1
    dsb  sy
    and  x0, x0, #0xffffff
    cmp  w0, #1020
    b.hs 1f
    msr  S3_0_C12_C12_1, x0     // ICC_EOIR1_EL1
    isb
1:  ret
