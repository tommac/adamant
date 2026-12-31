// ============================================================================
// Exception vectors, panic, and PSCI power control.
// A vector starts from SP_EL1 and TPIDR_EL1, which EL0 cannot change, and never from a register it was entered with.
// bf_exc_classify decides what an exception means; interrupts are masked everywhere but where the program runs (metal/main.bfc).
// ============================================================================

.section .text.vectors,"ax"
.balign 2048
.global adamant_vector_table
adamant_vector_table:
    // Current EL with SP_EL0, current EL with SP_EL1, EL0 in AArch64, EL0 in AArch32: {sync, irq, fiq, serror}
    .balign 128
    b    vec_el1_sync
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_sync
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el0_sync
    .balign 128
    b    vec_el0_irq
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async
    .balign 128
    b    vec_el1_async

// EL2 is never entered again after cpu_drop_to_el1.
.balign 2048
el2_vector_table:
.rept 16
    .balign 128
1:  wfe
    b    1b
.endr

.section .text.boot,"ax"

// From EL0. SP is the kernel stack el0_enter left behind.
vec_el0_sync:
    stp  x0, x1, [sp, #-96]!
    stp  x2, x3, [sp, #16]
    stp  x9, x10, [sp, #32]
    stp  x11, x12, [sp, #48]
    stp  x19, x20, [sp, #64]
    str  x30, [sp, #80]
    mrs  x19, tpidr_el1
    ldr  x20, [x19, #CPU_X20]
    mrs  x9, esr_el1
    ubfx x0, x9, #26, #6
    mov  x1, #1
    and  x2, x9, #0xffff
    ldr  w3, [x19, #CPU_MODE]
    cmp  w3, #CPU_M_PROGRAM
    b.ne 11f
    mov  x1, x2
    b    prog_left
11:
    invoke exc_classify
    cmp  x0, #3
    b.ne 1f

    // One more instruction retired: go on unless that was the last one allowed.
    ldr  x0, [x19, #CPU_STEPS]
    add  x9, x0, #1
    str  x9, [x19, #CPU_STEPS]
    mov  x1, #EL0_FUEL
    mov  x2, #1
    invoke sched_should_preempt
    mov  x1, #2
    cbnz x0, el0_leave
    mrs  x9, spsr_el1
    orr  x9, x9, #(1 << 21)     // SS: stop again after the next one
    msr  spsr_el1, x9
    ldr  x30, [sp, #80]
    ldp  x19, x20, [sp, #64]
    ldp  x11, x12, [sp, #48]
    ldp  x9, x10, [sp, #32]
    ldp  x2, x3, [sp, #16]
    ldp  x0, x1, [sp], #96
    eret

1:  cmp  x0, #1
    b.ne 2f
    ldr  x9, [x19, #ST_SVC_CALLS]
    add  x9, x9, #1
    str  x9, [x19, #ST_SVC_CALLS]
    ldr  x0, [sp]
    mov  x1, #0
    b    el0_leave

2:  cmp  x0, #2
    b.ne cpu_panic
    bl   exc_record
    ldr  x9, [x19, #ST_FAULT_ISOLATIONS]
    add  x9, x9, #1
    str  x9, [x19, #ST_FAULT_ISOLATIONS]
    mov  x1, #1
    b    el0_leave

// Only the program runs with interrupts on.
vec_el0_irq:
    stp  x0, x1, [sp, #-96]!
    stp  x2, x3, [sp, #16]
    stp  x9, x10, [sp, #32]
    stp  x11, x12, [sp, #48]
    stp  x19, x20, [sp, #64]
    str  x30, [sp, #80]
    mrs  x19, tpidr_el1
    ldr  x20, [x19, #CPU_X20]
    ldr  w3, [x19, #CPU_MODE]
    mov  x0, #64
    mov  x1, #0
    cmp  w3, #CPU_M_PROGRAM
    b.eq prog_left

vec_el1_async:
    mrs  x19, tpidr_el1
    mov  x0, #64
    b    1f
// From EL1: the stack may be what is broken, so take another one before anything is stored.
vec_el1_sync:
    mrs  x19, tpidr_el1
    mrs  x0, esr_el1
    ubfx x0, x0, #26, #6
1:  add  x9, x19, #ST_EXC_STACK_TOP
    mov  sp, x9
    ldr  w3, [x19, #CPU_MODE]
    cmp  w3, #CPU_M_PANIC
    b.eq cpu_halt
    ldr  x20, [x19, #CPU_X20]
    mov  x1, #0
    mov  x2, #0
    invoke exc_classify
    cmp  x0, #4
    b.ne cpu_panic
    bl   exc_record
    str  wzr, [x19, #ST_RT_READY]
    addr x0, str_fw_fault
    bl   uart_puts
    mov  x0, #7                 // EFI_DEVICE_ERROR
    orr  x0, x0, #(1 << 63)
    b    fw_call_end

exc_record:
    mrs  x9, esr_el1
    str  x9, [x19, #CPU_ESR]
    mrs  x9, far_el1
    str  x9, [x19, #CPU_FAR]
    mrs  x9, elr_el1
    str  x9, [x19, #CPU_ELR]
    ret

// The kernel itself failed. Say where and stop: nothing that runs afterwards could be trusted.
cpu_panic:
    mov  w9, #CPU_M_PANIC
    str  w9, [x19, #CPU_MODE]
    ldr  x9, [x19, #CPU_TTBR]   // a job's tables have no console
    cbz  x9, 1f
    use_tables x9
1:
    add  x9, x19, #ST_EXC_STACK_TOP
    mov  sp, x9
    bl   exc_record
    addr x0, str_panic_esr
    bl   uart_puts
    ldr  x0, [x19, #CPU_ESR]
    bl   uart_put_hex64
    addr x0, str_panic_elr
    bl   uart_puts
    ldr  x0, [x19, #CPU_ELR]
    bl   uart_put_hex64
    addr x0, str_panic_far
    bl   uart_puts
    ldr  x0, [x19, #CPU_FAR]
    bl   uart_put_hex64
    addr x0, str_crlf
    bl   uart_puts
.global cpu_halt
cpu_halt:
    wfi
    b    cpu_halt

uart_put_hex64:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, #16
1:  ror  x22, x22, #60
    and  w0, w22, #15
    cmp  w0, #10
    add  w9, w0, #'0'
    add  w10, w0, #('a' - 10)
    csel w0, w9, w10, lo
    bl   uart_putc
    subs w23, w23, #1
    b.ne 1b
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

.pushsection .rodata.boot,"a"
.balign 8
str_fw_fault:   .asciz "[WARN] the firmware variable service faulted and is off until the next boot\r\n"
str_panic_esr:  .asciz "\r\n[PANIC] esr="
str_panic_elr:  .asciz " elr="
str_panic_far:  .asciz " far="
.popsection
.balign 4

// System registers of EL1 that do not depend on the page tables. x19 and x20 are final when this is called.
cpu_init_el1:
    str  x20, [x19, #CPU_X20]
    str  wzr, [x19, #CPU_MODE]
    msr  tpidr_el1, x19
    msr  tpidr_el0, xzr
    msr  tpidrro_el0, xzr
    addr x9, adamant_vector_table
    msr  vbar_el1, x9
    mov  x9, #(1 << 20)         // floating point and SIMD at EL1 only
    msr  cpacr_el1, x9
    msr  cntkctl_el1, xzr       // no counter or timer at EL0
    msr  mdscr_el1, xzr
    msr  osdlr_el1, xzr
    msr  oslar_el1, xzr         // single-step exceptions need the OS lock open
    isb
    ret

// x0 = 1 when the vectors and the per-CPU pointer are in place on this CPU.
exceptions_init:
    addr x9, adamant_vector_table
    mrs  x10, vbar_el1
    mrs  x11, tpidr_el1
    cmp  x9, x10
    ccmp x11, x19, #0, eq
    cset w0, eq
    str  w0, [x19, #ST_VBAR_ACTIVE]
    ret

// Invoke ARM PSCI 1.0 (w0 = 2 for SYSTEM_OFF, w0 = 3 for SYSTEM_RESET)
// Queries verified BAIFAI `bf_psci_fn_id(w0)` and dispatches via HVC #0 (Nitro/KVM) or SMC #0!
psci_power_call:
    stp  x29, x30, [sp, #-16]!
    invoke psci_fn_id
    cbz  x0, 9f
    mov  x1, #0
    mov  x2, #0
    mov  x3, #0
    dsb  sy
    isb
    ldr  w9, [x19, #ST_PSCI_USE_HVC]
    cbz  w9, 1f
    hvc  #0
    b    9f
1:  smc  #0
9:  ldp  x29, x30, [sp], #16
    ret
