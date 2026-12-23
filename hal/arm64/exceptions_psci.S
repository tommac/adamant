// ============================================================================
// Adamant OS 1.0 — ARMv8 VBAR_EL1 Exception Vectors, Fault Isolation & PSCI/SMP
// ============================================================================

.section .text.vectors,"ax"
.balign 2048
.global adamant_vector_table
adamant_vector_table:
    // Current EL with SP0 (4 x 128B)
    .balign 128
    b    vec_el1_sync
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el1_sync

    // Current EL with SPx (4 x 128B)
    .balign 128
    b    vec_el1_sync
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el1_sync

    // Lower EL (EL0 Sandbox) AArch64 (4 x 128B)
    .balign 128
    b    vec_el0_sync
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el0_sync

    // Lower EL AArch32 (4 x 128B)
    .balign 128
    b    vec_el0_sync
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el1_irq
    .balign 128
    b    vec_el0_sync

.section .text.boot,"ax"

vec_el0_sync:
    stp  x0, x1, [sp, #-64]!
    stp  x2, x3, [sp, #16]
    stp  x12, x30, [sp, #32]
    mrs  x0, esr_el1
    ubfx x0, x0, #26, #6        // ESR_EL1.EC
    mov  x1, #1                 // from_el0 = 1
    mov  x2, #0
    invoke exc_classify
    cmp  x0, #1                 // SVC_CAP_SYSCALL
    b.eq 1f
    // Action 2: EL0_FAULT_ISOLATE — isolate faulting worker & resume supervisor!
    ldr  x9, [x19, #ST_FAULT_ISOLATIONS]
    add  x9, x9, #1
    str  x9, [x19, #ST_FAULT_ISOLATIONS]
    str  wzr, [x19, #ST_IN_SANDBOX]
    ldr  x10, [x19, #ST_SANDBOX_RECOV_PC]
    msr  elr_el1, x10
    mov  x11, #0x3c5            // Return to EL1h with DAIF masked cleanly
    msr  spsr_el1, x11
    ldp  x12, x30, [sp, #32]
    ldp  x2, x3, [sp, #16]
    ldp  x0, x1, [sp], #64
    eret
1:  ldr  x9, [x19, #ST_SVC_CALLS]
    add  x9, x9, #1
    str  x9, [x19, #ST_SVC_CALLS]
    ldp  x12, x30, [sp, #32]
    ldp  x2, x3, [sp, #16]
    ldp  x0, x1, [sp], #64
    eret

vec_el1_sync:
    // If fault happened inside a sandboxed dynamic worker probe (ST_IN_SANDBOX == 1), isolate & recover!
    ldr  w9, [x19, #ST_IN_SANDBOX]
    cbz  w9, 9f
    ldr  x9, [x19, #ST_FAULT_ISOLATIONS]
    add  x9, x9, #1
    str  x9, [x19, #ST_FAULT_ISOLATIONS]
    str  wzr, [x19, #ST_IN_SANDBOX]
    ldr  x10, [x19, #ST_SANDBOX_RECOV_PC]
    msr  elr_el1, x10
    eret
9:  wfe
    b    9b

vec_el1_irq:
    stp  x0, x1, [sp, #-48]!
    stp  x9, x10, [sp, #16]
    stp  x12, x30, [sp, #32]
    ldr  x9, [x19, #ST_TIMER_IRQS]
    add  x9, x9, #1
    str  x9, [x19, #ST_TIMER_IRQS]
    // Rearm ARM physical timer 10 ms ahead if timer active
    ldr  x9, [x19, #ST_TIMER_HZ]
    mov  x10, #100
    udiv x9, x9, x10
    msr  cntp_tval_el0, x9
    ldp  x12, x30, [sp, #32]
    ldp  x9, x10, [sp, #16]
    ldp  x0, x1, [sp], #48
    eret

// Install VBAR_EL1 exception vector table
exceptions_init:
    addr x9, adamant_vector_table
    mrs  x10, CurrentEL
    ubfx x10, x10, #2, #2
    cmp  x10, #2
    b.eq 1f
    cmp  x10, #1
    b.ne 2f
    msr  vbar_el1, x9
    isb
    b    2f
1:  msr  vbar_el2, x9
    isb
2:  mov  w9, #1
    str  w9, [x19, #ST_VBAR_ACTIVE]
    mov  x0, #1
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
