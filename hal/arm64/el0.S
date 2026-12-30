// ============================================================================
// Handlers of deployed services run here: at EL0, in their own code and stack pages, one instruction at a time.
// The kernel enters them with eret and gets back only through an exception. SVC #0 is the only call they can make, and it
// means "done". Single-stepping counts every retired instruction, so EL0_FUEL is a real limit, and needs no timer.
// Nothing here is trusted until el0_self_test has seen each barrier hold on this CPU.
// ============================================================================

// Copied to the start of the EL0 code pages. A handler returns to offset 0.
.balign 4
el0_stubs:
    svc  #0
    b    el0_stubs
el0_stub_load:
    ldr  x0, [x0]
    ret
el0_stub_store:
    str  x0, [x0]
    ret
el0_stub_sysreg:
    mrs  x0, sctlr_el1
    ret
el0_stub_fp:
    fmov x0, d0
    ret
el0_stub_spin:
    b    el0_stub_spin
el0_stub_regs:                  // everything a handler was not given has to be zero
    .irp r, 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29
    orr  x0, x0, x\r
    .endr
    mrs  x1, tpidr_el0
    orr  x0, x0, x1
    mrs  x1, tpidrro_el0
    orr  x0, x0, x1
    ret
el0_stub_regs_end:
el0_stubs_end:

// Fill the EL0 code pages, before the page tables make them read-only: the stubs, then the Gen2 code of bf_app_exec_node.
// It has to be one block of position-independent code that ends in its only RET. x0 = 1, or 0 if it is not.
// The program calls all of the Gen2 code, so all of it is copied behind that.
el0_prepare_code:
    ldr  x9, [x19, #ST_WS_BASE]
    mov32 x10, WS_EL0_CHECKED_OFF
    add  x9, x9, x10
    addr x11, kernel_begin
    addr x12, kernel_end
    sub  x13, x12, x11
    mov32 x14, WS_EL0_CHECKED_BYTES
    cmp  x13, x14
    b.hi 8f
    add  x11, x11, x20
    add  x12, x12, x20
3:  ldr  w13, [x11], #4
    str  w13, [x9], #4
    cmp  x11, x12
    b.lo 3b
    ldr  x9, [x19, #ST_WS_BASE]
    mov32 x10, WS_EL0_CODE_OFF
    add  x9, x9, x10
    mov  x10, #WS_EL0_CODE_BYTES
    add  x10, x9, x10           // end of the code pages
    addr x11, el0_stubs
    addr x12, el0_stubs_end
1:  ldr  w13, [x11], #4
    str  w13, [x9], #4
    cmp  x11, x12
    b.lo 1b
    addr x14, el0_stubs
    sub  x13, x12, x14
    str  x13, [x19, #CPU_EL0_HANDLER]
    addr x11, bf_app_exec_node
    add  x11, x11, x20
2:  cmp  x9, x10
    b.hs 8f
    ldr  w13, [x11], #4
    str  w13, [x9], #4
    movz w14, #0x03c0           // ret
    movk w14, #0xd65f, lsl #16
    cmp  w13, w14
    b.eq 7f
    lsr  w14, w13, #26          // b, bl
    and  w14, w14, #0x1f
    cmp  w14, #5
    b.eq 8f
    lsr  w14, w13, #25          // br, blr, svc, eret, system registers
    cmp  w14, #0x6a
    b.eq 8f
    cmp  w14, #0x6b
    b.eq 8f
    and  w14, w13, #0x1f000000  // adr, adrp
    mov  w15, #0x10000000
    cmp  w14, w15
    b.eq 8f
    mov  w14, #0x3b000000       // ldr (literal)
    and  w14, w13, w14
    mov  w15, #0x18000000
    cmp  w14, w15
    b.ne 2b
7:  mov  x0, #1
    ret
8:  str  xzr, [x19, #CPU_EL0_HANDLER]
    mov  x0, #0
    ret

// Run EL0 code: x0-x2 = arguments, x3 = offset in the code pages. Returns x0 = the worker's x0 (0 unless it ran to its end),
// x1 = status: 0 = done, 1 = fault, 2 = out of fuel.
el0_enter:
    stp  x29, x30, [sp, #-96]!
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    mov  x9, sp
    str  x9, [x19, #CPU_SAVED_SP]
    str  xzr, [x19, #CPU_STEPS]
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x11, WS_EL0_STACK_OFF
    add  x11, x10, x11
    mov  x12, #WS_EL0_STACK_BYTES
1:  sttr xzr, [x11]             // nothing of the previous run is left; unprivileged, so PAN may be on
    add  x11, x11, #8
    subs x12, x12, #8
    b.ne 1b
    msr  sp_el0, x11
    mov32 x11, WS_EL0_CODE_OFF
    add  x30, x10, x11
    add  x3, x30, x3
    msr  elr_el1, x3
    mov  x9, #0x3c0             // EL0, interrupts masked
    orr  x9, x9, #(1 << 21)     // SS
    msr  spsr_el1, x9
    mov  x9, #1                 // MDSCR_EL1.SS
    msr  mdscr_el1, x9
    mov  w9, #CPU_M_WORKER
    str  w9, [x19, #CPU_MODE]
    isb
    .irp r, 3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29
    mov  x\r, #0
    .endr
    eret
    dsb  nsh
    isb

// The way back, from vec_el0_sync: x0 = the worker's x0, x1 = status, x19 = STATE.
el0_leave:
    msr  mdscr_el1, xzr
    isb
    str  wzr, [x19, #CPU_MODE]
    bl   crypto_dit_on          // PSTATE.DIT came back from EL0 clear
    ldr  x9, [x19, #CPU_SAVED_SP]
    mov  sp, x9
    cmp  x1, #0
    csel x0, x0, xzr, eq
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

// Run one admitted service handler: x0 = handler_op, x1 = request parameter, x2 = KV value, w3 = 1 to touch the guard page
// instead. Returns x0 = result, x1 = status: 0 = ran, 1 = fault isolated, 2 = fuel exhausted, 3 = isolation not in force.
el0_run_handler:
    ldr  w9, [x19, #CPU_EL0_READY]
    cbz  w9, 8f
    cbnz w3, 1f
    ldr  x3, [x19, #CPU_EL0_HANDLER]
    b    el0_enter
1:  ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_EL0_GUARD_LO
    add  x0, x0, x9
    mov  x3, #(el0_stub_load - el0_stubs)
    b    el0_enter
8:  mov  x0, #0
    mov  x1, #3
    ret

// {u16 stub, u16 expected status, u32 workspace offset passed in x0}
.pushsection .rodata.boot,"a"
.balign 8
.balign 4
el0_tests:
    .hword el0_stub_load - el0_stubs,   1 ; .word WS_EL0_GUARD_LO
    .hword el0_stub_load - el0_stubs,   1 ; .word WS_STATE_OFF
    .hword el0_stub_load - el0_stubs,   1 ; .word WS_STAGE2_OFF
    .hword el0_stub_load - el0_stubs,   0 ; .word WS_EL0_STACK_OFF
    .hword el0_stub_store - el0_stubs,  1 ; .word WS_EL0_CODE_OFF
    .hword el0_stub_store - el0_stubs,  1 ; .word WS_TCP_RX_OFF
    .hword el0_stub_sysreg - el0_stubs, 1 ; .word 0
    .hword el0_stub_fp - el0_stubs,     1 ; .word 0
    .hword el0_stub_spin - el0_stubs,   2 ; .word 0
el0_tests_end:
.popsection

// x0 = 1 when EL0 is a boundary on this CPU: register state is clean, instructions are counted exactly, an endless loop is
// stopped, and memory, system registers and floating point outside the worker fault. Otherwise no handler ever runs.
el0_self_test:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  wzr, [x19, #CPU_EL0_READY]
    mov  w22, #0                // failed cases
    ldr  x9, [x19, #CPU_EL0_HANDLER]
    cbz  x9, 8f
    // First that stepping works at all: the spinning case would never end without it.
    mov  x0, #0
    mov  x1, #0
    mov  x2, #0
    mov  x3, #(el0_stub_regs - el0_stubs)
    bl   el0_enter
    ldr  x9, [x19, #CPU_STEPS]
    cmp  x9, #((el0_stub_regs_end - el0_stub_regs) / 4)
    ccmp x0, #0, #0, eq
    ccmp x1, #0, #0, eq
    b.ne 8f
    addr x23, el0_tests
    mov  w24, #1
1:  ldrh w3, [x23]
    ldr  w0, [x23, #4]
    ldr  x9, [x19, #ST_WS_BASE]
    add  x0, x9, x0
    mov  x1, #0
    mov  x2, #0
    bl   el0_enter
    ldrh w9, [x23, #2]
    cmp  w1, w9
    csel w9, wzr, w24, eq
    orr  w22, w22, w9
    lsl  w24, w24, #1
    add  x23, x23, #8
    addr x9, el0_tests_end
    cmp  x23, x9
    b.lo 1b
    b    9f
8:  mov  w22, #-1
9:  str  w22, [x19, #CPU_EL0_TEST]
    str  xzr, [x19, #ST_FAULT_ISOLATIONS]   // the counters report real services only
    str  xzr, [x19, #ST_SVC_CALLS]
    cmp  w22, #0
    cset w0, eq
    str  w0, [x19, #CPU_EL0_READY]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret
