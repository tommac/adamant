// ============================================================================
// The program at EL0 and its supervisor. Storage, credentials, tasks, services, HTTP and MCP are one BAIFAI program
// (bare/), linked into this image and mapped at its place: read-only, executable at EL0 only. It has an arena, a stack
// and one instruction to ask with, SVC #0x80. The calls are listed in bare/rt.bfc, the messages in bare/machine.bfc.
//
// The kernel never uses an address of the program without bf_prog_inside, and reads and writes there with the program's
// own rights (ldtr, sttr), so a mistake here could not reach the kernel's memory for it either.
// ============================================================================

.pushsection .rodata.program,"a"
.balign 4096
program_begin:
    .incbin "program.img"
.balign 4096
program_end:
.popsection

.equ PRG_CALLS,             23
.equ PRG_SIGN_MAX,          0x10000         // what a signature may be over, with its keys
.equ PRG_FACTS_BYTES,       64
.equ PRG_TRAP_TIME,         65
.equ PRG_GRACES,            2048
.equ PRG_H_BYTES,           (14 + PRG_FACTS_BYTES)

.macro prog_vectors op, base
    \op  q0, q1, [\base, #0]
    \op  q2, q3, [\base, #32]
    \op  q4, q5, [\base, #64]
    \op  q6, q7, [\base, #96]
    \op  q8, q9, [\base, #128]
    \op  q10, q11, [\base, #160]
    \op  q12, q13, [\base, #192]
    \op  q14, q15, [\base, #224]
    \op  q16, q17, [\base, #256]
    \op  q18, q19, [\base, #288]
    \op  q20, q21, [\base, #320]
    \op  q22, q23, [\base, #352]
    \op  q24, q25, [\base, #384]
    \op  q26, q27, [\base, #416]
    \op  q28, q29, [\base, #448]
    \op  q30, q31, [\base, #480]
.endm
.macro prog_get_registers op
    \op  x0, x1, [x30, #(PRG_X + 0)]
    \op  x2, x3, [x30, #(PRG_X + 16)]
    \op  x4, x5, [x30, #(PRG_X + 32)]
    \op  x6, x7, [x30, #(PRG_X + 48)]
    \op  x8, x9, [x30, #(PRG_X + 64)]
    \op  x10, x11, [x30, #(PRG_X + 80)]
    \op  x12, x13, [x30, #(PRG_X + 96)]
    \op  x14, x15, [x30, #(PRG_X + 112)]
    \op  x16, x17, [x30, #(PRG_X + 128)]
    \op  x18, x19, [x30, #(PRG_X + 144)]
    \op  x20, x21, [x30, #(PRG_X + 160)]
    \op  x22, x23, [x30, #(PRG_X + 176)]
    \op  x24, x25, [x30, #(PRG_X + 192)]
    \op  x26, x27, [x30, #(PRG_X + 208)]
    \op  x28, x29, [x30, #(PRG_X + 224)]
.endm

// ---- text without the services --------------------------------------------------------------------------------
// Append to x0: the string at x1, x2 bytes at x1, the number x1. x0 = where it ends.
buf_puts:
1:  ldrb w9, [x1], #1
    cbz  w9, 2f
    strb w9, [x0], #1
    b    1b
2:  ret
buf_putn:
1:  cbz  w2, 2f
    ldrb w9, [x1], #1
    strb w9, [x0], #1
    sub  w2, w2, #1
    b    1b
2:  ret
buf_put_u64:
    sub  sp, sp, #32
    add  x10, sp, #32
    mov  x11, #10
1:  udiv x9, x1, x11
    msub x12, x9, x11, x1
    add  w12, w12, #'0'
    strb w12, [x10, #-1]!
    mov  x1, x9
    cbnz x1, 1b
    add  x11, sp, #32
2:  ldrb w9, [x10], #1
    strb w9, [x0], #1
    cmp  x10, x11
    b.lo 2b
    add  sp, sp, #32
    ret

// SHA-256 of the x1 bytes at x0, which end behind the program: its pages are read with its own rights. -> 32 bytes at x2
prog_image_sha256:
    sub  sp, sp, #176
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    add  x23, x0, x1
    mov  x24, x2
    add  x0, sp, #48
    bl   sha256_init
    add  x0, sp, #48
    mov  x1, x22
    addr x2, program_begin
    sub  x2, x2, x22
    bl   sha256_update
    addr x22, program_begin
1:  bl   prog_scratch
    mov  x25, x0
    mov  x1, x22
    mov  x2, #4096
    bl   user_get
    add  x0, sp, #48
    mov  x1, x25
    mov  x2, #4096
    bl   sha256_update
    add  x22, x22, #4096
    addr x9, program_end
    cmp  x22, x9
    b.lo 1b
    add  x0, sp, #48
    mov  x1, x22
    subs x2, x23, x22
    b.eq 2f
    bl   sha256_update
2:  add  x0, sp, #48
    mov  x1, x24
    bl   sha256_final
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #176
    ret
prog_scratch:
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_SCRATCH_OFF
    add  x0, x0, x9
    ret

// ---- memory of the program ------------------------------------------------------------------------------------
// x0 = 1 when the x1 bytes at x0 are in its arena, or, for prog_shown, in its image. Uses x0-x3, x9 and what a decision uses.
prog_shown:
    stp  x29, x30, [sp, #-32]!
    stp  x0, x1, [sp, #16]
    addr x2, program_begin
    addr x3, program_end
    sub  x3, x3, x2
    invoke prog_inside
    cbnz x0, 9f
    ldp  x0, x1, [sp, #16]
    bl   prog_arena
9:  ldp  x29, x30, [sp], #32
    ret
prog_arena:
    str  x30, [sp, #-16]!
    staddr x2, ST_PROGRAM
    ldr  x2, [x2, #PRG_ARENA]
    mov  x3, #WS_ARENA_BYTES
    invoke prog_inside
    ldr  x30, [sp], #16
    ret

// Copy x2 bytes from ours at x1 to the program's at x0, or from the program's at x1 to ours at x0.
user_put:
    subs x2, x2, #8
    b.lo 2f
1:  ldr  x9, [x1], #8
    sttr x9, [x0]
    add  x0, x0, #8
    subs x2, x2, #8
    b.hs 1b
2:  adds x2, x2, #8
    b.eq 4f
3:  ldrb w9, [x1], #1
    sttrb w9, [x0]
    add  x0, x0, #1
    subs x2, x2, #1
    b.ne 3b
4:  ret
// Are the x2 bytes at x0 (ours) and x1 (the program's) the same? x0 = 1 / 0
user_same:
    subs x2, x2, #8
    b.lo 4f
3:  ldtr x9, [x1]
    ldr  x10, [x0], #8
    add  x1, x1, #8
    cmp  x9, x10
    b.ne 5f
    subs x2, x2, #8
    b.hs 3b
4:  add  x2, x2, #8
1:  subs x2, x2, #1
    b.lo 2f
    ldtrb w9, [x1]
    ldrb w10, [x0], #1
    add  x1, x1, #1
    cmp  w9, w10
    b.eq 1b
5:  mov  x0, #0
    ret
2:  mov  x0, #1
    ret
user_get:
    subs x2, x2, #8
    b.lo 2f
1:  ldtr x9, [x1]
    add  x1, x1, #8
    str  x9, [x0], #8
    subs x2, x2, #8
    b.hs 1b
2:  adds x2, x2, #8
    b.eq 4f
3:  ldtrb w9, [x1]
    add  x1, x1, #1
    strb w9, [x0], #1
    subs x2, x2, #1
    b.ne 3b
4:  ret

// ---- time -----------------------------------------------------------------------------------------------------
// Microseconds since the start of the kernel
prog_uptime_us:
    mrs  x9, cntvct_el0
    ldr  x10, [x19, #ST_BOOT_TICKS]
    sub  x9, x9, x10
    ldr  x10, [x19, #ST_TIMER_HZ]
    udiv x11, x9, x10
    msub x12, x11, x10, x9
    mov32 x13, 1000000
    mul  x11, x11, x13
    mul  x12, x12, x13
    udiv x12, x12, x10
    add  x0, x11, x12
    ret
// Milliseconds since 1970, 0 = the firmware had no clock
prog_wall_ms:
    str  x30, [sp, #-16]!
    bl   prog_uptime_us
    mov  x9, #1000
    udiv x0, x0, x9
    staddr x9, ST_PROGRAM
    ldr  x9, [x9, #PRG_UNIX_MS]
    add  x0, x0, x9
    cmp  x9, #0
    csel x0, x0, xzr, ne
    ldr  x30, [sp], #16
    ret

// Before ExitBootServices: x23 = SystemTable, x20 = 0. The clock of the firmware, or 0.
uefi_read_clock:
    stp  x29, x30, [sp, #-48]!
    stp  xzr, xzr, [sp, #16]    // EFI_TIME
    staddr x9, ST_PROGRAM
    str  xzr, [x9, #PRG_UNIX_MS]
    ldr  x9, [x23, #0x58]       // RuntimeServices->GetTime
    cbz  x9, 9f
    ldr  x9, [x9, #0x18]
    cbz  x9, 9f
    add  x0, sp, #16
    mov  x1, #0
    blr  x9
    cbnz x0, 9f
    mrs  x9, cntvct_el0
    str  x9, [sp, #32]
    ldr  x0, [sp, #16]
    ldrsh x1, [sp, #28]
    invoke efi_unix
    mov  x9, #1000
    mul  x0, x0, x9
    staddr x9, ST_PROGRAM
    ldr  x10, [sp, #32]
    stp  x0, x10, [x9, #PRG_UNIX_MS]    // and the counter then, see prog_init
9:  ldp  x29, x30, [sp], #48
    ret

// ---- enter and leave ------------------------------------------------------------------------------------------
// After el0_self_test: memory, clock, and floating point at EL0, which that test wants refused.
prog_init:
    str  x30, [sp, #-16]!
    staddr x11, ST_PROGRAM
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_ARENA_OFF
    add  x10, x9, x10
    str  x10, [x11, #PRG_ARENA]
    mov  x10, #(WS_PRG_STACK_OFF + WS_PRG_STACK_BYTES)
    add  x10, x9, x10
    str  x10, [x11, #PRG_TOP]
    ldp  x9, x10, [x11, #PRG_UNIX_MS]
    cbz  x9, 1f
    ldr  x12, [x19, #ST_BOOT_TICKS]     // the counter ran on until the kernel started
    sub  x12, x12, x10
    mov  x13, #1000
    mul  x12, x12, x13
    ldr  x13, [x19, #ST_TIMER_HZ]
    udiv x12, x12, x13
    add  x9, x9, x12
    str  x9, [x11, #PRG_UNIX_MS]
1:  bl   timer_init
    bl   job_init
    cbnz w0, 11f
    addr x0, str_prog_timer
    bl   uart_puts
    mov  w0, #0
11:
    staddr x11, ST_PROGRAM
    ldr  x9, [x19, #ST_TIMER_HZ]
    mov  x10, #PROG_LIMIT_S
    mul  x9, x9, x10
    str  x9, [x11, #PRG_LIMIT]
    cmp  w0, #0
    mov  x9, #0x3c0             // EL0, everything masked
    mov  x10, #0x340            // but for the timer
    csel x9, x9, x10, eq
    mrs  x10, id_aa64mmfr1_el1
    tst  x10, #(15 << 20)
    b.eq 2f
    orr  x9, x9, #(1 << 22)     // PAN: comes back with the exception
2:  mrs  x10, id_aa64pfr0_el1
    ubfx x10, x10, #48, #4
    cbz  x10, 3f
    orr  x9, x9, #(1 << 24)     // DIT
3:  str  x9, [x11, #PRG_START_STATE]
    mov  x9, #(3 << 20)
    msr  cpacr_el1, x9
    isb
    ldr  x30, [sp], #16
    ret

// Its registers as at the start; w0 = why it starts: 0 the first time, else the trap that ended what ran before.
prog_reset:
    staddr x11, ST_PROGRAM
    mov  x9, #0
1:  str  xzr, [x11, x9]
    add  x9, x9, #8
    cmp  x9, #PRG_REGS_BYTES
    b.lo 1b
    add  x10, x11, #PRG_V
    mov  x9, #0
2:  str  xzr, [x10, x9]
    add  x9, x9, #8
    cmp  x9, #512
    b.lo 2b
    ldr  x9, [x11, #PRG_ARENA]
    mov  x10, #WS_ARENA_BYTES
    stp  x9, x10, [x11, #PRG_X]
    mov  x10, #WS_PRG_STACK_BYTES
    uxtw x9, w0
    stp  x10, x9, [x11, #(PRG_X + 16)]
    ldr  x9, [x19, #ST_WS_BASE]
    mov32 x10, WS_EL0_CHECKED_OFF
    add  x9, x9, x10            // the checked code that it calls
    str  x9, [x11, #(PRG_X + 32)]
    ldr  x9, [x11, #PRG_TOP]
    str  x9, [x11, #PRG_SP]
    addr x9, program_begin
    str  x9, [x11, #PRG_PC]
    ldr  x9, [x11, #PRG_START_STATE]
    str  x9, [x11, #PRG_PSTATE]
    ret

// Run it until something happens. x0 = bf_prog_event.
prog_enter:
    staddr x0, ST_PROGRAM
// The same for the program whose registers are at x0
ctx_enter:
    str  x0, [x19, #CPU_CTX]
    stp  x29, x30, [sp, #-96]!
    stp  x19, x20, [sp, #16]
    stp  x21, x22, [sp, #32]
    stp  x23, x24, [sp, #48]
    stp  x25, x26, [sp, #64]
    stp  x27, x28, [sp, #80]
    mov  x9, sp
    str  x9, [x19, #CPU_SAVED_SP]
    mov  x30, x0
    add  x9, x30, #PRG_V
    prog_vectors ldp, x9
    ldr  w9, [x30, #PRG_FPCR]
    ldr  w10, [x30, #(PRG_FPCR + 4)]
    msr  fpcr, x9
    msr  fpsr, x10
    ldr  x9, [x30, #PRG_SP]
    msr  sp_el0, x9
    ldp  x9, x10, [x30, #PRG_PC]
    msr  elr_el1, x9
    msr  spsr_el1, x10
    ldr  w9, [x19, #ST_TIMER_IRQ]
    cbz  w9, 1f
    ldr  x9, [x30, #PRG_LEFT]
    mrs  x10, cntvct_el0
    add  x9, x9, x10
    str  x9, [x30, #PRG_UNTIL]
    msr  cntv_cval_el0, x9
    mov  x9, #1
    msr  cntv_ctl_el0, x9
1:  mov  w9, #CPU_M_PROGRAM
    str  w9, [x19, #CPU_MODE]
    ldr  x9, [x30, #PRG_TTBR]
    cbz  x9, 2f
    use_tables x9
2:  prog_get_registers ldp
    ldr  x30, [x30, #(PRG_X + 240)]
    eret
    dsb  nsh
    isb

// From vec_el0_sync, whose 96 bytes at sp hold x0-x3, x9-x12, x19, x20 and x30. x0 = EC or 64, x1 = SVC immediate, x19, x20 = ours.
prog_left:
    ldr  x30, [x19, #CPU_CTX]
    ldr  x9, [x30, #PRG_TTBR]
    cbz  x9, 1f
    ldr  x9, [x19, #CPU_TTBR]
    use_tables x9
1:
    stp  x4, x5, [x30, #(PRG_X + 32)]
    stp  x6, x7, [x30, #(PRG_X + 48)]
    str  x8, [x30, #(PRG_X + 64)]
    stp  x13, x14, [x30, #(PRG_X + 104)]
    stp  x15, x16, [x30, #(PRG_X + 120)]
    stp  x17, x18, [x30, #(PRG_X + 136)]
    stp  x21, x22, [x30, #(PRG_X + 168)]
    stp  x23, x24, [x30, #(PRG_X + 184)]
    stp  x25, x26, [x30, #(PRG_X + 200)]
    stp  x27, x28, [x30, #(PRG_X + 216)]
    str  x29, [x30, #(PRG_X + 232)]
    ldp  x9, x10, [sp]
    stp  x9, x10, [x30, #PRG_X]
    ldp  x9, x10, [sp, #16]
    stp  x9, x10, [x30, #(PRG_X + 16)]
    ldp  x9, x10, [sp, #32]
    stp  x9, x10, [x30, #(PRG_X + 72)]
    ldp  x9, x10, [sp, #48]
    stp  x9, x10, [x30, #(PRG_X + 88)]
    ldp  x9, x10, [sp, #64]
    stp  x9, x10, [x30, #(PRG_X + 152)]
    ldr  x9, [sp, #80]
    str  x9, [x30, #(PRG_X + 240)]
    mrs  x9, sp_el0
    str  x9, [x30, #PRG_SP]
    mrs  x9, elr_el1
    mrs  x10, spsr_el1
    stp  x9, x10, [x30, #PRG_PC]
    mrs  x9, fpcr
    mrs  x10, fpsr
    str  w9, [x30, #PRG_FPCR]
    str  w10, [x30, #(PRG_FPCR + 4)]
    add  x9, x30, #PRG_V
    prog_vectors stp, x9
    str  wzr, [x19, #CPU_MODE]
    ldr  w9, [x19, #ST_TIMER_IRQ]
    cbz  w9, 1f
    msr  cntv_ctl_el0, xzr
    mrs  x9, cntvct_el0
    ldr  x10, [x30, #PRG_UNTIL]
    subs x9, x10, x9
    csel x9, xzr, x9, le
    str  x9, [x30, #PRG_LEFT]
1:  bl   exc_record
    bl   crypto_dit_on
    invoke prog_event
    ldr  x9, [x19, #CPU_SAVED_SP]
    mov  sp, x9
    ldp  x27, x28, [sp, #80]
    ldp  x25, x26, [sp, #64]
    ldp  x23, x24, [sp, #48]
    ldp  x21, x22, [sp, #32]
    ldp  x19, x20, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

// ---- its calls ------------------------------------------------------------------------------------------------
// Run it until it waits for a message. x0 = 1: the message was answered, 0: it gets no answer, 2: the program is gone and has to
// be started again.
prog_run:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    staddr x22, ST_PROGRAM
prog_again:
    bl   prog_enter
    cmp  x0, #3
    b.eq prog_interrupted
    cmp  x0, #1
    b.ne 8f
    ldr  x9, [x22, #PRG_PSTATE]
    and  x9, x9, #~(1 << 29)            // carry set would say that the call failed; here the sign of x0 says it
    str  x9, [x22, #PRG_PSTATE]
    ldr  x9, [x22, #(PRG_X + 128)]      // x16
    ldp  x0, x1, [x22, #PRG_X]
    ldr  x2, [x22, #(PRG_X + 16)]
    cmp  x9, #PRG_CALLS
    b.hs prog_unknown
    addr x10, prog_calls
    ldrsh x10, [x10, x9, lsl #1]
    addr x11, prog_run
    add  x10, x11, x10
    br   x10
prog_unknown:
    mov  x0, #-38
    b    prog_answer
prog_refused:
    mov  x0, #-14
prog_answer:
    str  x0, [x22, #PRG_X]
    b    prog_again
8:  bl   prog_say_fault
prog_gone:
    str  wzr, [x22, #PRG_READY]
    ldr  w9, [x22, #PRG_LOST]
    add  w9, w9, #1
    str  w9, [x22, #PRG_LOST]
    mov  x0, #2
    b    9f
prog_waits:
    ldr  w0, [x22, #PRG_DONE]           // 1 answered, 2 no answer
    and  x0, x0, #1
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// The time for this message is over, or the interrupt came too late to be one. The collector of the program keeps in its arena what it
// is at (rt.bfc, 216 and 224): the one moment when its state is in two places. That one it may end.
prog_interrupted:
    bl   timer_taken
    ldr  x9, [x22, #PRG_ARENA]
    add  x9, x9, #216
    ldtr x1, [x9]
    ldtr x2, [x9, #8]
    cmp  x1, #1
    ccmp x2, #1, #4, ne
    cset x1, eq
    ldr  x0, [x22, #PRG_LEFT]
    ldr  w2, [x22, #PRG_OVER]
    ldr  w3, [x22, #(PRG_OVER + 4)]
    invoke prog_overtime
    cbz  x0, prog_again
    cmp  x0, #1
    b.eq 1f
    cmp  x0, #2
    b.ne prog_gone
    ldr  w9, [x22, #PRG_STOPS]
    add  w9, w9, #1
    str  w9, [x22, #PRG_STOPS]
    mov  w9, #1
    str  w9, [x22, #PRG_OVER]
    ldr  x9, [x22, #PRG_LIMIT]
    str  x9, [x22, #PRG_LEFT]
    addr x0, str_prog_time
    bl   uart_puts
    ldr  x9, [x22, #PRG_ARENA]          // where its heap ends, which it writes itself when it traps
    ldr  x10, [x22, #(PRG_X + 27 * 8)]
    add  x9, x9, #208
    sttr x10, [x9]
    mov  w0, #PRG_TRAP_TIME
    bl   prog_reset
    b    prog_again
1:  ldr  w9, [x22, #PRG_GRACE]
    sub  w9, w9, #1
    str  w9, [x22, #PRG_GRACE]
    ldr  x9, [x19, #ST_TIMER_HZ]
    lsr  x9, x9, #10
    str  x9, [x22, #PRG_LEFT]
    b    prog_again

prog_op_next:                           // 1 -> length of the next message
    ldr  w9, [x22, #PRG_DONE]
    cbnz w9, prog_waits
    ldr  x0, [x22, #PRG_HEAD_LEN]
    ldr  x9, [x22, #PRG_BODY_LEN]
    add  x0, x0, x9
    b    prog_answer

prog_op_take:                           // 2 address, length: the message, head first
    mov  x23, x0
    ldr  x9, [x22, #PRG_HEAD_LEN]
    ldr  x10, [x22, #PRG_BODY_LEN]
    add  x9, x9, x10
    cmp  x1, x9
    b.ne prog_refused
    bl   prog_arena
    cbz  x0, prog_refused
    mov  x0, x23
    add  x1, x22, #PRG_HEAD
    ldr  x2, [x22, #PRG_HEAD_LEN]
    add  x23, x23, x2
    bl   user_put
    mov  x0, x23
    ldp  x1, x2, [x22, #PRG_BODY]
    cbz  x2, 1f
    bl   user_put
1:  mov  x0, #0
    b    prog_answer

prog_op_say:                            // 3 address, length: the answer. It stays where it is until the next message.
    mov  x23, x0
    mov  x24, x1
    bl   prog_shown
    cbz  x0, prog_refused
    stp  x23, x24, [x22, #PRG_ANSWER]
    mov  w9, #1
    str  w9, [x22, #PRG_DONE]
    mov  x0, #0
    b    prog_answer

prog_op_log:                            // 4 address, length: a line for the console
    mov  x9, #4096
    cmp  x1, x9
    csel x1, x1, x9, lo
    mov  x23, x0
    mov  x24, x1
    bl   prog_shown
    cbz  x0, prog_refused
    addr x0, str_prog
    bl   uart_puts
    mov  x0, x23
    mov  x1, x24
    bl   prog_print
    addr x0, str_crlf
    bl   uart_puts
    mov  x0, #0
    b    prog_answer

prog_op_clock:                          // 5 -> ms since 1970, or since the start when nobody knows
    bl   prog_wall_ms
    cbnz x0, prog_answer
    bl   prog_uptime_us
    mov  x9, #1000
    udiv x0, x0, x9
    b    prog_answer

prog_op_random:                         // 6 address, length
    mov  x23, x0
    mov  x24, x1
    mov  x9, #4096
    cmp  x1, x9
    b.hi prog_refused
    bl   prog_arena
    cbz  x0, prog_refused
1:  cbz  x24, 2f
    add  x0, x22, #PRG_SECRET
    mov  x1, #32
    bl   crypto_random
    mov  x25, #32
    cmp  x24, x25
    csel x25, x24, x25, lo
    mov  x0, x23
    add  x1, x22, #PRG_SECRET
    mov  x2, x25
    bl   user_put
    stp  xzr, xzr, [x22, #PRG_SECRET]
    stp  xzr, xzr, [x22, #(PRG_SECRET + 16)]
    add  x23, x23, x25
    sub  x24, x24, x25
    b    1b
2:  mov  x0, #0
    b    prog_answer

prog_op_read:                           // 7 block, address, length
    mov  w26, #2
    cmp  x0, #65536
    b.lo 1f
    mov  x23, x1                // the volume that this image was built with
    mov  x24, x2
    mov  x1, x2
    addr x9, default_cow_begin
    addr x2, default_cow_end
    sub  x2, x2, x9
    invoke prog_site
    tbnz x0, #63, prog_refused
    mov  x25, x0
    mov  x0, x23
    mov  x1, x24
    bl   prog_arena
    cbz  x0, prog_refused
    addr x1, default_cow_begin
    add  x1, x1, x25
    mov  x0, x23
    mov  x2, x24
    bl   user_put
    mov  x0, #0
    b    prog_answer
prog_op_check:                          // 17 the same: 0 when the disk has these bytes there
    mov  w26, #3
    b    1f
prog_op_write:                          // 8 the same; what is missing in the last block is zero
    mov  w26, #1
1:  mov  x23, x1
    mov  x24, x2
    mov  x1, x2
    invoke prog_lba
    tbnz x0, #63, prog_refused
    mov  x25, x0
    mov  x0, x23
    mov  x1, x24
    cmp  w26, #2
    b.eq 2f
    bl   prog_shown
    b    3f
2:  bl   prog_arena
3:  cbz  x0, prog_refused
    cbz  x24, 7f
    ldr  w9, [x19, #ST_NVME_READY]
    cbnz w9, 4f
    bl   nvme_init              // stopped by an earlier failure: every call asks once whether it works again
4:  cbz  x24, 7f
    mov  w28, #1                // a read that failed says nothing about the disk: it is asked once more
    mov  x27, #4096
    cmp  x24, x27
    csel x27, x24, x27, lo
41: ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 8f
    cmp  w26, #1
    b.ne 5f
    bl   prog_dma_page
    mov  x1, x23
    mov  x2, x27
    bl   user_get               // x0 ends behind the last byte
    bl   prog_dma_rest
5:  mov  w0, #2
    cmp  w26, #1
    csel w0, w26, w0, eq
    mov  x1, x25
    bl   nvme_page_io
    cbz  x0, 51f
    cmp  w26, #1
    b.eq 8f
    sub  w28, w28, #1
    tbz  w28, #31, 41b
    b    8f
51: cmp  w26, #1
    b.eq 6f
    bl   prog_dma_page
    cmp  w26, #3
    b.eq 52f
    mov  x1, x0
    mov  x0, x23
    mov  x2, x27
    bl   user_put
    b    6f
52: mov  x1, x23
    mov  x2, x27
    bl   user_same
    cbz  x0, 8f
6:  add  x23, x23, x27
    add  x25, x25, #8
    sub  x24, x24, x27
    b    4b
7:  mov  x0, #0
    b    prog_answer
8:  mov  x0, #-5
    b    prog_answer
prog_dma_page:
    ldr  x0, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_DMA_OFF)
    add  x0, x0, x9
    ret
// Zeros from x0 to the end of its page, unless it is at the start of one.
prog_dma_rest:
1:  tst  x0, #4095
    b.eq 2f
    strb wzr, [x0], #1
    b    1b
2:  ret

prog_op_flush:                          // 9
    bl   nvme_flush
    cmp  x0, #0
    mov  x9, #-5
    csel x0, xzr, x9, eq
    b    prog_answer

prog_op_trap:                           // 10 trap, what the collector did: it enters again and tidies up
    mov  x23, x0
    ldr  w9, [x22, #PRG_TRAPS]
    add  w9, w9, #1
    str  w9, [x22, #PRG_TRAPS]
    addr x0, str_prog_trap
    bl   uart_puts
    mov  x0, x23
    bl   uart_put_dec
    addr x0, str_crlf
    bl   uart_puts
    mov  w0, w23
    cbz  w0, prog_gone
    bl   prog_reset
    b    prog_again

prog_op_given_up:                       // 12: the message that was taken gets no other answer
    mov  w9, #2
    str  w9, [x22, #PRG_DONE]
    mov  x0, #0
    b    prog_answer

prog_op_blocks:                         // 13 -> blocks up to the end of the partition
    mov  x0, #(NVME_COW_END_LBA / 8)
    b    prog_answer

prog_op_env:                            // 15: nothing is set for it
    mov  x0, #-2
    b    prog_answer

prog_op_floor:                          // 16 address, 40: number and HMAC of the newest head
    mov  x23, x0
    cmp  x1, #FLOOR_BYTES
    b.ne prog_refused
    bl   prog_shown
    cbz  x0, prog_refused
    add  x0, x22, #PRG_SECRET
    mov  x1, x23
    mov  x2, #FLOOR_BYTES
    bl   user_get
    add  x0, x22, #PRG_SECRET
    bl   storage_raise_floor
    ldr  w9, [x22, #PRG_DISK]           // a new disk is one no longer: a program that starts again finds a head there
    cmp  w9, #2
    csinc w9, w9, wzr, ne
    str  w9, [x22, #PRG_DISK]
    mov  x0, #0
    b    prog_answer

// 18 what, address, length, room for 72 bytes -> length of the result. Public keys and signatures with a key that the program sends along: 0 scalar (32)
// -> point of Ed25519 (32), 1 expanded Ed25519 key (64), public key (32), message -> signature (64), 2 P-256 key (32) -> public key (65), 3 P-256 key (32),
// message -> signature of RFC 6979 (DER, up to 72). They are here because their time must not depend on the key: a compiler promises nothing about that.
prog_op_sign:
    ldr  x26, [x22, #(PRG_X + 24)]
    mov  x23, x0
    mov  x24, x1
    mov  x25, x2
    cmp  x23, #3
    b.hi prog_refused
    mov  x9, #PRG_SIGN_MAX
    cmp  x25, x9
    b.hi prog_refused
    mov  x9, #32
    mov  x10, #96
    cmp  x23, #1
    csel x9, x10, x9, eq
    cmp  x25, x9
    b.lo prog_refused
    mov  x0, x24
    mov  x1, x25
    bl   prog_shown
    cbz  x0, prog_refused
    mov  x0, x26
    mov  x1, #72
    bl   prog_arena
    cbz  x0, prog_refused
    bl   prog_scratch
    mov  x27, x0                // the result, and 128 bytes on what it is made of
    add  x0, x27, #128
    mov  x1, x24
    mov  x2, x25
    bl   user_get
    add  x24, x27, #128
    cmp  x23, #1
    b.lo 1f
    b.eq 2f
    cmp  x23, #2
    b.eq 3f
    mov  x0, x24
    add  x1, x24, #32
    sub  x2, x25, #32
    mov  x3, x27
    mov  x4, #0
    mov  x5, #0
    bl   ecdsa_p256_sign
    mov  w23, w0
    b    4f
1:  mov  x0, x27
    mov  x1, x24
    bl   ed25519_scalarbase
    mov  w23, #32
    b    4f
2:  mov  x0, x24
    add  x1, x24, #64
    add  x2, x24, #96
    sub  x3, x25, #96
    mov  x4, x27
    bl   crypto_ed25519_sign
    mov  w23, #64
    b    4f
3:  mov  x0, x24
    mov  x1, x27
    bl   crypto_p256_pubkey
    mov  w9, #65
    cmp  w0, #0
    csel w23, w9, wzr, ne
4:  mov  x0, x26
    mov  x1, x27
    mov  x2, x23
    bl   user_put
    mov  x0, x27
    add  x1, x25, #128
    bl   mem_zero_bytes
    mov  x0, x23
    b    prog_answer

.pushsection .rodata.boot,"a"
.balign 2
prog_calls:
    .hword prog_unknown - prog_run,  prog_op_next - prog_run,   prog_op_take - prog_run,   prog_op_say - prog_run
    .hword prog_op_log - prog_run,   prog_op_clock - prog_run,  prog_op_random - prog_run, prog_op_read - prog_run
    .hword prog_op_write - prog_run, prog_op_flush - prog_run,  prog_op_trap - prog_run,   prog_gone - prog_run
    .hword prog_op_given_up - prog_run, prog_op_blocks - prog_run, prog_gone - prog_run,   prog_op_env - prog_run
    .hword prog_op_floor - prog_run, prog_op_check - prog_run,  prog_op_sign - prog_run,   prog_op_job - prog_run
    .hword prog_op_job_look - prog_run, prog_op_job_take - prog_run, prog_op_job_end - prog_run
str_crlf:       .asciz "\r\n"
str_imds_put_tok:
    .asciz "PUT /latest/api/token HTTP/1.1\r\nHost: 169.254.169.254\r\nX-aws-ec2-metadata-token-ttl-seconds: 21600\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
str_imds_get_iid:
    .asciz "GET /latest/meta-data/instance-id HTTP/1.1\r\nHost: 169.254.169.254\r\nX-aws-ec2-metadata-token: "
str_imds_tail:
    .asciz "\r\nConnection: close\r\n\r\n"
str_prog:       .asciz "[PROGRAM] "
str_prog_trap:  .asciz "[PROGRAM] trap "
str_prog_timer: .asciz "[WARN] the timer cannot interrupt: a message may take any time\r\n"
str_prog_time:  .asciz "[PROGRAM] a message took too long\r\n"
str_prog_fault: .asciz "[PROGRAM] stopped: esr="
str_prog_at:    .asciz " at="
str_prog_far:   .asciz " address="
str_prog_again: .asciz "[PROGRAM] starts again from its disk\r\n"
str_prog_dead:  .asciz "[PROGRAM] does not start\r\n"
prog_sorry:
    .ascii "HTTP/1.1 500 Internal Server Error\r\nContent-Type: application/json\r\nContent-Length: 171\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n"
prog_sorry_body:
    .ascii "{\"ok\":false,\"error\":\"request_stopped\",\"hint\":\"The machine had to stop this call. What it had not made durable is undone. "
    .ascii "Read what you need to know before you ask again.\"}"
prog_sorry_end:
.if (prog_sorry_end - prog_sorry_body) != 171
    .error "Content-Length of prog_sorry"
.endif
prog_busy:
    .ascii "HTTP/1.1 503 Service Unavailable\r\nContent-Type: application/json\r\nContent-Length: 157\r\nCache-Control: no-store\r\nRetry-After: 1\r\nConnection: close\r\n\r\n"
prog_busy_body:
    .ascii "{\"ok\":false,\"error\":\"too_many_long_answers\",\"hint\":\"The call was done, but six others are still fetching long answers. Read again in a moment.\",\"status\":503}"
prog_busy_end:
.if (prog_busy_end - prog_busy_body) != 157
    .error "Content-Length of prog_busy"
.endif
.popsection

prog_say_fault:
    stp  x29, x30, [sp, #-16]!
    addr x0, str_prog_fault
    bl   uart_puts
    ldr  x0, [x19, #CPU_ESR]
    bl   uart_put_hex64
    addr x0, str_prog_at
    bl   uart_puts
    ldr  x0, [x19, #CPU_ELR]
    addr x9, program_begin
    sub  x0, x0, x9
    bl   uart_put_hex64
    addr x0, str_prog_far
    bl   uart_puts
    ldr  x0, [x19, #CPU_FAR]
    bl   uart_put_hex64
    addr x0, str_crlf
    bl   uart_puts
    ldp  x29, x30, [sp], #16
    ret

// x1 bytes at x0 of the program to the console: a line ends with CR LF there, and no other control character passes.
prog_print:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  x23, x1
1:  cbz  x23, 9f
    ldtrb w0, [x22]
    add  x22, x22, #1
    sub  x23, x23, #1
    cmp  w0, #10
    b.eq 2f
    cmp  w0, #32
    b.lo 1b
    bl   uart_putc
    b    1b
2:  addr x0, str_crlf
    bl   uart_puts
    b    1b
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// ---- messages -------------------------------------------------------------------------------------------------
// Hand over the message whose head is in PRG_HEAD, with x1 bytes at x0 behind it. x0 as from prog_run.
prog_ask:
    staddr x9, ST_PROGRAM
    ldr  w10, [x9, #PRG_READY]
    ldr  w11, [x19, #CPU_EL0_READY]
    cmp  w11, #0
    ccmp w10, #0, #4, ne
    b.eq 8f
    stp  x0, x1, [x9, #PRG_BODY]
    str  wzr, [x9, #PRG_DONE]
    str  xzr, [x9, #PRG_ANSWER_LEN]
    ldr  x10, [x9, #PRG_HEAD_LEN]
    add  x10, x10, x1
    str  x10, [x9, #PRG_X]      // what the call that it waits in returns
    mov  w11, #1
    ldrb w10, [x9, #PRG_HEAD]
    cmp  w10, #'B'
    mov  w10, #PROG_START_LIMITS
    csel w11, w10, w11, eq
    ldr  x10, [x9, #PRG_LIMIT]
    mul  x10, x10, x11
    str  x10, [x9, #PRG_LEFT]
    mov  w10, #PRG_GRACES
    str  wzr, [x9, #PRG_OVER]
    str  w10, [x9, #(PRG_OVER + 4)]
    b    prog_run
8:  str  xzr, [x9, #PRG_ANSWER_LEN]
    mov  x0, #2
    ret

// What the disk is, for the program, and the limits that hold until it says something else.
prog_storage:
    str  x30, [sp, #-16]!
    mov  w9, #FW_SYN_CAP_DEFAULT
    str  w9, [x19, #ST_FW_SYN_TOKENS]
    str  w9, [x19, #ST_FW_SYN_CAP]
    staddr x9, ST_NVME_STATE
    ldr  w1, [x9]
    cmp  w1, #2
    mov  w10, #1
    csel w1, w1, w10, ls        // 3 (did not stop) is as unusable as 1
    ldr  w0, [x19, #ST_SEAL_MODE]
    staddr x9, ST_SEAL_FLOOR
    ldr  x2, [x9]
    invoke cow_boot_plan
    str  x0, [sp, #8]
    mov  x1, #0
    cbz  x0, 1f
    lsr  x9, x0, #8
    cbnz x9, 1f
    bl   storage_check_layout
    mov  x1, x0
    cmp  x0, #STR_IO_ERROR      // a command that failed says nothing about the disk: if the controller works, look once more
    b.ne 1f
    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 1f
    bl   storage_check_layout
    mov  x1, x0
1:  ldr  x0, [sp, #8]
    invoke prog_disk
    staddr x9, ST_PROGRAM
    str  w0, [x9, #PRG_DISK]
    ldr  x30, [sp], #16
    ret

// Start it, with all that it has to know, and take over its TLS identity. x0 = 1, or 0 when it does not start.
prog_boot:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    staddr x22, ST_PROGRAM
    str  wzr, [x22, #PRG_READY]
    ldr  w9, [x19, #CPU_EL0_READY]
    cbz  w9, 8f                 // every barrier around EL0 was seen to hold, or nothing runs there
    add  x9, x22, #PRG_NEED     // nobody waits for the rest of a request that the last run has seen
    mov  w10, #TCP_MAX_SLOTS
1:  str  wzr, [x9], #4
    subs w10, w10, #1
    b.ne 1b
    mov  w0, #0
    bl   prog_reset
    ldr  x9, [x22, #PRG_LIMIT]
    str  x9, [x22, #PRG_LEFT]
    mov  w9, #PRG_GRACES
    str  wzr, [x22, #PRG_OVER]
    str  w9, [x22, #(PRG_OVER + 4)]
    mov  w9, #1
    str  w9, [x22, #PRG_DONE]
    bl   prog_run
    cmp  x0, #1
    b.ne 8f
    mov  w9, #1
    str  w9, [x22, #PRG_READY]

    add  x23, x22, #PRG_HEAD
    mov  w9, #'B'
    strb w9, [x23]
    bl   prog_uptime_us
    stur x0, [x23, #1]
    bl   prog_wall_ms
    stur x0, [x23, #9]
    add  x0, x23, #17
    mov  x1, #32
    bl   crypto_random
    add  x0, x23, #33
    mov  x1, #32
    bl   crypto_random
    add  x0, x23, #65
    staddr x1, ST_IMAGE_SHA256
    mov  x2, #32
    bl   mem_copy_bytes
    ldr  w9, [x22, #PRG_DISK]
    strb w9, [x23, #97]
    add  x0, x23, #98
    add  x1, x22, #PRG_ROOT
    mov  x2, #32
    bl   mem_copy_bytes
    staddr x9, ST_SEAL_FLOOR
    ldr  x9, [x9]
    stur x9, [x23, #130]
    add  x0, x23, #138
    staddr x1, ST_FLOOR_MAC
    mov  x2, #32
    bl   mem_copy_bytes
    add  x0, x23, #170
    add  x1, x19, #ST_IID_STR
    ldr  w24, [x19, #ST_IID_LEN]
    uxtw x2, w24
    str  w24, [x22, #PRG_IID_SENT]
    bl   mem_copy_bytes
    add  x9, x24, #170
    str  x9, [x22, #PRG_HEAD_LEN]
    mov  x0, #0
    mov  x1, #0
    bl   prog_ask
    mov  x24, x0
    mov  x0, x23                // the root key and the random bytes
    mov  x1, #PRG_HEAD_BYTES
    bl   mem_zero_bytes
    cmp  x24, #1
    b.ne 8f
    ldp  x0, x1, [x22, #PRG_ANSWER]
    bl   prog_print
    bl   prog_identity
    cbnz x0, 9f
8:  str  wzr, [x22, #PRG_READY]
    addr x0, str_prog_dead
    bl   uart_puts
    mov  x0, #0
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Ask for the TLS key and the certificates, and use them from the next handshake on. x0 = 1 / 0
//   answer: 64 bytes as with every request, key (32), number of certificates (4), 1 = they are the owner's (4), length of the list (8), the list
prog_identity:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    staddr x22, ST_PROGRAM
    mov  w9, #'T'
    strb w9, [x22, #PRG_HEAD]
    mov  x9, #1
    str  x9, [x22, #PRG_HEAD_LEN]
    mov  x0, #0
    mov  x1, #0
    bl   prog_ask
    cmp  x0, #1
    b.ne 8f
    ldp  x23, x24, [x22, #PRG_ANSWER]
    cmp  x24, #(PRG_FACTS_BYTES + 48)
    b.lo 8f
    bl   prog_take_facts
    add  x0, x22, #PRG_SECRET
    add  x1, x23, #PRG_FACTS_BYTES
    mov  x2, #48
    bl   user_get
    ldr  x9, [x22, #(PRG_SECRET + 40)]
    sub  x24, x24, #(PRG_FACTS_BYTES + 48)
    cmp  x9, x24
    b.ne 8f
    mov  x10, #COW_TLS_MAX_LIST
    cmp  x9, x10
    b.hi 8f
    mov  x0, #ST_TLS_P256_PRIV
    add  x0, x19, x0
    add  x1, x22, #PRG_SECRET
    mov  x2, #32
    bl   mem_copy_bytes
    mov  x0, #ST_TLS_P256_PRIV
    add  x0, x19, x0
    mov  x1, #ST_TLS_P256_PUB
    add  x1, x19, x1
    bl   crypto_p256_pubkey
    cbz  w0, 8f
    cbnz x24, 1f
    bl   crypto_p256_build_selfsigned_cert
    b    7f
1:  add  x0, x19, #ST_TLS_CERT_LIST
    add  x1, x23, #(PRG_FACTS_BYTES + 48)
    mov  x2, x24
    bl   user_get
    ldr  w9, [x22, #(PRG_SECRET + 32)]
    ldr  w10, [x22, #(PRG_SECRET + 36)]
    str  w9, [x19, #ST_TLS_CERT_COUNT]
    str  w10, [x19, #ST_TLS_CERT_CUSTOM]
    str  w24, [x19, #ST_TLS_CERT_LIST_LEN]
    str  wzr, [x19, #ST_TLS_CERT_ALG]
7:  mov  x24, #1
    b    9f
8:  mov  x24, #0
9:  add  x0, x22, #PRG_SECRET
    mov  x1, #48
    bl   mem_zero_bytes
    mov  x0, x24
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// The 64 bytes in front of an answer that has them: what the drivers do from now on. They stay in PRG_FACTS.
prog_take_facts:
    str  x30, [sp, #-16]!
    staddr x9, ST_PROGRAM
    add  x0, x9, #PRG_FACTS
    ldr  x1, [x9, #PRG_ANSWER]
    mov  x2, #PRG_FACTS_BYTES
    bl   user_get
    staddr x11, ST_PROGRAM
    ldp  x9, x10, [x11, #PRG_FACTS]
    ubfx x9, x9, #60, #1        // firewall on
    bfi  x21, x9, #60, #1
    cbz  x10, 1f
    str  w10, [x19, #ST_PENDING_POWER_OP]
1:  ldp  x9, x10, [x11, #(PRG_FACTS + 16)]
    str  w9, [x19, #ST_FW_DENY_IP]
    str  w10, [x19, #ST_FW_DENY_MASK]
    ldr  x9, [x11, #(PRG_FACTS + 32)]
    str  w9, [x19, #ST_FW_SYN_CAP]
    ldr  x30, [sp], #16
    ret

// The instance id came after the program had started.
prog_tell_id:
    staddr x9, ST_PROGRAM
    ldr  w10, [x9, #PRG_IID_SENT]
    ldr  w11, [x19, #ST_IID_LEN]
    cmp  w10, w11
    b.eq 9f
    str  w11, [x9, #PRG_IID_SENT]
    mov  w10, #'I'
    strb w10, [x9, #PRG_HEAD]
    mov  x10, #1
    str  x10, [x9, #PRG_HEAD_LEN]
    add  x0, x19, #ST_IID_STR
    uxtw x1, w11
    b    prog_ask
9:  ret

// Can the request received so far be answered? x0 = start of the slot's receive buffer, w1 = bytes in it. x0 = 1: it was, and
// beacon_handle_http has the answer; 0: the program wants more of it.
http_check_complete:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0
    uxtw x23, w1
    staddr x25, ST_PROGRAM
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TCP_RX_OFF
    add  x9, x9, x10
    sub  x9, x0, x9
    lsr  x24, x9, #17
    add  x26, x25, #PRG_NEED
    add  x26, x26, x24, lsl #2
    ldr  w9, [x26]
    cmp  w23, w9
    mov  x0, #0
    b.lo 9f
    str  wzr, [x26]

    mov  x9, #ST_TCP_TABLE
    add  x9, x19, x9
    add  x27, x9, x24, lsl #6
    add  x24, x25, #PRG_HEAD
    bl   prog_uptime_us
    stur x0, [x24, #2]
    ldr  w9, [x27, #TCS_PEER_IP]
    stur w9, [x24, #10]
    ldrb w9, [x27, #TCS_IS_TLS]
    cmp  w9, #0
    cset w9, ne
    orr  w9, w9, #6             // more can come; facts follow
    staddr x10, ST_FLOOR_PENDING
    ldr  w10, [x10]
    cbz  w10, 1f
    orr  w9, w9, #8
1:  str  w9, [x25, #PRG_KEEP]
    ldrb w9, [x27, #TCS_IS_TLS]
    cbz  w9, 3f
    mov  x0, #0                 // other connections that have stayed open
    mov  x2, #0                 // those of this source
    ldr  w13, [x27, #TCS_PEER_IP]
    mov  x9, #ST_TCP_TABLE
    add  x9, x19, x9
    mov  w10, #TCP_MAX_SLOTS
2:  ldp  w11, w12, [x9, #TCS_STATE]     // and TCS_PEER_IP
    cmp  x9, x27
    b.eq 21f
    cmp  w11, #2
    b.ne 21f
    slot_ext x11, x9
    ldrb w11, [x11, #TCX_KEPT]
    cbz  w11, 21f
    add  x0, x0, #1
    cmp  w12, w13
    cinc x2, x2, eq
21: add  x9, x9, #TCP_SLOT_SIZE
    subs w10, w10, #1
    b.ne 2b
    sub  x9, x27, x19
    add  x9, x19, x9, lsr #1
    ldrb w1, [x9, #TCX_KEPT]
    invoke tcp_keep
    ldr  w9, [x25, #PRG_KEEP]
    orr  w9, w9, w0, lsl #4     // it may stay open for another request
    str  w9, [x25, #PRG_KEEP]
3:  ldr  w9, [x25, #PRG_KEEP]
    mov  w10, #'H'
    strb w10, [x24]
    strb w9, [x24, #1]
    add  x10, x24, #14
    ldr  w9, [x19, #ST_MMU_PTE_CHECKED]
    ldr  w11, [x19, #ST_SMP_CORES]
    stp  x9, x11, [x10]
    ldr  x9, [x19, #ST_TLS_HANDSHAKES]
    ldr  x11, [x19, #ST_TLS_RECORDS_RX]
    stp  x9, x11, [x10, #16]
    ldr  x9, [x19, #ST_TLS_RECORDS_TX]
    ldr  x11, [x19, #ST_FW_DROPS]
    stp  x9, x11, [x10, #32]
    ldr  w9, [x25, #PRG_LOST]
    ldr  w11, [x25, #PRG_STOPS]
    add  w9, w9, w11
    ldr  x11, [x25, #PRG_LIMIT] // seconds that a message may take, 0 = there is no limit
    ldr  x12, [x19, #ST_TIMER_HZ]
    udiv x11, x11, x12
    ldr  w12, [x19, #ST_TIMER_IRQ]
    cmp  w12, #0
    csel x11, x11, xzr, ne
    orr  x9, x9, x11, lsl #32
    ldr  x11, [x19, #ST_IPV6_PKTS]
    stp  x9, x11, [x10, #48]
    mov  x9, #PRG_H_BYTES
    str  x9, [x25, #PRG_HEAD_LEN]
    mov  x0, x22
    mov  x1, x23
    bl   prog_ask
    cmp  x0, #1
    b.ne 6f
    ldr  x9, [x25, #PRG_ANSWER_LEN]
    cmp  x9, #PRG_FACTS_BYTES
    b.lo 6f
    b.hi 7f
    bl   prog_take_facts        // no more than those: it wants the rest of the request
    ldr  x9, [x25, #(PRG_FACTS + 48)]
    add  x10, x23, #1
    cmp  x9, x10
    csel x9, x9, x10, hs
    mov  x10, #0x20000
    cmp  x9, x10
    csel x9, x9, x10, lo
    str  w9, [x26]
    str  xzr, [x25, #PRG_ANSWER_LEN]
    mov  x0, #0
    b    9f
6:  str  xzr, [x25, #PRG_ANSWER_LEN]
    ldr  w9, [x25, #PRG_READY]
    cbnz w9, 7f
    addr x0, str_prog_again
    bl   uart_puts
    bl   prog_boot
    str  xzr, [x25, #PRG_ANSWER_LEN]
7:  mov  x0, #1
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// The answer when no buffer for a long one is free, to x0. w0 = its bytes
http_say_busy:
    stp  x29, x30, [sp, #-16]!
    addr x1, prog_busy
    mov  x2, #(prog_busy_end - prog_busy)
    bl   mem_copy_bytes
    mov  w0, #(prog_busy_end - prog_busy)
    ldp  x29, x30, [sp], #16
    ret

// The answer that http_check_complete got, to x2, and what it says to the drivers. x0 = its bytes; more than HTTP_RESP_MAX = nothing
// was copied. A request that was stopped gets a fixed answer. x1 = 1: the answer says that the connection stays open, which http_check_complete allowed.
beacon_handle_http:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    staddr x22, ST_PROGRAM
    mov  x24, x2
    ldr  x23, [x22, #PRG_ANSWER_LEN]
    str  xzr, [sp, #40]
    cbz  x23, 7f
    bl   prog_take_facts
    ldr  x9, [x22, #(PRG_FACTS + 56)]
    ldr  w10, [x22, #PRG_KEEP]
    ubfx w10, w10, #4, #1
    cmp  x9, #1
    csel w10, w10, wzr, eq
    str  x10, [sp, #40]
    sub  x23, x23, #PRG_FACTS_BYTES
    mov  x9, #HTTP_RESP_MAX
    cmp  x23, x9
    b.hi 1f
    mov  x0, x24
    ldr  x1, [x22, #PRG_ANSWER]
    add  x1, x1, #PRG_FACTS_BYTES
    mov  x2, x23
    bl   user_get
1:  str  xzr, [x22, #PRG_ANSWER_LEN]
    ldr  x9, [x22, #(PRG_FACTS + 40)]
    cbz  x9, 9f
    bl   prog_identity
    b    9f
7:  mov  x0, x24
    addr x1, prog_sorry
    mov  x2, #(prog_sorry_end - prog_sorry)
    mov  x23, x2
    bl   mem_copy_bytes
9:  mov  x0, x23
    ldr  x1, [sp, #40]
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret
