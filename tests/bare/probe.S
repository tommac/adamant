// A job that tries what a job may not (tests/security/test_jobs.py). Its task is a number and two operands, 8 bytes each; its answer what it got.
// x19 = its arena, x20 = the bytes of that. It stands only in the image for tests (tools/build.py).
.section .text.boot,"ax"
.global _start
_start:
    mov  x19, x0
    mov  x20, x1
    orr  x21, x3, x4            // everything that it was not given has to be zero
    .irp r, 5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,24,25,26,27,28,29,30
    orr  x21, x21, x\r
    .endr
    fmov x9, d0
    orr  x21, x21, x9
    fmov x9, d31
    orr  x21, x21, x9
    mrs  x9, tpidr_el0          // a register that EL0 has to itself: nothing in it, and something for the next one to find
    orr  x21, x21, x9
    msr  tpidr_el0, x0
    mov  x16, #1
    svc  #0x80
    mov  x1, x0
    mov  x22, x0
    mov  x0, x19
    mov  x16, #2
    svc  #0x80
    ldp  x23, x24, [x19]
    ldr  x25, [x19, #16]
    cmp  x23, #0
    b.eq 10f
    cmp  x23, #1
    b.eq 11f
    cmp  x23, #2
    b.eq 12f
    cmp  x23, #3
    b.eq 13f
    cmp  x23, #4
    b.eq 14f
    cmp  x23, #5
    b.eq 15f
    cmp  x23, #6
    b.eq 16f
    cmp  x23, #7
    b.eq 17f
    cmp  x23, #8
    b.eq 18f
    cmp  x23, #9
    b.eq 19f
    cmp  x23, #10
    b.eq 20f
    cmp  x23, #11
    b.eq 21f
    cmp  x23, #12
    b.eq 22f
    cmp  x23, #13
    b.eq 23f
    svc  #0                     // no other exception is a call
10: mov  x0, x21                // the registers that it started with
    b    99f
11: ldr  x0, [x24]              // read
    b    99f
12: str  x25, [x24]             // write
    ldr  x0, [x24]
    b    99f
13: br   x24                    // go there
14: b    14b                    // never end
15: mov  x16, x24               // call: number, first operand; the second is 64 and the third 0
    mov  x0, x25
    mov  x1, #64
    mov  x2, #0
    mov  x3, #60
    svc  #0x80
    b    99f
16: add  x1, x19, x20           // write all of its memory, from the end
    mov  x2, x24
161:
    str  x2, [x1, #-8]!
    cmp  x1, x19
    b.hi 161b
    mov  x0, #0
    b    99f
17: mov  x0, #0                 // is anything there but its task and zeros?
    add  x1, x19, #24
    add  x2, x19, x20
171:
    ldr  x9, [x1], #8
    orr  x0, x0, x9
    cmp  x1, x2
    b.lo 171b
    mov  x1, sp
    sub  x2, x1, #0x800, lsl #12
172:
    ldr  x9, [x1, #-8]!
    orr  x0, x0, x9
    cmp  x1, x2
    b.hi 172b
    b    99f
18: sub  sp, sp, #4096          // a stack that never ends
    str  x0, [sp]
    b    18b
19: mrs  x0, cntvct_el0         // the time
    b    99f
20: mov  x0, x24                // trap
    mov  x16, #10
    svc  #0x80
    b    20b
21: add  x0, x19, #64           // two answers, a log line, and a second task
    mov  x1, #3
    mov  x16, #4
    svc  #0x80
    mov  x16, #1
    svc  #0x80
    b    99f
22: mov  x0, x19                // the same task once more
    mov  x1, x22
    mov  x16, #2
    svc  #0x80
    b    99f
23: mov  x9, #0                 // computes for a while: x24 rounds
231:
    add  x9, x9, #1
    cmp  x9, x24
    b.lo 231b
    mov  x0, x9
99: str  x0, [x19]
    mov  x0, x19
    mov  x1, #8
    mov  x16, #3
    svc  #0x80
    b    99b
