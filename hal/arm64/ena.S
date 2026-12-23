// ============================================================================
// Adamant OS 1.0 — Bare-Metal AWS Nitro ENA Driver (0x1d0f : 0xec20 / 0xec21)
// Supports MMIO readless + direct BAR0, Host Memory SQ + BAR2 LLQ TX, zero C/Rust.
// ============================================================================

ena_read32:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    ldr  x22, [x19, #ST_ENA_REGS]
    ldr  w9, [x19, #ST_ENA_READLESS]
    cbz  w9, 5f

    ldr  x10, [x19, #ST_WS_BASE]
    mov  x12, #WS_ENA_OFF
    add  x10, x10, x12
    mov  x12, #ENA_MMIO_RESP
    add  x10, x10, x12
    ldr  w11, [x19, #ST_ENA_MMIO_SEQ]
    add  w11, w11, #1
    and  w11, w11, #0xffff
    cbnz w11, 1f
    mov  w11, #1
1:  str  w11, [x19, #ST_ENA_MMIO_SEQ]
    mov  w13, #0x5a5a
    eor  w12, w11, w13
    strh w12, [x10, #0]
    dsb  sy
    orr  w12, w11, w0, lsl #16
    str  w12, [x22, #0x5c]
    dsb  sy

    mov  w13, #2000
2:  dsb  sy
    ldrh w14, [x10, #0]
    cmp  w14, w11
    b.eq 3f
    sub  sp, sp, #32
    stp  x0, x10, [sp]
    stp  x11, x13, [sp, #16]
    mov  w0, #5
    bl   delay_us
    ldp  x0, x10, [sp]
    ldp  x11, x13, [sp, #16]
    add  sp, sp, #32
    subs w13, w13, #1
    b.ne 2b
    str  wzr, [x19, #ST_ENA_READLESS]
    b    5f
3:  ldr  w0, [x10, #4]
    b    9f

5:  ldr  w0, [x22, x0]
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

ena_admin_cmd:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x24, x0
    mov  x25, x1
    ldr  x22, [x19, #ST_ENA_REGS]
    ldr  x23, [x19, #ST_WS_BASE]
    mov  x9, #WS_ENA_OFF
    add  x23, x23, x9

    ldr  w9, [x19, #ST_ENA_AQ_PROD]
    ldr  w10, [x19, #ST_ENA_AQ_PHASE]
    and  w11, w9, #(ENA_AQ_DEPTH - 1)

    and  w12, w9, #0x0fff
    strh w12, [x24, #0]
    ldrb w13, [x24, #3]
    bic  w13, w13, #1
    orr  w13, w13, w10
    strb w13, [x24, #3]

    add  x14, x23, #ENA_AQ_OFF
    add  x14, x14, x11, lsl #6
    ldp  x15, x16, [x24, #0]
    stp  x15, x16, [x14, #0]
    ldp  x15, x16, [x24, #16]
    stp  x15, x16, [x14, #16]
    ldp  x15, x16, [x24, #32]
    stp  x15, x16, [x14, #32]
    ldp  x15, x16, [x24, #48]
    stp  x15, x16, [x14, #48]
    dsb  sy

    add  w9, w9, #1
    str  w9, [x19, #ST_ENA_AQ_PROD]
    tst  w9, #(ENA_AQ_DEPTH - 1)
    b.ne 1f
    eor  w10, w10, #1
    str  w10, [x19, #ST_ENA_AQ_PHASE]
1:  str  w9, [x22, #0x2c]
    dsb  sy

    ldr  w9, [x19, #ST_ENA_ACQ_CONS]
    ldr  w10, [x19, #ST_ENA_ACQ_PHASE]
    and  w11, w9, #(ENA_AQ_DEPTH - 1)
    add  x14, x23, #ENA_ACQ_OFF
    add  x14, x14, x11, lsl #6
    mov  w15, #4000
2:  dsb  sy
    ldrb w16, [x14, #3]
    and  w16, w16, #1
    cmp  w16, w10
    b.eq 3f
    sub  sp, sp, #32
    stp  x9, x10, [sp]
    stp  x14, x15, [sp, #16]
    mov  w0, #500
    bl   delay_us
    ldp  x9, x10, [sp]
    ldp  x14, x15, [sp, #16]
    add  sp, sp, #32
    subs w15, w15, #1
    b.ne 2b
    mov  x0, #-1
    b    9f

3:  dsb  sy
    ldp  x15, x16, [x14, #0]
    stp  x15, x16, [x25, #0]
    ldp  x15, x16, [x14, #16]
    stp  x15, x16, [x25, #16]
    ldp  x15, x16, [x14, #32]
    stp  x15, x16, [x25, #32]
    ldp  x15, x16, [x14, #48]
    stp  x15, x16, [x25, #48]

    add  w9, w9, #1
    str  w9, [x19, #ST_ENA_ACQ_CONS]
    tst  w9, #(ENA_AQ_DEPTH - 1)
    b.ne 4f
    eor  w10, w10, #1
    str  w10, [x19, #ST_ENA_ACQ_PHASE]
4:  ldrb w16, [x25, #2]
    cbnz w16, 8f
    mov  x0, #0
    b    9f
8:  mov  x0, #-1
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

ena_refill_rx:
    ldr  x9, [x19, #ST_ENA_REGS]
    cbz  x9, 9f
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x11, #WS_ENA_OFF
    add  x10, x10, x11
    ldr  w11, [x19, #ST_ENA_RX_PROD]
    ldr  w12, [x19, #ST_ENA_RX_CONS]
    ldr  w13, [x19, #ST_ENA_RX_PHASE]
    mov  w14, #0

1:  sub  w15, w11, w12
    cmp  w15, #ENA_Q_DEPTH
    b.hs 2f

    and  w15, w11, #(ENA_Q_DEPTH - 1)
    add  x16, x10, #ENA_RX_SQ_OFF
    add  x16, x16, x15, lsl #4
    add  x17, x10, #ENA_RX_BUFS_OFF
    add  x17, x17, x15, lsl #11

    mov  w0, #1600
    strh w0, [x16, #0]
    strb wzr, [x16, #2]
    strh w15, [x16, #4]
    strh wzr, [x16, #6]
    str  w17, [x16, #8]
    lsr  x0, x17, #32
    strh w0, [x16, #12]
    strh wzr, [x16, #14]
    dsb  sy
    orr  w0, w13, #0x1c
    strb w0, [x16, #3]

    add  w11, w11, #1
    add  w14, w14, #1
    tst  w11, #(ENA_Q_DEPTH - 1)
    b.ne 1b
    eor  w13, w13, #1
    b    1b

2:  cbz  w14, 9f
    str  w11, [x19, #ST_ENA_RX_PROD]
    str  w13, [x19, #ST_ENA_RX_PHASE]
    dsb  sy
    ldr  w15, [x19, #ST_ENA_RX_DB]
    str  w11, [x9, x15]
    dsb  sy
9:  ret

ena_init:
    stp  x29, x30, [sp, #-176]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]

    ldr  x22, [x19, #ST_ENA_REGS]
    cbz  x22, 8f
    ldr  x23, [x19, #ST_WS_BASE]
    mov  x9, #WS_ENA_OFF
    add  x23, x23, x9

    mov  x9, #0
    mov  x10, #0x20000
0:  str  xzr, [x23, x9]
    add  x9, x9, #8
    cmp  x9, x10
    b.lo 0b

    mov  x12, #ENA_MMIO_RESP
    add  x10, x23, x12
    str  w10, [x22, #0x60]
    lsr  x11, x10, #32
    str  w11, [x22, #0x64]
    dsb  sy
    ldr  w9, [x22, #0x58]
    cmn  w9, #1
    cset w10, eq
    str  w10, [x19, #ST_ENA_READLESS]

    mov  w9, #1
    str  w9, [x22, #0x54]
    mov  x12, #ENA_MMIO_RESP
    add  x10, x23, x12
    str  w10, [x22, #0x60]
    lsr  x11, x10, #32
    str  w11, [x22, #0x64]
    dsb  sy

    mov  w24, #1000
1:  mov  w0, #0x58
    bl   ena_read32
    tbnz w0, #3, 2f
    mov  w0, #500
    bl   delay_us
    subs w24, w24, #1
    b.ne 1b
2:  str  wzr, [x22, #0x54]
    dsb  sy
    mov  w24, #2000
3:  mov  w0, #0x58
    bl   ena_read32
    mov  w10, #9
    and  w9, w0, w10
    cmp  w9, #1
    b.eq 4f
    mov  w0, #500
    bl   delay_us
    subs w24, w24, #1
    b.ne 3b
    b    8f

4:  mov  w9, #1
    str  wzr, [x19, #ST_ENA_AQ_PROD]
    str  w9,  [x19, #ST_ENA_AQ_PHASE]
    str  wzr, [x19, #ST_ENA_ACQ_CONS]
    str  w9,  [x19, #ST_ENA_ACQ_PHASE]
    str  wzr, [x19, #ST_ENA_TX_PROD]
    str  w9,  [x19, #ST_ENA_TX_PHASE]
    str  wzr, [x19, #ST_ENA_TX_CONS]
    str  w9,  [x19, #ST_ENA_TX_CPHASE]
    str  wzr, [x19, #ST_ENA_RX_PROD]
    str  w9,  [x19, #ST_ENA_RX_PHASE]
    str  wzr, [x19, #ST_ENA_RX_CONS]
    str  w9,  [x19, #ST_ENA_RX_CPHASE]
    str  wzr, [x19, #ST_ENA_USE_LLQ]

    movz w12, #ENA_AQ_DEPTH
    movk w12, #64, lsl #16
    add  x10, x23, #ENA_ACQ_OFF
    str  w10, [x22, #0x20]
    lsr  x11, x10, #32
    str  w11, [x22, #0x24]
    str  w12, [x22, #0x28]

    add  x10, x23, #ENA_AQ_OFF
    str  w10, [x22, #0x10]
    lsr  x11, x10, #32
    str  w11, [x22, #0x14]
    str  w12, [x22, #0x18]

    add  x10, x23, #ENA_AENQ_OFF
    str  w10, [x22, #0x38]
    lsr  x11, x10, #32
    str  w11, [x22, #0x3c]
    str  w12, [x22, #0x34]
    dsb  sy

    add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    mov  w9, #9
    strb w9, [x0, #2]
    mov  w9, #26
    strb w9, [x0, #17]
    bl   ena_admin_cmd

    add  x10, x23, #ENA_HOST_OFF
    mov  w9, #1
    str  w9, [x10, #0]
    // "ADAMANT1" = 0x31544e414d414441
    movz x9, #0x4441
    movk x9, #0x4d41, lsl #16
    movk x9, #0x4e41, lsl #32
    movk x9, #0x3154, lsl #48
    str  x9, [x10, #4]
    mov  w9, #2
    str  w9, [x10, #168]
    mov  w9, #0x0200
    strh w9, [x10, #180]
    ldr  w9, [x19, #ST_ENA_BDF]
    strh w9, [x10, #182]
    ldr  w9, [x19, #ST_SMP_CORES]
    cbnz w9, 405f
    mov  w9, #1
405:strh w9, [x10, #184]

    add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    add  x10, x23, #ENA_HOST_OFF
    mov  w9, #9
    strb w9, [x0, #2]
    mov  w9, #28
    strb w9, [x0, #17]
    str  w10, [x0, #20]
    lsr  x11, x10, #32
    strh w11, [x0, #24]
    bl   ena_admin_cmd

    add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    mov  w9, #8
    strb w9, [x0, #2]
    mov  w9, #1
    strb w9, [x0, #16]
    strb w9, [x0, #17]
    bl   ena_admin_cmd
    cbnz x0, 8f

    add  x1, sp, #112
    ldr  w24, [x1, #16]
    ldr  w9, [x1, #40]
    str  w9, [x19, #ST_ENA_MTU]
    mov  x10, #0
    mov  x11, #0
41: ldrb w12, [x1, #32]
    add  x1, x1, #1
    add  x13, x19, #ST_OUR_MAC_BYTES
    strb w12, [x13, x11]
    lsl  x10, x10, #8
    orr  x10, x10, x12
    add  x11, x11, #1
    cmp  x11, #6
    b.lo 41b
    str  x10, [x19, #ST_OUR_MAC48]

    // Derive RFC 4291 EUI-64 IPv6 link-local address fe80::(mac0^2)mac1:mac2ff:fe_mac3:mac4_mac5!
    add  x13, x19, #ST_OUR_MAC_BYTES
    add  x14, x19, #ST_OUR_IPV6_LL
    stp  xzr, xzr, [x14, #0]
    mov  w9, #0xfe
    strb w9, [x14, #0]
    mov  w9, #0x80
    strb w9, [x14, #1]
    ldrb w9, [x13, #0]
    eor  w9, w9, #0x02
    strb w9, [x14, #8]
    ldrb w9, [x13, #1]
    strb w9, [x14, #9]
    ldrb w9, [x13, #2]
    strb w9, [x14, #10]
    mov  w9, #0xff
    strb w9, [x14, #11]
    mov  w9, #0xfe
    strb w9, [x14, #12]
    ldrb w9, [x13, #3]
    strb w9, [x14, #13]
    ldrb w9, [x13, #4]
    strb w9, [x14, #14]
    ldrb w9, [x13, #5]
    strb w9, [x14, #15]

    ldr  x9, [x19, #ST_ENA_MEM]
    cbz  x9, 5f
    tbz  w24, #4, 5f
    add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    mov  w9, #8
    strb w9, [x0, #2]
    mov  w9, #1
    strb w9, [x0, #16]
    mov  w9, #4
    strb w9, [x0, #17]
    bl   ena_admin_cmd
    cbnz x0, 5f
    add  x1, sp, #112
    ldr  w9, [x1, #8]
    cbz  w9, 5f
    ldrh w10, [x1, #16]
    tbz  w10, #0, 5f
    ldrh w11, [x1, #20]
    tbz  w11, #0, 5f
    ldrh w12, [x1, #24]
    tbz  w12, #1, 5f
    ldrh w13, [x1, #28]
    neg  w14, w13
    and  w25, w13, w14
    cbz  w25, 5f
    ldrh w15, [x1, #36]

    add  x0, sp, #48
    add  x1, sp, #112
    str  w15, [sp, #40]
    bl   zero_128
    ldr  w15, [sp, #40]
    mov  w9, #9
    strb w9, [x0, #2]
    mov  w9, #4
    strb w9, [x0, #17]
    mov  w9, #1
    strh w9, [x0, #30]
    strh w9, [x0, #34]
    mov  w9, #2
    strh w9, [x0, #38]
    strh w25, [x0, #42]
    and  w15, w15, #3
    strh w15, [x0, #48]
    bl   ena_admin_cmd
    cbnz x0, 5f
    mov  w9, #1
    str  w9, [x19, #ST_ENA_USE_LLQ]

5:  add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    mov  w9, #3
    strb w9, [x0, #2]
    mov  w9, #2
    strb w9, [x0, #5]
    mov  w9, #ENA_Q_DEPTH
    strh w9, [x0, #6]
    mov  w9, #-1
    str  w9, [x0, #8]
    add  x10, x23, #ENA_TX_CQ_OFF
    str  w10, [x0, #12]
    lsr  x11, x10, #32
    strh w11, [x0, #16]
    bl   ena_admin_cmd
    cbnz x0, 8f
    add  x1, sp, #112
    ldrh w24, [x1, #8]

    add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    mov  w9, #1
    strb w9, [x0, #2]
    mov  w9, #0x20
    strb w9, [x0, #4]
    ldr  w10, [x19, #ST_ENA_USE_LLQ]
    mov  w9, #0x0101
    mov  w11, #0x0103
    cmp  w10, #1
    csel w9, w11, w9, eq
    strh w9, [x0, #6]
    strh w24, [x0, #8]
    mov  w9, #ENA_Q_DEPTH
    strh w9, [x0, #10]
    cbnz w10, 61f
    add  x12, x23, #ENA_TX_SQ_OFF
    str  w12, [x0, #12]
    lsr  x13, x12, #32
    strh w13, [x0, #16]
61: bl   ena_admin_cmd
    cbnz x0, 8f
    add  x1, sp, #112
    ldr  w9, [x1, #12]
    str  w9, [x19, #ST_ENA_TX_DB]
    ldr  w9, [x1, #16]
    str  w9, [x19, #ST_ENA_TX_LLQ_OFF]

    add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    mov  w9, #3
    strb w9, [x0, #2]
    mov  w9, #4
    strb w9, [x0, #5]
    mov  w9, #ENA_Q_DEPTH
    strh w9, [x0, #6]
    mov  w9, #-1
    str  w9, [x0, #8]
    add  x10, x23, #ENA_RX_CQ_OFF
    str  w10, [x0, #12]
    lsr  x11, x10, #32
    strh w11, [x0, #16]
    bl   ena_admin_cmd
    cbnz x0, 8f
    add  x1, sp, #112
    ldrh w24, [x1, #8]

    add  x0, sp, #48
    add  x1, sp, #112
    bl   zero_128
    mov  w9, #1
    strb w9, [x0, #2]
    mov  w9, #0x40
    strb w9, [x0, #4]
    mov  w9, #0x0101
    strh w9, [x0, #6]
    strh w24, [x0, #8]
    mov  w9, #ENA_Q_DEPTH
    strh w9, [x0, #10]
    add  x10, x23, #ENA_RX_SQ_OFF
    str  w10, [x0, #12]
    lsr  x11, x10, #32
    strh w11, [x0, #16]
    bl   ena_admin_cmd
    cbnz x0, 8f
    add  x1, sp, #112
    ldr  w9, [x1, #12]
    str  w9, [x19, #ST_ENA_RX_DB]

    bl   ena_refill_rx
    mov  x0, #1
    b    9f

8:  mov  x0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #176
    ret

zero_128:
    stp  xzr, xzr, [x0, #0]
    stp  xzr, xzr, [x0, #16]
    stp  xzr, xzr, [x0, #32]
    stp  xzr, xzr, [x0, #48]
    stp  xzr, xzr, [x1, #0]
    stp  xzr, xzr, [x1, #16]
    stp  xzr, xzr, [x1, #32]
    stp  xzr, xzr, [x1, #48]
    ret

ena_reap_tx:
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_ENA_OFF
    add  x10, x10, x9
    ldr  w11, [x19, #ST_ENA_TX_CONS]
    ldr  w12, [x19, #ST_ENA_TX_PROD]
    ldr  w13, [x19, #ST_ENA_TX_CPHASE]
1:  cmp  w11, w12
    b.eq 2f
    and  w14, w11, #(ENA_Q_DEPTH - 1)
    add  x15, x10, #ENA_TX_CQ_OFF
    add  x15, x15, x14, lsl #3
    dsb  sy
    ldrb w16, [x15, #3]
    and  w16, w16, #1
    cmp  w16, w13
    b.ne 2f
    add  w11, w11, #1
    tst  w11, #(ENA_Q_DEPTH - 1)
    b.ne 1b
    eor  w13, w13, #1
    b    1b
2:  str  w11, [x19, #ST_ENA_TX_CONS]
    str  w13, [x19, #ST_ENA_TX_CPHASE]
    ret

ena_tx_frame:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x24, x0
    mov  w25, w1
    cmp  w25, #60
    b.hs 1f
    mov  w25, #60
1:
    bl   ena_reap_tx
    ldr  x22, [x19, #ST_ENA_REGS]
    cbz  x22, 8f
    ldr  x23, [x19, #ST_WS_BASE]
    mov  x9, #WS_ENA_OFF
    add  x23, x23, x9

    ldr  w9, [x19, #ST_ENA_TX_PROD]
    ldr  w10, [x19, #ST_ENA_TX_CONS]
    sub  w11, w9, w10
    cmp  w11, #(ENA_Q_DEPTH - 2)
    b.hs 8f

    and  w11, w9, #15
    add  x12, x23, #ENA_TX_BUFS_OFF
    add  x12, x12, x11, lsl #11
    stp  xzr, xzr, [x12, #0]
    stp  xzr, xzr, [x12, #16]
    stp  xzr, xzr, [x12, #32]
    stp  xzr, xzr, [x12, #48]
    mov  w13, #0
2:  cmp  w13, w25
    b.hs 3f
    ldrb w14, [x24, x13]
    strb w14, [x12, x13]
    add  w13, w13, #1
    b    2b
3:
    ldr  w13, [x19, #ST_ENA_TX_PHASE]
    and  w14, w9, #(ENA_Q_DEPTH - 1)
    ldr  w15, [x19, #ST_ENA_USE_LLQ]
    cbnz w15, 5f

    add  x16, x23, #ENA_TX_SQ_OFF
    add  x16, x16, x14, lsl #4
    stp  xzr, xzr, [x16, #0]
    lsl  w17, w14, #22
    str  w17, [x16, #4]
    str  w12, [x16, #8]
    lsr  x17, x12, #32
    and  w17, w17, #0xffff
    str  w17, [x16, #12]
    dsb  sy
    movz w17, #0
    movk w17, #0x1c00, lsl #16
    orr  w17, w17, w13, lsl #24
    orr  w17, w17, w25
    str  w17, [x16, #0]
    dsb  sy
    b    6f

5:  mov  x17, #ENA_LLQ_BOUNCE
    add  x16, x23, x17
    mov  x17, #0
51: str  xzr, [x16, x17]
    add  x17, x17, #8
    cmp  x17, #128
    b.lo 51b

    mov  w17, #96
    cmp  w25, w17
    csel w17, w25, w17, lo
    add  x0, x16, #32
    mov  w1, #0
52: cmp  w1, w17
    b.hs 53f
    ldrb w2, [x12, x1]
    strb w2, [x0, x1]
    add  w1, w1, #1
    b    52b
53: movz w0, #0
    movk w0, #0x0480, lsl #16
    orr  w0, w0, w13, lsl #24
    str  w0, [x16, #0]

    sub  w1, w25, w17
    add  x2, x12, x17
    lsl  w3, w14, #22
    str  w3, [x16, #20]
    str  w2, [x16, #24]
    lsr  x3, x2, #32
    and  w3, w3, #0xffff
    orr  w3, w3, w17, lsl #24
    str  w3, [x16, #28]
    movz w0, #0
    movk w0, #0x1800, lsl #16
    orr  w0, w0, w13, lsl #24
    orr  w0, w0, w1
    str  w0, [x16, #16]
    dsb  sy

    ldr  x0, [x19, #ST_ENA_MEM]
    ldr  w1, [x19, #ST_ENA_TX_LLQ_OFF]
    add  x0, x0, x1
    add  x0, x0, x14, lsl #7
    mov  x1, #0
54: ldr  x2, [x16, x1]
    str  x2, [x0, x1]
    add  x1, x1, #8
    cmp  x1, #128
    b.lo 54b
    dsb  sy

6:  add  w9, w9, #1
    str  w9, [x19, #ST_ENA_TX_PROD]
    tst  w9, #(ENA_Q_DEPTH - 1)
    b.ne 7f
    eor  w13, w13, #1
    str  w13, [x19, #ST_ENA_TX_PHASE]
7:  ldr  w15, [x19, #ST_ENA_TX_DB]
    str  w9, [x22, x15]
    dsb  sy
    ldr  x9, [x19, #ST_TX_PKTS]
    add  x9, x9, #1
    str  x9, [x19, #ST_TX_PKTS]
    mov  x0, #0
    b    9f
8:  mov  x0, #-1
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

ena_poll_rx:
    ldr  x9, [x19, #ST_ENA_REGS]
    cbz  x9, 8f
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x11, #WS_ENA_OFF
    add  x10, x10, x11
    ldr  w11, [x19, #ST_ENA_RX_CONS]
    ldr  w12, [x19, #ST_ENA_RX_PROD]
    cmp  w11, w12
    b.eq 8f
    ldr  w13, [x19, #ST_ENA_RX_CPHASE]
    and  w14, w11, #(ENA_Q_DEPTH - 1)
    add  x15, x10, #ENA_RX_CQ_OFF
    add  x15, x15, x14, lsl #4
    dsb  sy
    ldr  w16, [x15, #0]
    ubfx w17, w16, #24, #1
    cmp  w17, w13
    b.ne 8f

    ldrh w1, [x15, #4]
    ldrh w16, [x15, #6]
    ldrb w17, [x15, #14]
    and  w16, w16, #(ENA_Q_DEPTH - 1)

    add  w11, w11, #1
    str  w11, [x19, #ST_ENA_RX_CONS]
    tst  w11, #(ENA_Q_DEPTH - 1)
    b.ne 1f
    eor  w13, w13, #1
    str  w13, [x19, #ST_ENA_RX_CPHASE]
1:  add  x0, x10, #ENA_RX_BUFS_OFF
    add  x0, x0, x16, lsl #11
    add  x0, x0, x17
    ldr  x9, [x19, #ST_RX_PKTS]
    add  x9, x9, #1
    str  x9, [x19, #ST_RX_PKTS]
    ret
8:  mov  x0, #0
    mov  w1, #0
    ret
