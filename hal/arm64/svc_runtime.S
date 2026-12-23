// Dynamic services: route table, deployment and execution (/api/*).

svc_find_route:
    mov  w9, #0
1:  mov  x10, #COW_SVC_STRIDE
    mul  x11, x9, x10
    mov  x10, #COW_SVC_OFF
    add  x11, x11, x10
    add  x11, x0, x11
    ldr  w12, [x11, #0]
    cbz  w12, 4f
    ldr  w13, [x11, #0x14]
    cmp  w13, w2
    b.ne 4f
    add  x14, x11, #0x20
    mov  w15, #0
2:  cmp  w15, w2
    b.hs 3f
    ldrb w16, [x14, w15, uxtw]
    ldrb w17, [x1, w15, uxtw]
    cmp  w16, w17
    b.ne 4f
    add  w15, w15, #1
    b    2b
3:  mov  x0, x11
    mov  w1, w9
    ret
4:  add  w9, w9, #1
    cmp  w9, #COW_SVC_MAX
    b.lo 1b
    mov  x0, #0
    mov  w1, #0
    ret

.equ SVC_CODE_MAX,          2048

// SHA-256 of what one operation runs: the handler code in the EL0 pages up to and including its only RET, followed by the
// operation number as u32. w0 = handler_op, x1 = out32 -> x0 = 1, or 0 when no handler code was admitted at boot.
svc_handler_digest:
    sub  sp, sp, #(32 + SVC_CODE_MAX)
    stp  x29, x30, [sp, #0]
    mov  x2, x1
    ldr  x9, [x19, #CPU_EL0_HANDLER]
    cbz  x9, 8f
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x11, WS_EL0_CODE_OFF
    add  x9, x9, x10
    add  x9, x9, x11
    add  x12, sp, #16
    mov  x13, #0
    movz w14, #0x03c0           // ret
    movk w14, #0xd65f, lsl #16
1:  cmp  x13, #(SVC_CODE_MAX - 4)
    b.hs 8f
    ldtr w15, [x9]              // as EL0 reads it, so PAN may be on
    add  x9, x9, #4
    str  w15, [x12, x13]
    add  x13, x13, #4
    cmp  w15, w14
    b.ne 1b
    str  w0, [x12, x13]
    add  x1, x13, #4
    mov  x0, x12
    bl   crypto_sha256
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x29, x30, [sp, #0]
    add  sp, sp, #(32 + SVC_CODE_MAX)
    ret

// x0 = 1 when the 32 bytes at x1 are the digest of handler w0 on this machine.
svc_handler_is:
    stp  x29, x30, [sp, #-64]!
    str  x22, [sp, #16]
    mov  x22, x1
    add  x1, sp, #32
    bl   svc_handler_digest
    cbz  x0, 9f
    add  x0, sp, #32
    mov  x1, x22
    bl   crypto_eq32
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Entry for the route x1 (w2 bytes) in the volume x0, or a free one: x0 = entry, 0 = the table is full.
svc_slot_for:
    stp  x29, x30, [sp, #-32]!
    str  x0, [sp, #16]
    bl   svc_find_route
    cbnz x0, 9f
    ldr  x9, [sp, #16]
    mov  x10, #COW_SVC_OFF
    add  x0, x9, x10
    mov  w11, #COW_SVC_MAX
1:  ldr  w12, [x0]
    cbz  w12, 9f
    add  x0, x0, #COW_SVC_STRIDE
    subs w11, w11, #1
    b.ne 1b
    mov  x0, #0
9:  ldp  x29, x30, [sp], #32
    ret

// Deploy a built-in handler under a route, in Staged and Live. The caller has already passed every authorization row.
// x0 = route, w1 = its length, w2 = handler_op, x3 = kv key, w4 = its length, w5 = SVC_FLAGS, x6 = module digest (32 bytes)
// w0 = 200, 400 malformed, 422 the digest is not that of the handler in this image, 507 table full. Not 200: nothing changed.
svc_deploy_module:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0
    mov  w23, w1
    mov  w24, w2
    mov  x25, x3
    mov  w26, w4
    mov  w27, w5
    str  x6, [sp, #64]

    uxtw x0, w24
    uxtw x1, w23
    uxtw x2, w26
    uxtw x3, w27
    invoke svc_entry_admit
    cbz  x0, 1f
    mov  x0, x22                // "/api/" and a path the router can match
    mov  w1, #5
    addr x2, str_prefix_api
    mov  w3, #5
    bl   find_substr
    cbz  x0, 1f
    add  x0, x22, #4
    sub  w1, w23, #4
    bl   validate_site_path
1:  str  w0, [sp, #72]
    mov  w0, w24
    ldr  x1, [sp, #64]
    bl   svc_handler_is
    mov  x2, x0
    ldr  w0, [sp, #72]
    cmp  w0, #0
    cset w0, ne
    mov  x1, #1
    mov  x3, #0
    invoke app_admit_module
    cmp  w0, #200
    b.ne 99f

    // Both volumes need a slot before either is written
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_STAGE_COW_OFF
    add  x0, x9, x10
    mov  x1, x22
    mov  w2, w23
    bl   svc_slot_for
    str  x0, [sp, #80]
    cbz  x0, 70f
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x0, x9, x10
    mov  x1, x22
    mov  w2, w23
    bl   svc_slot_for
    str  x0, [sp, #88]
    cbz  x0, 70f

    str  wzr, [sp, #96]         // 0 = Staged, 1 = Live
2:  ldr  w9, [sp, #96]
    add  x10, sp, #80
    ldr  x0, [x10, w9, uxtw #3]
    str  x0, [sp, #104]
    mov  x1, #COW_SVC_STRIDE
    bl   mem_zero_bytes
    ldr  x12, [sp, #104]
    mov  w9, #1
    stp  w9, w24, [x12, #0x00]  // active, handler_op
    stp  w23, w26, [x12, #0x14] // route_len, kv_key_len
    str  w27, [x12, #SVC_FLAGS]
    ldr  x9, [sp, #64]
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [x12, #SVC_CODE_SHA256]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [x12, #(SVC_CODE_SHA256 + 16)]
    add  x0, x12, #0x20
    mov  x1, x22
    uxtw x2, w23
    bl   mem_copy_bytes
    ldr  x12, [sp, #104]
    add  x0, x12, #0x60
    mov  x1, x25
    uxtw x2, w26
    cbz  x2, 3f
    bl   mem_copy_bytes
3:  ldr  w9, [sp, #96]
    add  w9, w9, #1
    str  w9, [sp, #96]
    cmp  w9, #2
    b.lo 2b

    ldr  x9, [x19, #ST_WS_BASE] // recount the active services
    mov  x10, #(WS_LIVE_COW_OFF)
    add  x9, x9, x10
    mov  x10, #COW_SVC_OFF
    add  x9, x9, x10
    mov  w10, #COW_SVC_MAX
    mov  w11, #0
4:  ldr  w12, [x9]
    add  x9, x9, #COW_SVC_STRIDE
    cmp  w12, #0
    cinc w11, w11, ne
    subs w10, w10, #1
    b.ne 4b
    str  w11, [x19, #ST_SVC_COUNT]
    mov  x9, #1
    bfi  x21, x9, #56, #1
    mov  w0, #(1 << 5)          // /srv
    bl   svc_note_change
    mov  w0, #200
    b    99f
70: mov  w0, #507
99: ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

// Run a live service entry for a caller who has passed its gate. x0 = entry, x1 = parameter, w2 = 1 for the fault probe.
// Everything the owner granted is checked again here: the entry is well-formed, and the handler code is still the code that
// was admitted. The service reads its key only with KV_READ and writes it only with KV_WRITE.
// w0 = 200: x1 = result, w2 = version written (0 = none). Otherwise w0 = status and x1 = text, or 0 for an isolated fault.
svc_run:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    mov  x23, x0
    mov  x24, x1
    mov  w25, w2

    ldr  w0, [x23, #0x04]
    ldr  w1, [x23, #0x14]
    ldr  w2, [x23, #0x18]
    ldr  w3, [x23, #SVC_FLAGS]
    invoke svc_entry_admit
    mov  x22, x0
    ldr  w0, [x23, #0x04]
    add  x1, x23, #SVC_CODE_SHA256
    bl   svc_handler_is
    mov  x2, x0
    mov  x0, x22
    mov  x1, #1
    mov  x3, #0
    invoke app_admit_module
    cmp  w0, #200
    b.ne 80f

    mov  x2, #0                 // value of the bound key
    ldr  w9, [x23, #SVC_FLAGS]
    tst  w9, #SVC_F_KV_READ
    b.eq 1f
    ldr  x22, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x22, x22, x9
    mov  x0, x22
    add  x1, x23, #0x60
    ldr  w2, [x23, #0x18]
    bl   kv_find_entry
    mov  x2, #0
    cbz  x0, 1f
    ldp  w9, w10, [x0, #0x08]   // offset, length
    mov  x11, #COW_DATA_OFF
    add  x11, x22, x11
    add  x0, x11, w9, uxtw
    add  x1, x0, w10, uxtw
    bl   parse_u64_dec
    mov  x2, x0
1:  ldr  w0, [x23, #0x04]
    mov  x1, x24
    mov  w3, w25
    bl   el0_run_handler
    mov  x26, x0
    cmp  x1, #3
    b.eq 83f
    cbnz x1, 81f

    mov  w22, #0                // version written
    ldr  w9, [x23, #SVC_FLAGS]
    tst  w9, #SVC_F_KV_WRITE
    b.eq 2f
    ldr  w0, [x23, #0x04]
    invoke app_op_persists
    cbz  x0, 2f
    add  x0, sp, #64            // at most 20 digits
    mov  x1, x26
    bl   buf_put_u64
    add  x2, sp, #64
    sub  w3, w0, w2
    add  x0, x23, #0x60
    ldr  w1, [x23, #0x18]
    mov  w4, #0
    mov  w5, #0
    bl   kv_put_tx
    mov  w22, w1
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 85f
    mov  w0, #SVP_DIRTY_SVC
    bl   svc_note_change
2:  ldr  x9, [x23, #0x08]
    add  x9, x9, #1
    str  x9, [x23, #0x08]
    mov  w0, #200
    mov  x1, x26
    mov  w2, w22
    b    99f

80: mov  w0, #422
    addr x1, str_err_module
    b    99f
81: ldr  w9, [x23, #0x10]       // it faulted, or used up its instructions
    add  w9, w9, #1
    str  w9, [x23, #0x10]
    mov  w0, #500
    cmp  x1, #2
    mov  x1, #0
    b.ne 99f
    addr x1, str_err_fuel
    b    99f
83: mov  w0, #503
    addr x1, str_svc_noguard
    b    99f
85: mov  w0, #507
    addr x1, str_err_kv_write
99: ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    ret

// Call the service of a route as the current caller. x0 = route, w1 = its length, x2 = parameter, w3 = 1 for the fault
// probe. Result as svc_run; w0 = 404 with x1 = 0 when nothing is deployed there.
svc_call:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x23, x2
    mov  w24, w3
    mov  w2, w1
    mov  x1, x0
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    bl   svc_find_route
    mov  x22, x0
    mov  w0, #404
    mov  x1, #0
    cbz  x22, 9f
    ldr  w0, [x22, #SVC_FLAGS]
    invoke svc_call_op
    bl   authz_op
    cmp  w0, #200
    b.ne 8f
    cbz  w24, 1f                // the probe faults on purpose and writes counters: a diagnostic, not for visitors
    mov  w0, #23
    bl   authz_op
    cmp  w0, #200
    b.ne 8f
1:  mov  x0, x22
    mov  x1, x23
    mov  w2, w24
    bl   svc_run
    b    9f
8:  bl   authz_err_text
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Deliver a message to the service at /srv/<port>. w0 = port, x1 = parameter. Result as svc_run.
// The service must have been deployed with `plumb`, and may only do to its key what the sender may do.
svc_plumb:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  w22, w0
    mov  x23, x1
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x9, x9, x10
    mov  x10, #COW_SVC_OFF
    add  x9, x9, x10
    mov  x24, x9
    mov  w0, #0                 // ports with a service
    mov  w11, #0
    mov  w12, #1
1:  ldr  w13, [x9]
    add  x9, x9, #COW_SVC_STRIDE
    lsl  w14, w12, w11
    cmp  w13, #0
    csel w14, wzr, w14, eq
    orr  w0, w0, w14
    add  w11, w11, #1
    cmp  w11, #COW_SVC_MAX
    b.lo 1b
    uxtw x1, w22
    mov  x2, #0
    cmp  w22, #COW_SVC_MAX
    b.hs 2f
    mov  w9, #COW_SVC_STRIDE
    umaddl x24, w22, w9, x24
    ldr  w9, [x24, #SVC_FLAGS]
    ubfx x2, x9, #1, #1
2:  mov  x3, #0
    invoke plumb_route_decide
    cmp  w0, #200
    b.ne 7f

    mov  x22, #0                // bit 0: the sender may read /kv, bit 1: it may write there
    ldr  w9, [x24, #SVC_FLAGS]
    tst  w9, #SVC_F_KV_READ
    b.eq 3f
    mov  w0, #15
    bl   authz_op
    cmp  w0, #200
    cset w22, eq
3:  ldr  w9, [x24, #SVC_FLAGS]
    tst  w9, #SVC_F_KV_WRITE
    b.eq 4f
    mov  w0, #16
    bl   authz_op
    cmp  w0, #200
    cset w9, eq
    orr  w22, w22, w9, lsl #1
4:  ldr  w0, [x24, #SVC_FLAGS]
    ubfx x1, x22, #0, #1
    ubfx x2, x22, #1, #1
    invoke plumb_sender_covers
    cbz  x0, 6f
    mov  x0, x24
    mov  x1, x23
    mov  w2, #0
    bl   svc_run
    b    9f
6:  mov  w0, #403
    addr x1, str_err_plumb_rights
    b    9f
7:  addr x1, str_err_not_found
    cmp  w0, #403
    b.ne 9f
    addr x1, str_err_no_plumb
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret
