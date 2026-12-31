// TLS 1.3 server for :443 (RFC 8446): TLS_CHACHA20_POLY1305_SHA256, X25519, ecdsa_secp256r1_sha256, http/1.1.
//
// What is allowed when, and which alert answers what is not, is decided in crypto/tls13.bfc; this file parses,
// computes and builds. Every step returns w0 = 0 to go on, 256 + n for the fatal alert n, or TLS_CLOSE.
//
// Inside this file three registers keep one meaning, from tls13_on_tcp_data down:
//   x26 = session (TLSS_*), x25 = the caller's wire output buffer, w27 = bytes already in it
// Records are opened in place in TLSS_ENC_BUF and sealed in place in the output buffer, so no plaintext passes through
// memory shared with anything else.

.equ TLS_CLOSE,             512             // end the session without an alert
.equ TLSF_TX,               1               // sending keys exist, alerts are protected
.equ TLSF_EARLY,            2               // early_data was offered and nothing has been opened yet
.equ TLSF_EOF,              4               // the client sent close_notify
.equ TLSF_DEAD,             8               // the sending counter is exhausted: send nothing more
// tls13_hello_decide's bitmap
.equ CH_TLS13,              1
.equ CH_SUITE,              2
.equ CH_GROUPS,             4
.equ CH_SIGALGS,            8
.equ CH_KEYSHARE,           16
.equ CH_X25519,             32
.equ CH_ECDSA,              64
.equ CH_SHARE,              128
.equ CH_ALPN,               256
.equ CH_ALPN_H1,            512
.equ CH_RETRY,              1024
.equ CH_PSK,                2048
.equ CH_PSK_MODES,          4096
.equ CH_EARLY,              8192
.equ CH_MAX_EXT,            64

// 32 KiB session context of TCP slot w0 (0..15) -> x0
tls13_slot_ptr:
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TLS_SESS_OFF
    add  x9, x9, x10
    and  x10, x0, #15
    add  x0, x9, x10, lsl #15   // slot * 32768
    ret

// New connection on slot w0 (SYN on :443): forget the last one
tls13_session_reset:
    stp  x29, x30, [sp, #-16]!
    bl   tls13_slot_ptr
    mov  x1, #TLSS_HS_BUF
    bl   mem_zero_bytes
    ldp  x29, x30, [sp], #16
    ret

// Per-record nonce (RFC 8446 Section 5.3): x0 = iv12, x1 = sequence number, x2 = nonce12 out
tls13_make_nonce:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x2
    ldr  w9, [x0, #0]
    str  w9, [x22, #0]
    ldur x0, [x0, #4]
    rev  x1, x1                 // network big-endian 64-bit sequence number!
    invoke tls13_nonce_lo
    stur x0, [x22, #4]
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// --- Key schedule ---
// HKDF-Expand-Label with a 32-byte result: x0 = secret, x1 = label, w2 = label length, x3 = 32-byte context or 0, x6 = out
tls_expand32:
    mov  w4, #32
    cmp  x3, #0
    csel w4, wzr, w4, eq
    mov  w5, #32
    b    crypto_hkdf_expand_label

// Traffic key and IV of the secret at x0 -> x1 (key at +0, IV at +32)
tls_traffic_keys:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  x23, x1
    addr x1, str_tls_key
    mov  w2, #3
    mov  x3, #0
    mov  x6, x23
    bl   tls_expand32
    mov  x0, x22
    addr x1, str_tls_iv
    mov  w2, #2
    mov  x3, #0
    mov  w4, #0
    mov  w5, #12
    add  x6, x23, #32
    bl   crypto_hkdf_expand_label
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Next generation of an application traffic secret, its keys, and sequence number 0:
// x0 = secret (replaced), x1 = key block, x2 = counter
tls_rotate:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    addr x1, str_tls_upd
    mov  w2, #11
    mov  x3, #0
    mov  x6, x0
    bl   tls_expand32
    mov  x0, x22
    mov  x1, x23
    bl   tls_traffic_keys
    str  xzr, [x24]
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Transcript-Hash of the messages so far -> x0 (32 bytes); the running context goes on
tls_transcript_hash:
    sub  sp, sp, #144
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x22, x0
    add  x0, sp, #32
    add  x1, x26, #TLSS_TRANSCRIPT
    mov  x2, #SHA256_CTX
    bl   mem_copy_bytes
    add  x0, sp, #32
    mov  x1, x22
    bl   sha256_final
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #144
    ret

// --- Sending ---
// Seal the w0 bytes of content type w1 that already lie at x25 + w27 + 5, and account for them in w27.
tls_emit:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  w0, [sp, #32]
    add  x22, x25, w27, uxtw    // record
    add  x23, x22, #5           // its text
    strb w1, [x23, w0, uxtw]
    ldr  x0, [x26, #TLSS_SRV_SEQ]
    invoke tls13_seq_gate
    cmp  x0, #2
    b.eq 8f
    mov  w9, #23
    strb w9, [x22, #0]
    mov  w9, #3
    strb w9, [x22, #1]
    strb w9, [x22, #2]
    add  x0, x22, #3
    ldr  w1, [sp, #32]
    add  w1, w1, #17
    bl   write_be16

    add  x0, x26, #TLSS_TX_IV
    ldr  x1, [x26, #TLSS_SRV_SEQ]
    add  x9, x1, #1
    str  x9, [x26, #TLSS_SRV_SEQ]
    add  x2, sp, #40
    bl   tls13_make_nonce
    add  x0, x26, #TLSS_TX_KEY
    add  x1, sp, #40
    mov  x2, x22
    mov  x3, #5
    mov  x4, x23
    ldr  w5, [sp, #32]
    add  w5, w5, #1
    mov  x6, x23
    bl   crypto_aead_seal
    add  w27, w27, w0
    add  w27, w27, #5
    ldr  x9, [x19, #ST_TLS_RECORDS_TX]
    add  x9, x9, #1
    str  x9, [x19, #ST_TLS_RECORDS_TX]
    b    9f
8:  // No nonce is left: this session never sends again
    ldr  w9, [x26, #TLSS_FLAGS]
    orr  w9, w9, #TLSF_DEAD
    str  w9, [x26, #TLSS_FLAGS]
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// Handshake message of w0 bytes at x25 + w27 + 5: hash it, then seal it
tls_emit_handshake:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  w22, w0
    uxtw x2, w0
    add  x1, x25, w27, uxtw
    add  x1, x1, #5
    add  x0, x26, #TLSS_TRANSCRIPT
    bl   sha256_update
    mov  w0, w22
    mov  w1, #22
    bl   tls_emit
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Our KeyUpdate(update_not_requested), then new sending keys
tls_emit_key_update:
    stp  x29, x30, [sp, #-16]!
    add  x9, x25, w27, uxtw
    mov  w10, #24
    strb w10, [x9, #5]
    strb wzr, [x9, #6]
    strb wzr, [x9, #7]
    mov  w10, #1
    strb w10, [x9, #8]
    strb wzr, [x9, #9]
    mov  w0, #5
    mov  w1, #22
    bl   tls_emit
    add  x0, x26, #TLSS_S_AP_TRAFFIC
    add  x1, x26, #TLSS_TX_KEY
    ldr  w9, [x26, #TLSS_FLAGS]
    tbnz w9, #3, 1f             // TLSF_DEAD: the counter stays where it is
    add  x2, x26, #TLSS_SRV_SEQ
    bl   tls_rotate
1:  ldp  x29, x30, [sp], #16
    ret

// Before a record on an established session: change keys when the counter asks for it
tls_tx_ready:
    stp  x29, x30, [sp, #-16]!
    ldr  x0, [x26, #TLSS_SRV_SEQ]
    invoke tls13_seq_gate
    cmp  x0, #1
    b.ne 1f
    ldr  w9, [x26, #TLSS_STATE]
    cmp  w9, #2
    b.ne 1f
    bl   tls_emit_key_update
1:  ldp  x29, x30, [sp], #16
    ret

// Alert w0 = description (0 close_notify is a warning, everything else fatal), protected once sending keys exist
tls_emit_alert:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  w22, w0
    ldr  w9, [x26, #TLSS_FLAGS]
    tbz  w9, #0, 1f
    bl   tls_tx_ready
1:  add  x9, x25, w27, uxtw
    cmp  w22, #0
    mov  w10, #1
    cinc w10, w10, ne
    strb w10, [x9, #5]
    strb w22, [x9, #6]
    ldr  w10, [x26, #TLSS_FLAGS]
    tbz  w10, #0, 2f
    mov  w0, #2
    mov  w1, #21
    bl   tls_emit
    b    9f
2:  mov  w10, #21
    strb w10, [x9, #0]
    mov  w10, #3
    strb w10, [x9, #1]
    strb w10, [x9, #2]
    strb wzr, [x9, #3]
    mov  w10, #2
    strb w10, [x9, #4]
    add  w27, w27, #7
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// --- Receiving ---
// w0 = state | early_data_offered << 8, the form tls13_record_decide takes
tls_state_arg:
    ldr  w0, [x26, #TLSS_STATE]
    ldr  w9, [x26, #TLSS_FLAGS]
    ubfx w9, w9, #1, #1
    orr  w0, w0, w9, lsl #8
    ret

// One more record that moved nothing forward
tls_idle:
    ldr  w0, [x26, #TLSS_IDLE]
    add  w0, w0, #1
    str  w0, [x26, #TLSS_IDLE]
    b    tls_idle_gate
tls_idle_gate:
    stp  x29, x30, [sp, #-16]!
    invoke tls13_idle_gate
    ldp  x29, x30, [sp], #16
    ret

// Skip a record of w0 bytes as refused early data if the budget allows; otherwise the alert w1
tls_skip_early:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  w22, w0
    mov  w23, w1
    mov  w2, w0
    ldr  w1, [x26, #TLSS_SKIPPED]
    ldr  w0, [x26, #TLSS_FLAGS]
    ubfx w0, w0, #1, #1
    invoke tls13_early_skip
    cbz  x0, 1f
    ldr  w9, [x26, #TLSS_SKIPPED]
    add  w9, w9, w22
    str  w9, [x26, #TLSS_SKIPPED]
    mov  w23, #0
1:  mov  w0, w23
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Open the protected record in TLSS_ENC_BUF (w0 = length after the header) and act on what is inside
tls_open_record:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  w24, w0
    mov  x9, #TLSS_ENC_BUF
    add  x22, x26, x9
    ldr  x0, [x26, #TLSS_CLI_SEQ]
    invoke tls13_seq_gate
    cmp  x0, #2
    mov  w0, #(256 + 80)
    b.eq 9f

    add  x0, x26, #TLSS_RX_IV
    ldr  x1, [x26, #TLSS_CLI_SEQ]
    add  x2, sp, #48
    bl   tls13_make_nonce
    add  x0, x26, #TLSS_RX_KEY
    add  x1, sp, #48
    mov  x2, x22
    mov  x3, #5
    add  x4, x22, #5
    mov  x5, x24
    add  x6, x22, #5
    bl   crypto_aead_open
    cbnz x0, 1f
    mov  w0, w24                // not ours: early data we refused, or a forgery
    mov  w1, #(256 + 20)
    bl   tls_skip_early
    b    9f

1:  ldr  x9, [x26, #TLSS_CLI_SEQ]
    add  x9, x9, #1
    str  x9, [x26, #TLSS_CLI_SEQ]
    ldr  x9, [x19, #ST_TLS_RECORDS_RX]
    add  x9, x9, #1
    str  x9, [x19, #ST_TLS_RECORDS_RX]
    ldr  w9, [x26, #TLSS_FLAGS]
    bic  w9, w9, #TLSF_EARLY
    str  w9, [x26, #TLSS_FLAGS]

    // TLSInnerPlaintext: content || type || zeros, at most 2^14 + 1 bytes
    sub  w24, w24, #16
    mov  w9, #16385
    cmp  w24, w9
    mov  w0, #(256 + 22)
    b.hi 9f
    add  x22, x22, #5
2:  cbz  w24, 3f
    sub  w24, w24, #1
    ldrb w23, [x22, w24, uxtw]
    cbz  w23, 2b
    b    4f
3:  mov  w0, #(256 + 10)        // nothing but zeros
    b    9f
4:  mov  w0, w23
    mov  w1, w24
    ldr  w2, [x26, #TLSS_STATE]
    ldr  w3, [x26, #TLSS_HS_LEN]
    invoke tls13_inner_decide
    cmp  w0, #2
    b.lo 5f
    b.eq 6f
    cmp  w0, #3
    b.ne 9f                     // alert

    // Application data
    cbz  w24, 7f
    str  wzr, [x26, #TLSS_IDLE]
    mov  x0, x22
    mov  w1, w24
    bl   tls_deliver
    b    9f
5:  mov  x0, x22
    mov  w1, w24
    bl   tls_handshake_bytes
    b    9f
6:  ldrb w0, [x22, #1]
    invoke tls13_alert_decide
    cmp  w0, #2
    b.eq 7f
    mov  w0, #TLS_CLOSE
    b.hi 9f
    ldr  w9, [x26, #TLSS_FLAGS]
    orr  w9, w9, #TLSF_EOF
    str  w9, [x26, #TLSS_FLAGS]
    mov  w0, #0
    b    9f
7:  bl   tls_idle
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// TCP slot table entry of this session -> x0, its 128 KiB request buffer -> x1
tls_tcp_slot:
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TLS_SESS_OFF
    add  x10, x9, x10
    sub  x10, x26, x10
    lsr  x10, x10, #15          // slot index
    mov  x0, #ST_TCP_TABLE
    add  x0, x19, x0
    add  x0, x0, x10, lsl #6
    mov  x1, #WS_TCP_RX_OFF
    add  x1, x9, x1
    add  x1, x1, x10, lsl #17
    ret

// Append w1 bytes of request text at x0 to the slot's request buffer. One that does not fit is marked over-long, as on :80.
tls_deliver:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    bl   tls_tcp_slot
    mov  x24, x0
    ldr  w9, [x24, #TCS_RX_LEN]
    add  w10, w9, w23
    mov  w11, #0x20000
    sub  w12, w11, #16
    sub  w11, w11, #15
    cmp  w10, w12
    b.hi 1f
    str  w10, [x24, #TCS_RX_LEN]
    strb wzr, [x1, w10, uxtw]
    add  x0, x1, w9, uxtw
    mov  x1, x22
    uxtw x2, w23
    bl   mem_copy_bytes
    b    2f
1:  str  w11, [x24, #TCS_RX_LEN]
2:  mov  w0, #0
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// w1 more handshake bytes at x0. A message is complete only at the end of a record: each one we accept is followed by
// a change of keys, which it may not share a record with.
tls_handshake_bytes:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    ldr  w9, [x26, #TLSS_HS_LEN]
    add  w22, w9, w1
    cmp  w22, #TLSS_HS_MAX
    b.hi 7f
    str  w22, [x26, #TLSS_HS_LEN]
    uxtw x2, w1
    mov  x1, x0
    add  x0, x26, #TLSS_HS_BUF
    add  x0, x0, w9, uxtw
    bl   mem_copy_bytes
    mov  w0, #0
    cmp  w22, #4
    b.lo 9f
    ldrb w0, [x26, #(TLSS_HS_BUF + 0)]
    ldrb w9, [x26, #(TLSS_HS_BUF + 1)]
    ldrb w10, [x26, #(TLSS_HS_BUF + 2)]
    ldrb w11, [x26, #(TLSS_HS_BUF + 3)]
    lsl  w9, w9, #16
    orr  w9, w9, w10, lsl #8
    orr  w1, w9, w11
    mov  w23, w1
    ldr  w2, [x26, #TLSS_STATE]
    invoke tls13_message_decide
    cmp  w0, #256
    b.hs 9f
    add  w23, w23, #4
    cmp  w22, w23
    b.lo 6f                     // more to come
    b.hi 8f                     // something follows it
    str  wzr, [x26, #TLSS_HS_LEN]
    cmp  w0, #2
    b.eq 2f
    b.hi 3f
    mov  w0, w23
    bl   tls_client_hello
    b    9f
2:  bl   tls_client_finished
    b    9f
3:  bl   tls_key_update
    b    9f
6:  mov  w0, #0
    b    9f
7:  mov  w0, #(256 + 47)
    b    9f
8:  mov  w0, #(256 + 10)
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Client Finished, complete in TLSS_HS_BUF
tls_client_finished:
    stp  x29, x30, [sp, #-16]!
    add  x0, x26, #(TLSS_HS_BUF + 4)
    add  x1, x26, #TLSS_CLI_FIN
    bl   crypto_eq32
    cbz  x0, 8f
    add  x0, x26, #TLSS_C_AP_TRAFFIC
    add  x1, x26, #TLSS_RX_KEY
    bl   tls_traffic_keys
    str  xzr, [x26, #TLSS_CLI_SEQ]
    str  wzr, [x26, #TLSS_IDLE]
    mov  w9, #2
    str  w9, [x26, #TLSS_STATE]
    ldr  x9, [x19, #ST_TLS_HANDSHAKES]
    add  x9, x9, #1
    str  x9, [x19, #ST_TLS_HANDSHAKES]
    mov  w0, #0
    b    9f
8:  mov  w0, #(256 + 51)        // decrypt_error
9:  ldp  x29, x30, [sp], #16
    ret

// KeyUpdate, complete in TLSS_HS_BUF
tls_key_update:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    ldrb w0, [x26, #(TLSS_HS_BUF + 4)]
    invoke tls13_key_update_decide
    mov  w22, w0
    cmp  w0, #256
    b.hs 9f
    add  x0, x26, #TLSS_C_AP_TRAFFIC
    add  x1, x26, #TLSS_RX_KEY
    add  x2, x26, #TLSS_CLI_SEQ
    bl   tls_rotate
    cbz  w22, 1f
    bl   tls_emit_key_update
1:  bl   tls_idle
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// --- ClientHello ---
// Vector with a one-byte or two-byte length at x0, limit x1. Returns w3 = 1, x0 = first byte, x1 = end; w3 = 0 if cut.
tls_vec8:
    mov  w3, #0
    cmp  x0, x1
    b.hs 2f
    ldrb w9, [x0], #1
    b    1f
tls_vec16:
    mov  w3, #0
    sub  x9, x1, x0
    cmp  x9, #2
    b.lt 2f
    ldrb w9, [x0], #1
    ldrb w10, [x0], #1
    orr  w9, w10, w9, lsl #8
1:  sub  x10, x1, x0
    cmp  x9, x10
    b.hi 2f
    add  x1, x0, x9
    mov  w3, #1
2:  ret

// Is the 16-bit value w2 in the list x0..x1? Returns w0 = 0 or 1; w3 = 0 unless the list is non-empty and whole.
tls_list16:
    mov  w9, #0
    mov  w3, #0
    sub  x10, x1, x0
    cbz  x10, 2f
    tbnz x10, #0, 2f
    mov  w3, #1
1:  ldrb w10, [x0], #1
    ldrb w11, [x0], #1
    orr  w10, w11, w10, lsl #8
    cmp  w10, w2
    cinc w9, w9, eq
    cmp  x0, x1
    b.lo 1b
2:  cmp  w9, #0
    cset w0, ne
    ret

// ClientHello of w0 bytes, header included, complete in TLSS_HS_BUF
tls_client_hello:
    sub  sp, sp, #256
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x28, [sp, #32]
    // [sp + 48] session id, [sp + 56] its length, [sp + 60] extensions seen, [sp + 64] client share,
    // [sp + 72] end of the current extension, [sp + 80 .. 207] types seen, [sp + 208] message length,
    // [sp + 212] current type
    str  w0, [sp, #208]
    add  x22, x26, #TLSS_HS_BUF
    add  x23, x22, w0, uxtw     // end
    str  wzr, [sp, #60]
    str  xzr, [sp, #64]
    ldr  w9, [x26, #TLSS_STATE]
    mov  w28, #0                // tls13_hello_decide's bitmap
    mov  w10, #CH_RETRY
    cmp  w9, #4
    csel w28, w10, w28, eq

    // legacy_version (never used for anything), random
    sub  x9, x23, x22
    cmp  x9, #(4 + 2 + 32)
    b.lo 80f
    add  x0, x22, #(4 + 2 + 32)
    mov  x1, x23                // legacy_session_id
    bl   tls_vec8
    cbz  w3, 80f
    sub  x9, x1, x0
    cmp  x9, #32
    b.hi 80f
    str  x0, [sp, #48]
    str  w9, [sp, #56]
    mov  x0, x1                 // cipher_suites
    mov  x1, x23
    bl   tls_vec16
    cbz  w3, 80f
    mov  x22, x1
    movz w2, #0x1303
    bl   tls_list16
    cbz  w3, 80f
    cbz  w0, 1f
    orr  w28, w28, #CH_SUITE
1:  mov  x0, x22                // legacy_compression_methods: exactly the null method
    mov  x1, x23
    bl   tls_vec8
    cbz  w3, 80f
    mov  x22, x1
    sub  x9, x1, x0
    cbz  x9, 80f
    ldrb w10, [x0]
    str  w10, [sp, #216]
    str  w9, [sp, #220]
    cmp  x22, x23
    b.eq 60f                    // no extensions at all: not a TLS 1.3 client
    mov  x0, x22
    mov  x1, x23
    bl   tls_vec16
    cbz  w3, 80f
    cmp  x1, x23
    b.ne 80f
    mov  x22, x0

2:  // Next extension
    cmp  x22, x23
    b.eq 60f
    sub  x9, x23, x22
    cmp  x9, #4
    b.lt 80f
    tst  w28, #CH_PSK           // pre_shared_key must have been the last one
    b.ne 81f
    ldrb w24, [x22], #1
    ldrb w9, [x22], #1
    orr  w24, w9, w24, lsl #8
    mov  x0, x22
    mov  x1, x23
    bl   tls_vec16
    cbz  w3, 80f
    mov  x22, x1
    // At most one extension of a type
    ldr  w9, [sp, #60]
    cmp  w9, #CH_MAX_EXT
    b.hs 80f
    add  x10, sp, #80
    mov  w11, #0
3:  cmp  w11, w9
    b.eq 4f
    ldrh w12, [x10, w11, uxtw #1]
    cmp  w12, w24
    b.eq 81f
    add  w11, w11, #1
    b    3b
4:  strh w24, [x10, w9, uxtw #1]
    add  w9, w9, #1
    str  w9, [sp, #60]

    cmp  w24, #0
    b.eq 10f
    cmp  w24, #10
    b.eq 20f
    cmp  w24, #13
    b.eq 21f
    cmp  w24, #16
    b.eq 30f
    cmp  w24, #41
    b.eq 40f
    cmp  w24, #42
    b.eq 41f
    cmp  w24, #43
    b.eq 42f
    cmp  w24, #45
    b.eq 43f
    cmp  w24, #51
    b.eq 50f
    b    2b                     // anything else is ignored

10: // server_name: non-empty list of { type, name }, one per type, no empty name
    bl   tls_vec16
    cbz  w3, 80f
    cmp  x1, x22
    b.ne 80f
    cmp  x0, x1
    b.eq 80f
    mov  w24, #-1
11: ldrb w9, [x0], #1
    cmp  w9, w24                // ascending types: also refuses a second name of the same type
    b.le 80f
    mov  w24, w9
    mov  x1, x22
    bl   tls_vec16
    cbz  w3, 80f
    cmp  x0, x1
    b.eq 80f
    mov  x0, x1
    cmp  x0, x22
    b.lo 11b
    b    2b

20: orr  w28, w28, #CH_GROUPS
    movz w2, #0x001d
    mov  w24, #CH_X25519
    b    22f
21: orr  w28, w28, #CH_SIGALGS
    movz w2, #0x0403
    mov  w24, #CH_ECDSA
22: bl   tls_vec16
    cbz  w3, 80f
    cmp  x1, x22
    b.ne 80f
23: bl   tls_list16
    cbz  w3, 80f
    cmp  w0, #0
    csel w24, w24, wzr, ne
    orr  w28, w28, w24
    b    2b

30: // application_layer_protocol_negotiation: non-empty list of non-empty names
    orr  w28, w28, #CH_ALPN
    bl   tls_vec16
    cbz  w3, 80f
    cmp  x1, x22
    b.ne 80f
    cmp  x0, x1
    b.eq 80f
31: mov  x1, x22
    bl   tls_vec8
    cbz  w3, 80f
    subs x2, x1, x0
    b.eq 80f
    mov  x24, x1
    cmp  x2, #8
    b.ne 32f
    addr x1, tbl_alpn_h1_str
    bl   mem_eq
    cbz  w0, 32f
    orr  w28, w28, #CH_ALPN_H1
32: mov  x0, x24
    cmp  x0, x22
    b.lo 31b
    b    2b

40: // pre_shared_key: identities and binders. Never accepted, no ticket was ever issued.
    orr  w28, w28, #CH_PSK
    bl   tls_vec16
    cbz  w3, 80f
    cmp  x0, x1
    b.eq 80f
    mov  x0, x1
    mov  x1, x22
    bl   tls_vec16
    cbz  w3, 80f
    cmp  x0, x1
    b.eq 80f
    cmp  x1, x22
    b.ne 80f
    b    2b
41: orr  w28, w28, #CH_EARLY
    cmp  x0, x1
    b.ne 80f
    b    2b
42: // supported_versions
    movz w2, #0x0304
    mov  w24, #CH_TLS13
    bl   tls_vec8
    cbz  w3, 80f
    cmp  x1, x22
    b.ne 80f
    b    23b
43: orr  w28, w28, #CH_PSK_MODES
    bl   tls_vec8
    cbz  w3, 80f
    cmp  x0, x1
    b.eq 80f
    cmp  x1, x22
    b.ne 80f
    b    2b

50: // key_share: { group, key } entries, possibly none; one X25519 entry of 32 bytes is what we need
    orr  w28, w28, #CH_KEYSHARE
    bl   tls_vec16
    cbz  w3, 80f
    cmp  x1, x22
    b.ne 80f
51: cmp  x0, x22
    b.eq 2b
    sub  x9, x22, x0
    cmp  x9, #4
    b.lt 80f
    ldrb w9, [x0], #1
    ldrb w10, [x0], #1
    orr  w24, w10, w9, lsl #8
    mov  x1, x22
    bl   tls_vec16
    cbz  w3, 80f
    subs x9, x1, x0
    b.eq 80f
    cmp  w24, #0x1d
    b.ne 52f
    cmp  x9, #32
    b.ne 81f
    ldr  x9, [sp, #64]          // a second share for the group
    cbnz x9, 81f
    str  x0, [sp, #64]
    orr  w28, w28, #CH_SHARE
52: mov  x0, x1
    b    51b

60: // Parsed. The compression check applies to TLS 1.3 only; an older client hears protocol_version first.
    mov  w0, w28
    invoke tls13_hello_decide
    cmp  w0, #256
    b.hs 90f
    mov  w24, w0
    ldr  w9, [sp, #216]
    cbnz w9, 81f
    ldr  w9, [sp, #220]
    cmp  w9, #1
    b.ne 81f

    ldr  w9, [x26, #TLSS_FLAGS]
    bic  w9, w9, #TLSF_EARLY
    tst  w28, #CH_EARLY
    orr  w10, w9, #TLSF_EARLY
    csel w9, w10, w9, ne
    tst  w28, #CH_RETRY         // after a HelloRetryRequest early records may still be under way
    ldr  w10, [x26, #TLSS_FLAGS]
    csel w9, w10, w9, ne
    str  w9, [x26, #TLSS_FLAGS]
    tst  w28, #CH_RETRY
    b.ne 61f
    add  x0, x26, #TLSS_TRANSCRIPT
    bl   sha256_init
61: add  x0, x26, #TLSS_TRANSCRIPT
    add  x1, x26, #TLSS_HS_BUF
    ldr  w2, [sp, #208]
    bl   sha256_update

    ldr  x0, [sp, #48]
    ldr  w1, [sp, #56]
    cmp  w24, #2
    b.eq 62f
    ldr  x2, [sp, #64]
    and  w3, w28, #CH_ALPN
    bl   tls_server_flight
    b    90f
62: bl   tls_hello_retry
    b    90f

80: mov  w0, #(256 + 50)
    b    90f
81: mov  w0, #(256 + 47)
90: ldp  x24, x28, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #256
    ret

// --- Server messages ---
// ServerHello, or HelloRetryRequest when x3 = 0, as a plaintext record; a change_cipher_spec follows the first one of a
// client that sent a session id. x0 = session id, w1 = its length, x2 = random, x3 = our X25519 public key
tls_emit_server_hello:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x28, [sp, #32]
    str  x2, [sp, #48]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x3
    add  x28, x25, w27, uxtw
    // record header, handshake header, legacy_version
    mov  w9, #46                // extensions: 6 + 40, or 6 + 6
    mov  w10, #12
    cmp  x24, #0
    csel w9, w10, w9, eq
    add  w10, w23, #40
    add  w10, w10, w9           // body
    str  w10, [sp, #56]
    str  w9, [sp, #60]
    mov  w9, #22
    strb w9, [x28, #0]
    mov  w9, #3
    strb w9, [x28, #1]
    strb w9, [x28, #2]
    add  x0, x28, #3
    add  w1, w10, #4
    bl   write_be16
    mov  w9, #2
    strb w9, [x28, #5]
    strb wzr, [x28, #6]
    add  x0, x28, #7
    ldr  w1, [sp, #56]
    bl   write_be16
    mov  w9, #3
    strb w9, [x28, #9]
    strb w9, [x28, #10]
    add  x0, x28, #11
    ldr  x1, [sp, #48]
    mov  x2, #32
    bl   mem_copy_bytes
    strb w23, [x28, #43]
    add  x0, x28, #44
    mov  x1, x22
    uxtw x2, w23
    bl   mem_copy_bytes
    add  x22, x28, #44
    add  x22, x22, w23, uxtw
    // cipher suite, null compression, extensions length, supported_versions
    mov  x0, x22
    addr x1, tbl_tls_sh_mid
    mov  x2, #11
    bl   mem_copy_bytes
    ldr  w9, [sp, #60]
    strb w9, [x22, #4]
    // key_share
    add  x22, x22, #11
    mov  w9, #0x33
    strb wzr, [x22, #0]
    strb w9, [x22, #1]
    strb wzr, [x22, #2]
    mov  w9, #36
    mov  w10, #2
    cmp  x24, #0
    csel w9, w10, w9, eq
    strb w9, [x22, #3]
    mov  w9, #0x1d
    strb wzr, [x22, #4]
    strb w9, [x22, #5]
    cbz  x24, 1f
    mov  w9, #32
    strb wzr, [x22, #6]
    strb w9, [x22, #7]
    add  x0, x22, #8
    mov  x1, x24
    mov  x2, #32
    bl   mem_copy_bytes
1:  add  x0, x26, #TLSS_TRANSCRIPT
    add  x1, x28, #5
    ldr  w2, [sp, #56]
    add  w2, w2, #4
    bl   sha256_update
    ldr  w9, [sp, #56]
    add  w9, w9, #9
    add  w27, w27, w9
    cbz  w23, 2f
    ldr  w9, [x26, #TLSS_STATE]
    cbnz w9, 2f
    add  x0, x25, w27, uxtw
    addr x1, tbl_tls_ccs
    mov  x2, #6
    bl   mem_copy_bytes
    add  w27, w27, #6
2:  ldp  x24, x28, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// HelloRetryRequest for X25519: x0 = session id, w1 = its length. The first ClientHello is replaced in the transcript by
// message_hash (RFC 8446 Section 4.4.1).
tls_hello_retry:
    sub  sp, sp, #80
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    mov  w9, #254
    str  w9, [sp, #40]          // fe 00 00 .. at [sp + 40 .. 43]
    mov  w9, #32
    strb w9, [sp, #43]
    add  x0, sp, #44
    bl   tls_transcript_hash
    add  x0, x26, #TLSS_TRANSCRIPT
    bl   sha256_init
    add  x0, x26, #TLSS_TRANSCRIPT
    add  x1, sp, #40
    mov  x2, #36
    bl   sha256_update
    mov  x0, x22
    mov  w1, w23
    addr x2, tbl_tls_hrr_random
    mov  x3, #0
    bl   tls_emit_server_hello
    mov  w9, #4
    str  w9, [x26, #TLSS_STATE]
    mov  w0, #0
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #80
    ret

// ServerHello .. Finished and the keys that go with them.
// x0 = session id, w1 = its length, x2 = the client's X25519 share, w3 = nonzero when the client offered ALPN
tls_server_flight:
    sub  sp, sp, #384
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x28, [sp, #32]
    // [sp +  48] server random   [sp +  80] our X25519 key    [sp + 112] its public key  [sp + 144] shared secret
    // [sp + 176] handshake secret, later master secret        [sp + 208] transcript hash [sp + 240] client traffic secret
    // [sp + 272] server traffic secret                        [sp + 304] finished key    [sp + 336] scratch
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    mov  w28, w3

    // A key pair and a random for this handshake only
    add  x0, sp, #48
    mov  x1, #32
    bl   crypto_random
    addr x0, str_key_ecdhe
    mov  x1, #17
    add  x2, sp, #80
    bl   crypto_random_key
    add  x0, sp, #112
    add  x1, sp, #80
    bl   crypto_x25519_base
    add  x0, sp, #144
    add  x1, sp, #80
    mov  x2, x24
    bl   crypto_x25519
    stp  xzr, xzr, [sp, #80]
    stp  xzr, xzr, [sp, #96]
    // An all-zero result means a small-order share (RFC 8446 Section 7.4.2)
    add  x0, sp, #144
    addr x1, tbl_zeros32
    bl   crypto_eq32
    mov  w9, w0
    mov  w0, #(256 + 47)
    cbnz w9, 9f

    mov  x0, x22
    mov  w1, w23
    add  x2, sp, #48
    add  x3, sp, #112
    bl   tls_emit_server_hello
    add  x0, sp, #208
    bl   tls_transcript_hash

    // handshake secret = HKDF-Extract(Derive-Secret(early secret, "derived", ""), shared); the salt is a constant
    addr x0, tbl_tls_derived0
    add  x1, sp, #144
    mov  x2, #32
    add  x3, sp, #176
    bl   crypto_hkdf_extract
    add  x0, sp, #176
    addr x1, str_tls_c_hs
    mov  w2, #12
    add  x3, sp, #208
    add  x6, sp, #240
    bl   tls_expand32
    add  x0, sp, #176
    addr x1, str_tls_s_hs
    mov  w2, #12
    add  x3, sp, #208
    add  x6, sp, #272
    bl   tls_expand32
    add  x0, sp, #240
    add  x1, x26, #TLSS_RX_KEY
    bl   tls_traffic_keys
    add  x0, sp, #272
    add  x1, x26, #TLSS_TX_KEY
    bl   tls_traffic_keys
    str  xzr, [x26, #TLSS_CLI_SEQ]
    str  xzr, [x26, #TLSS_SRV_SEQ]
    ldr  w9, [x26, #TLSS_FLAGS]
    orr  w9, w9, #TLSF_TX
    str  w9, [x26, #TLSS_FLAGS]
    // master secret = HKDF-Extract(Derive-Secret(handshake secret, "derived", ""), 0)
    add  x0, sp, #176
    addr x1, str_tls_derived
    mov  w2, #7
    addr x3, tbl_sha256_empty
    add  x6, sp, #336
    bl   tls_expand32
    add  x0, sp, #336
    addr x1, tbl_zeros32
    mov  x2, #32
    add  x3, sp, #176
    bl   crypto_hkdf_extract

    // EncryptedExtensions: ALPN only when it was offered
    add  x0, x25, w27, uxtw
    add  x0, x0, #5
    addr x1, tbl_tls13_ee_alpn_h1
    mov  w24, #21
    cbnz w28, 1f
    addr x1, tbl_tls13_ee_none
    mov  w24, #6
1:  uxtw x2, w24
    bl   mem_copy_bytes
    mov  w0, w24
    bl   tls_emit_handshake

    // Certificate: empty context, then the installed list
    add  x22, x25, w27, uxtw
    ldr  w23, [x19, #ST_TLS_CERT_LIST_LEN]
    mov  w9, #COW_TLS_MAX_LIST
    cmp  w23, w9
    csel w23, w23, w9, ls
    mov  w9, #11
    strb w9, [x22, #5]
    strb wzr, [x22, #6]
    add  x0, x22, #7
    add  w1, w23, #4
    bl   write_be16
    strb wzr, [x22, #9]
    strb wzr, [x22, #10]
    add  x0, x22, #11
    mov  w1, w23
    bl   write_be16
    add  x0, x22, #13
    add  x1, x19, #ST_TLS_CERT_LIST
    uxtw x2, w23
    bl   mem_copy_bytes
    add  w0, w23, #8
    bl   tls_emit_handshake

    // CertificateVerify over 64 spaces || context string || 0 || hash, with the one scheme we have, which the client offered
    sub  sp, sp, #144
    mov  x9, #0x2020202020202020
    stp  x9, x9, [sp, #0]
    stp  x9, x9, [sp, #16]
    stp  x9, x9, [sp, #32]
    stp  x9, x9, [sp, #48]
    add  x0, sp, #64
    addr x1, str_tls_cv_ctx     // 33 bytes and its terminating zero
    mov  x2, #34
    bl   mem_copy_bytes
    add  x0, sp, #98
    bl   tls_transcript_hash
    add  x22, x25, w27, uxtw
    mov  x0, #ST_TLS_P256_PRIV
    add  x0, x19, x0
    mov  x1, sp
    mov  x2, #130
    add  x3, x22, #13
    bl   crypto_p256_sign_der
    add  sp, sp, #144
    cbz  w0, 8f
    mov  w23, w0
    mov  w9, #15
    strb w9, [x22, #5]
    strb wzr, [x22, #6]
    add  x0, x22, #7
    add  w1, w23, #4
    bl   write_be16
    mov  w9, #0x04
    strb w9, [x22, #9]
    mov  w9, #0x03
    strb w9, [x22, #10]
    add  x0, x22, #11
    mov  w1, w23
    bl   write_be16
    add  w0, w23, #8
    bl   tls_emit_handshake

    // Finished
    add  x0, sp, #272
    add  x1, sp, #304
    bl   tls_finished_key
    add  x0, sp, #208
    bl   tls_transcript_hash
    add  x22, x25, w27, uxtw
    mov  w9, #20
    strb w9, [x22, #5]
    strb wzr, [x22, #6]
    strb wzr, [x22, #7]
    mov  w9, #32
    strb w9, [x22, #8]
    add  x0, sp, #304
    mov  x1, #32
    add  x2, sp, #208
    mov  x3, #32
    add  x4, x22, #9
    bl   crypto_hmac_sha256
    mov  w0, #36
    bl   tls_emit_handshake

    // What the client's Finished must say, and both application secrets
    add  x0, sp, #208
    bl   tls_transcript_hash
    add  x0, sp, #240
    add  x1, sp, #304
    bl   tls_finished_key
    add  x0, sp, #304
    mov  x1, #32
    add  x2, sp, #208
    mov  x3, #32
    add  x4, x26, #TLSS_CLI_FIN
    bl   crypto_hmac_sha256
    add  x0, sp, #176
    addr x1, str_tls_c_ap
    mov  w2, #12
    add  x3, sp, #208
    add  x6, x26, #TLSS_C_AP_TRAFFIC
    bl   tls_expand32
    add  x0, sp, #176
    addr x1, str_tls_s_ap
    mov  w2, #12
    add  x3, sp, #208
    add  x6, x26, #TLSS_S_AP_TRAFFIC
    bl   tls_expand32
    add  x0, x26, #TLSS_S_AP_TRAFFIC
    add  x1, x26, #TLSS_TX_KEY
    bl   tls_traffic_keys
    str  xzr, [x26, #TLSS_SRV_SEQ]
    mov  w9, #1
    str  w9, [x26, #TLSS_STATE]
    mov  w0, #0
    b    9f
8:  mov  w0, #(256 + 80)
9:  mov  w22, w0
    add  x0, sp, #48
    mov  x1, #336
    bl   mem_zero_bytes
    mov  w0, w22
    ldp  x24, x28, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #384
    ret

tls_finished_key:               // x0 = traffic secret, x1 = out32
    mov  x6, x1
    addr x1, str_tls_finished
    mov  w2, #8
    mov  x3, #0
    b    tls_expand32

// The connection has waited long enough for another request. w0 = slot, x3 = its wire buffer; returns as tls13_on_tcp_data does
tls13_goodbye:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x25, x3
    mov  w27, #0
    bl   crypto_dit_on
    bl   tls13_slot_ptr
    mov  x26, x0
    mov  w0, #0
    b    tls_say_end

// --- Entry point ---
// TCP payload for a :443 slot. w0 = slot (0..15), x1 = payload, w2 = its length, x3 = the slot's 4 MiB wire buffer
// Returns w0 = 0 need more, 1 send w1 bytes and keep the connection, 2 send w1 bytes (a response) and close,
// 3 send w1 bytes (possibly none) and close
tls13_on_tcp_data:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x23, x1
    mov  w24, w2
    mov  x25, x3
    mov  w27, #0
    bl   crypto_dit_on
    bl   tls13_slot_ptr
    mov  x26, x0
    mov  x9, #TLSS_ENC_BUF
    add  x28, x26, x9

1:  // The record being collected: header first, so that its length is judged before anything of it is stored
    ldr  w9, [x26, #TLSS_STATE]
    cmp  w9, #3
    b.eq 90f
    ldr  w9, [x26, #TLSS_FLAGS]
    tbnz w9, #2, 60f            // TLSF_EOF: whatever follows close_notify is ignored
    ldr  w22, [x26, #TLSS_ENC_LEN]
    mov  w11, #5
    cmp  w22, #5
    b.lo 2f
    bl   tls_state_arg
    mov  w3, w0
    ldrb w0, [x28, #0]
    mov  w1, #0                 // legacy_record_version: ignored for all purposes
    ldrb w9, [x28, #3]
    ldrb w2, [x28, #4]
    orr  w2, w2, w9, lsl #8
    add  w11, w2, #5
    str  w2, [sp, #72]
    str  w11, [sp, #76]
    invoke tls13_record_decide
    cmp  w0, #256
    b.hs 70f
    ldr  w11, [sp, #76]
    cmp  w22, w11
    b.eq 3f
2:  sub  w2, w11, w22           // take what completes the header or the record
    cbz  w24, 60f
    cmp  w2, w24
    csel w2, w2, w24, ls
    add  x0, x28, w22, uxtw
    mov  x1, x23
    add  x23, x23, w2, uxtw
    sub  w24, w24, w2
    add  w22, w22, w2
    str  w22, [x26, #TLSS_ENC_LEN]
    bl   mem_copy_bytes
    b    1b

3:  // One whole record
    mov  w22, w0
    str  wzr, [x26, #TLSS_ENC_LEN]
    ldr  w0, [sp, #72]
    cmp  w22, #1
    b.eq 10f
    cmp  w22, #2
    b.eq 20f
    cmp  w22, #4
    b.ls 30f
    cmp  w22, #6
    b.lo 40f
    b.eq 50f
    mov  w1, #(256 + 10)
    bl   tls_skip_early
    b    5f
10: mov  w1, w0
    add  x0, x28, #5
    bl   tls_handshake_bytes
    b    5f
20: // change_cipher_spec: one byte, 01, not inside a fragmented message
    ldrb w9, [x28, #5]
    ldr  w10, [x26, #TLSS_HS_LEN]
    cmp  w0, #1
    ccmp w9, #1, #0, eq
    ccmp w10, #0, #0, eq
    mov  w0, #(256 + 10)
    b.ne 5f
50: bl   tls_idle
    b    5f
30: bl   tls_open_record
    b    5f
40: mov  w0, #TLS_CLOSE
5:  mov  w22, w0
    add  x0, x28, #5            // request text must not outlive its use here
    ldr  w1, [sp, #72]
    bl   mem_zero_bytes
    mov  w0, w22
    cbz  w0, 1b
    cmp  w0, #TLS_CLOSE
    b.eq 80f
    b    70f

60: // Input used up. Serve the request once it is complete.
    ldr  w9, [x26, #TLSS_STATE]
    cmp  w9, #2
    b.ne 65f
    bl   tls_tcp_slot
    mov  x22, x1
    mov  x9, x0
    ldr  w1, [x9, #TCS_RX_LEN]
    cbz  w1, 65f
    mov  x0, x22
    bl   http_check_complete
    cbz  x0, 65f
    bl   tls_tcp_slot
    mov  x9, x0
    mov  x0, x1
    ldr  w1, [x9, #TCS_RX_LEN]
    str  wzr, [x9, #TCS_RX_LEN]
    ldr  x2, [x19, #ST_WS_BASE]
    mov  x10, #WS_HTTP_PLAIN_OFF
    add  x2, x2, x10
    mov  w3, #1                 // is_tls = 1 (sets HSTS header!)
    bl   beacon_handle_http
    mov  w23, w0
    staddr x9, (ST_PROGRAM + PRG_STAYS)
    ldr  w1, [x9]
    ldr  w9, [x26, #TLSS_FLAGS]
    tst  w9, #4                 // the client has said goodbye behind its request
    csel w1, w1, wzr, eq
    str  w1, [sp, #80]          // 1 = the answer says that another request may follow
    mov  w9, #HTTP_RESP_MAX     // sealed, anything larger would leave this slot's TX buffer
    cmp  w23, w9
    mov  w0, #(256 + 80)
    b.hi 70f
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_TLS_SESS_OFF
    add  x0, x0, x9
    sub  x0, x26, x0
    lsr  x0, x0, #15            // slot index
    add  w1, w23, w23, lsr #8   // room for what is there, the answer, 22 bytes for each 8192 of it, the last two records and perhaps new keys
    add  w1, w1, w27
    add  w1, w1, #1024
    bl   tx_room
    cbz  x0, 602f
    cmp  x0, x25
    b.eq 603f
    mov  x1, x25
    mov  x25, x0
    uxtw x2, w27
    bl   mem_copy_bytes
    b    603f
602:ldr  x0, [x19, #ST_WS_BASE] // every long buffer is in use: a short answer that says so
    mov  x9, #WS_HTTP_PLAIN_OFF
    add  x0, x0, x9
    bl   http_say_busy
    mov  w23, w0
    str  wzr, [sp, #80]
603:mov  w24, #0
61: bl   tls_tx_ready
    sub  w22, w23, w24
    mov  w9, #8192
    cmp  w22, w9
    csel w22, w22, w9, ls
    add  x0, x25, w27, uxtw
    add  x0, x0, #5
    ldr  x1, [x19, #ST_WS_BASE]
    mov  x9, #WS_HTTP_PLAIN_OFF
    add  x1, x1, x9
    add  x1, x1, w24, uxtw
    uxtw x2, w22
    bl   mem_copy_bytes
    mov  w0, w22
    mov  w1, #23
    bl   tls_emit
    add  w24, w24, w22
    cmp  w24, w23
    b.lo 61b
    ldr  w9, [x26, #TLSS_FLAGS]
    ldr  w10, [sp, #80]
    ubfx w9, w9, #3, #1         // TLSF_DEAD
    bics wzr, w10, w9
    b.eq 62f
    bl   tls_tcp_slot
    slot_ext x9, x0
    ldrb w10, [x9, #TCX_KEPT]
    add  w10, w10, #1
    strb w10, [x9, #TCX_KEPT]
    mov  w0, #1
    mov  w1, w27
    b    99f
62: mov  w0, #0                 // close_notify, so the client can tell the end from a cut
    bl   tls_emit_alert
    mov  w22, #2
    b    85f

65: ldr  w9, [x26, #TLSS_FLAGS]
    tbnz w9, #2, 66f
    tbnz w9, #3, 80f            // TLSF_DEAD
    cmp  w27, #0
    cset w0, ne
    mov  w1, w27
    b    99f
66: mov  w0, #0                 // the client said goodbye without asking for anything more
    b    71f

70: and  w0, w0, #255
tls_say_end:
71: bl   tls_emit_alert
80: mov  w22, #3
85: // Closed. The keys go now, not when the slot is used again.
    mov  x0, x26
    mov  x1, #TLSS_ENC_BUF
    bl   mem_zero_bytes
    mov  w9, #3
    str  w9, [x26, #TLSS_STATE]
    mov  w0, w22
    mov  w1, w27
    b    99f

90: mov  w0, #3
    mov  w1, #0
99: mov  x2, x25
    str  w1, [x19, #ST_TLS_OUT_LEN]     // for metal/tcp.bfc
    str  x25, [x19, #ST_TLS_OUT_AT]
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    b    crypto_scrub_stack

.section .rodata.boot,"a"
.balign 8
tbl_tls_derived0:               // Derive-Secret(HKDF-Extract(0, 0), "derived", ""), RFC 8448 Section 3
    .byte 0x6f,0x26,0x15,0xa1,0x08,0xc7,0x02,0xc5,0x67,0x8f,0x54,0xfc,0x9d,0xba,0xb6,0x97
    .byte 0x16,0xc0,0x76,0x18,0x9c,0x48,0x25,0x0c,0xeb,0xea,0xc3,0x57,0x6c,0x36,0x11,0xba
tbl_tls_hrr_random:             // SHA-256("HelloRetryRequest")
    .byte 0xcf,0x21,0xad,0x74,0xe5,0x9a,0x61,0x11,0xbe,0x1d,0x8c,0x02,0x1e,0x65,0xb8,0x91
    .byte 0xc2,0xa2,0x11,0x16,0x7a,0xbb,0x8c,0x5e,0x07,0x9e,0x09,0xe2,0xc8,0xa8,0x33,0x9c
tbl_tls_sh_mid:                 // TLS_CHACHA20_POLY1305_SHA256, no compression, extensions length, supported_versions 1.3
    .byte 0x13,0x03,0x00,0x00,0x00,0x00,0x2b,0x00,0x02,0x03,0x04
tbl_tls_ccs:
    .byte 20,3,3,0,1,1
tbl_tls13_ee_none:
    .byte 8,0,0,2,0,0
tbl_alpn_h1_str:
    .ascii "http/1.1"
tbl_tls13_ee_alpn_h1:
    .byte 0x08,0x00,0x00,0x11,0x00,0x0f,0x00,0x10,0x00,0x0b,0x00,0x09,0x08
    .ascii "http/1.1"
str_tls_derived:    .asciz "derived"
str_tls_c_hs:       .asciz "c hs traffic"
str_tls_s_hs:       .asciz "s hs traffic"
str_tls_c_ap:       .asciz "c ap traffic"
str_tls_s_ap:       .asciz "s ap traffic"
str_tls_key:        .asciz "key"
str_tls_iv:         .asciz "iv"
str_tls_finished:   .asciz "finished"
str_tls_upd:        .asciz "traffic upd"
str_tls_cv_ctx:     .asciz "TLS 1.3, server CertificateVerify"
str_key_ecdhe:      .asciz "ADAMANT-ECDHE-v1\0"
.section .text.boot,"ax"
