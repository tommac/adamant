// Credentials: owner token, one-time bootstrap token, capability seals; who the caller is and what it may do.

.equ AUTH_TRIES,            10              // wrong credentials one peer may present in a row
.equ AUTH_REFILL_LOG2,      2               // then one more every 4 seconds
.equ DENY_BURST,            16              // refusals recorded one by one, then one every 8 seconds
.equ DENY_REFILL_LOG2,      3
.equ DENY_RING_MAX,         16              // of the 64 audit records, how many may be refusals
.equ BOOT_TOKEN_LEN,        43
.equ SEAL_TEXT_LEN,         69              // "cap_" 16 hex word, 16 hex extension, "_" 32 hex tag
.equ PRINCIPAL_OWNER,       1
.equ PRINCIPAL_BOOTSTRAP,   2
.equ PRINCIPAL_FIRST_SEAL,  16

// Called once after storage recovery and before the network comes up.
auth_boot_init:
    sub  sp, sp, #144
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x0, #ST_SVC_PRIV
    add  x0, x19, x0
    mov  x1, #256
    bl   mem_zero_bytes
    mov  x9, #(PRINCIPAL_FIRST_SEAL - 1)
    str  x9, [x19, #SVP_SERIAL]
    mov  w9, #DENY_BURST
    str  w9, [x19, #SVP_DENY_TOKENS]
    str  wzr, [x19, #ST_CALLER_ROOT]
    str  xzr, [x19, #ST_CALLER_ID]
    str  xzr, [x19, #ST_CALLER_META]
    str  xzr, [x19, #ST_REQ_ID]
    mov  x9, #1
    str  x9, [x19, #ST_CAP_EPOCH64]
    mov  x0, #ST_CAP_KEY
    add  x0, x19, x0
    mov  x1, #32
    bl   crypto_random

    ldr  w9, [x19, #ST_AUTH_MODE]
    cmp  w9, #3
    b.eq 8f                     // storage restored the owner's verifier
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cmp  w9, #2
    mov  w9, #0
    b.eq 7f                     // rejected volume: nobody can administer it, so print nothing that looks as if one could

    add  x0, sp, #32            // 32 random bytes, their text at sp + 64, then the SPKI hash at sp + 32
    mov  x1, #32
    bl   crypto_random
    add  x0, sp, #32
    add  x1, sp, #64
    bl   b64url_32
    add  x0, sp, #64
    mov  w1, #BOOT_TOKEN_LEN
    mov  x2, #ST_ROOT_VERIFIER
    add  x2, x19, x2
    bl   root_verifier
    addr x0, str_bootstrap_a
    bl   uart_puts
    add  x0, sp, #64
    bl   uart_puts
    addr x0, str_bootstrap_b
    bl   uart_puts
    add  x0, sp, #32
    bl   crypto_spki_sha256
    add  x0, sp, #32
    bl   uart_put_hash
    addr x0, str_bootstrap_c
    bl   uart_puts
    add  x0, sp, #32
    mov  x1, #112
    bl   mem_zero_bytes
    mov  w9, #1
7:  str  w9, [x19, #ST_AUTH_MODE]
8:  ldr  w9, [x19, #ST_AUTH_MODE]
    bfi  x21, x9, #20, #4
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #144
    ret

.pushsection .rodata.boot,"a"
.balign 8
str_bootstrap_a: .asciz "[BOOTSTRAP] token="
str_bootstrap_b: .asciz " spki-sha256="
str_bootstrap_c: .asciz "\r\n"
.popsection
.balign 4

// Prints the 32 bytes at x0 as 64 hexadecimal digits.
uart_put_hash:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    add  x23, x0, #32
1:  ldrb w1, [x22], #1
    add  x0, sp, #32
    bl   hex_byte
    strb wzr, [sp, #34]
    add  x0, sp, #32
    bl   uart_puts
    cmp  x22, x23
    b.lo 1b
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Two lower-case hexadecimal digits of w1 at x0. Clobbers w9-w11.
hex_byte:
    ubfx w9, w1, #4, #4
    and  w10, w1, #15
    cmp  w9, #10
    add  w11, w9, #'0'
    add  w9, w9, #('a' - 10)
    csel w9, w11, w9, lo
    strb w9, [x0, #0]
    cmp  w10, #10
    add  w11, w10, #'0'
    add  w10, w10, #('a' - 10)
    csel w10, w11, w10, lo
    strb w10, [x0, #1]
    ret

// 32 bytes at x0 -> 43 base64url characters and NUL at x1. No table lookup depends on the secret.
b64url_32:
    mov  w9, #0                 // bytes consumed
    mov  w10, #0                // bit buffer
    mov  w11, #0                // bits in it
    mov  w12, #0                // characters written
1:  cmp  w11, #6
    b.hs 2f
    lsl  w10, w10, #8
    add  w11, w11, #8
    cmp  w9, #32
    b.hs 2f
    ldrb w13, [x0, w9, uxtw]
    orr  w10, w10, w13
    add  w9, w9, #1
2:  sub  w11, w11, #6
    lsr  w13, w10, w11
    and  w13, w13, #63
    add  w14, w13, #'A'         // 0..25
    cmp  w13, #26
    add  w15, w13, #('a' - 26)
    csel w14, w14, w15, lo
    cmp  w13, #52
    sub  w15, w13, #4           // 52..61 -> '0'..'9'
    csel w14, w14, w15, lo
    cmp  w13, #62
    mov  w15, #'-'
    csel w14, w14, w15, lo
    mov  w15, #'_'
    cmp  w13, #63
    csel w14, w14, w15, lo
    strb w14, [x1, w12, uxtw]
    add  w12, w12, #1
    cmp  w12, #BOOT_TOKEN_LEN
    b.lo 1b
    strb wzr, [x1, w12, uxtw]
    ret

// x0 = token, w1 = length (0..95), x2 = out32: SHA-256("ADAMANT-ROOT-v1" || 0x00 || token)
root_verifier:
    sub  sp, sp, #144
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    mov  x22, x2
    uxtw x23, w1
    addr x9, str_dom_root
    ldp  x10, x11, [x9]
    stp  x10, x11, [sp, #32]
    mov  x1, x0
    mov  x2, x23
    add  x0, sp, #48
    bl   mem_copy_bytes
    add  x0, sp, #32
    add  x1, x23, #16
    mov  x2, x22
    bl   crypto_sha256
    add  x0, sp, #32
    mov  x1, #112
    bl   mem_zero_bytes
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #144
    ret

// Tag of a seal: HMAC-SHA-256(ST_CAP_KEY, "ADAMANT-CAP-v1" || 0 || 0 || word || extension || epoch64 || path), all
// little-endian. x0 = word, x1 = extension (serial << 32 | expiry), x2 = out32; the first 16 bytes are the tag.
// x3 = path, w4 = its length: 0, or 1 .. SEAL_PATH_MAX. Bit 57 of the word says whether there is one, so no path can be cut
// off or added, and none can be read as something else.
seal_tag:
    stp  x29, x30, [sp, #-128]!
    addr x9, str_dom_cap
    ldp  x10, x11, [x9]
    stp  x10, x11, [sp, #32]
    stp  x0, x1, [sp, #48]
    ldr  x9, [x19, #ST_CAP_EPOCH64]
    str  x9, [sp, #64]
    str  x2, [sp, #16]
    str  w4, [sp, #24]
    mov  x1, x3
    uxtw x2, w4
    add  x0, sp, #72
    bl   mem_copy_bytes
    ldr  x4, [sp, #16]
    ldr  w9, [sp, #24]
    mov  x0, #ST_CAP_KEY
    add  x0, x19, x0
    mov  x1, #32
    add  x2, sp, #32
    add  x3, x9, #40
    bl   crypto_hmac_sha256
    ldp  x29, x30, [sp], #128
    ret

.pushsection .rodata.boot,"a"
.balign 8
.balign 8
str_dom_root: .asciz "ADAMANT-ROOT-v1"
str_dom_cap:  .asciz "ADAMANT-CAP-v1"
.byte 0
.popsection
.balign 4

// Seconds since boot. Clobbers x9, x10.
uptime_s:
    mrs  x0, cntvct_el0
    ldr  x9, [x19, #ST_BOOT_TICKS]
    sub  x0, x0, x9
    ldr  x10, [x19, #ST_TIMER_HZ]
    udiv x0, x0, x10
    ret

// w1 (4..16) lower-case hexadecimal digits at x0 -> x0 = value, w1 = 1, or w1 = 0. One spelling per value.
parse_hex:
    mov  x9, #0
    mov  w10, #0
1:  cmp  w10, w1
    b.hs 7f
    ldrb w11, [x0, w10, uxtw]
    sub  w12, w11, #'0'
    cmp  w12, #9
    b.ls 5f
    sub  w12, w11, #'a'
    cmp  w12, #5
    b.hi 8f
    add  w12, w12, #10
5:  lsl  x9, x9, #4
    orr  x9, x9, x12
    add  w10, w10, #1
    b    1b
7:  mov  x0, x9
    mov  w1, #1
    ret
8:  mov  x0, #0
    mov  w1, #0
    ret

// Mint a seal. x0 = word, w1 = expiry (0 = none), x2 = out (SEAL_TEXT_LEN + SEAL_PATH_MAX bytes and NUL), x3 = path that
// limits it, w4 = length of that, 0 = none (cap_limit_ok holds)
seal_mint:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x3, [sp, #32]
    str  w4, [sp, #80]
    mov  x22, x0
    mov  x24, x2
    ldr  x9, [x19, #SVP_SERIAL]
    add  x9, x9, #1
    str  x9, [x19, #SVP_SERIAL]
    uxtw x23, w1
    bfi  x23, x9, #32, #32
    mov  x1, x23
    add  x2, sp, #48
    bl   seal_tag
    mov  w9, #'c'
    strb w9, [x24, #0]
    mov  w9, #'a'
    strb w9, [x24, #1]
    mov  w9, #'p'
    strb w9, [x24, #2]
    mov  w9, #'_'
    strb w9, [x24, #3]
    add  x0, x24, #4
    mov  x1, x22
    bl   buf_put_hex64
    mov  x1, x23
    bl   buf_put_hex64
    mov  w9, #'_'
    strb w9, [x0], #1
    add  x1, sp, #48
    mov  w2, #16
    bl   buf_put_hex_bytes
    ldr  x1, [sp, #40]
    ldr  w2, [sp, #80]
    bl   buf_putn
    strb wzr, [x0]
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

// Forget the previous caller: nobody, no rights.
auth_reset_caller:
    str  wzr, [x19, #SVP_CLASS]
    str  wzr, [x19, #SVP_CALLER_EXP]
    str  wzr, [x19, #ST_CALLER_ROOT]
    str  xzr, [x19, #ST_CALLER_ID]
    str  xzr, [x19, #ST_CALLER_META]
    str  wzr, [x19, #SVP_LIMIT_LEN]
    ret

// A presented seal. x0 = word, x1 = extension, x2 = its tag (16 bytes), x3 = path that follows the tag, w4 = length, 0 = none.
// w0 = 1: genuine, of this epoch and not expired, and the request is served as its principal. The time is looked at last.
seal_accept:
    stp  x29, x30, [sp, #-112]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  w4, [sp, #48]
    str  wzr, [sp, #52]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    mov  x25, x3
    cbz  w4, 1f
    mov  x0, x3
    mov  w1, w4
    bl   limit_tree
    str  w0, [sp, #52]
    cbz  w0, 9f
1:  mov  x0, x22
    ldr  w1, [sp, #52]
    ldr  w9, [sp, #48]
    cmp  w9, #0
    cset w2, ne
    invoke cap_limit_ok
    cbz  x0, 9f
    mov  x0, x22
    mov  x1, x23
    add  x2, sp, #64
    mov  x3, x25
    ldr  w4, [sp, #48]
    bl   seal_tag
    add  x0, sp, #64
    mov  x1, x24
    bl   crypto_eq16
    mov  x2, x0
    mov  x0, x22
    mov  x1, #1
    ldr  x3, [x19, #ST_CAP_EPOCH64]
    invoke cap_verify
    cbz  x0, 9f
    bl   uptime_s
    mov  x1, x0
    uxtw x0, w23
    invoke cap_alive
    cbz  x0, 9f
    mov  w9, #2
    str  w9, [x19, #SVP_CLASS]
    str  w23, [x19, #SVP_CALLER_EXP]
    lsr  x9, x23, #32
    str  x9, [x19, #ST_CALLER_ID]
    str  x22, [x19, #ST_CALLER_META]
    mov  x0, #SVP_LIMIT
    add  x0, x19, x0
    mov  x1, x25
    ldr  w2, [sp, #48]
    str  w2, [x19, #SVP_LIMIT_LEN]
    bl   mem_copy_bytes
    mov  w0, #1
    b    10f
9:  mov  w0, #0
10: ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret

// The peer's bucket of failed attempts. x0 = request (in the receive buffer of its TCP slot) -> x0 = bucket, w1 = left.
// The bucket is refilled by the time that passed; a new peer takes the one that has recovered most.
auth_peer_bucket:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    ldr  x9, [x19, #ST_WS_BASE]
    sub  x9, x0, x9
    mov  x10, #WS_TCP_RX_OFF
    subs x9, x9, x10
    lsr  x9, x9, #17
    mov  w22, #0
    cmp  x9, #TCP_MAX_SLOTS
    b.hs 1f
    mov  x10, #ST_TCP_TABLE
    add  x10, x19, x10
    add  x10, x10, x9, lsl #6
    ldr  w22, [x10, #TCS_PEER_IP]
1:  bl   uptime_s
    mov  w23, w0
    mov  x9, #SVP_PEERS
    add  x9, x19, x9
    mov  x24, x9                // replacement: the oldest one
    mov  w11, #0
2:  ldr  w12, [x9]
    cmp  w12, w22
    b.eq 5f
    ldr  w12, [x9, #8]
    ldr  w13, [x24, #8]
    cmp  w12, w13
    csel x24, x9, x24, lo
    add  x9, x9, #16
    add  w11, w11, #1
    cmp  w11, #8
    b.lo 2b
    mov  x9, x24
    str  w22, [x9]
    mov  w10, #AUTH_TRIES
    stp  w10, w23, [x9, #4]
5:  mov  x24, x9
    ldr  w0, [x24, #4]
    ldr  w9, [x24, #8]
    cbnz w9, 6f
    mov  w0, #AUTH_TRIES        // never used
6:  sub  x1, x23, x9            // negative when the clock reads less than the mark, which is at least 1
    mov  x2, #AUTH_REFILL_LOG2
    mov  x3, #AUTH_TRIES
    str  w0, [sp, #40]
    invoke bucket_refill
    ldr  w9, [sp, #40]
    cmp  w0, w9
    b.eq 7f                     // keep the old time until a whole token has come back
    str  w23, [x24, #8]
    str  w0, [x24, #4]
7:  ldr  w9, [x24, #8]
    cbnz w9, 8f
    orr  w9, w23, #1
    stp  w0, w9, [x24, #4]
8:  mov  w1, w0
    mov  x0, x24
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Establish the caller from the Authorization value. x0 = request, x1 = value, w2 = its length (0 = no such field).
// w0 = 0 nobody (absent or wrong), 1 owner, 2 seal, 3 bootstrap token, 429 = this peer has failed too often to be looked at.
auth_identify:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x1
    mov  w23, w2
    mov  x25, x0
    bl   auth_reset_caller
    cbz  w23, 90f
    mov  x0, x25
    bl   auth_peer_bucket
    mov  x24, x0
    cbz  w1, 94f

    // "Bearer", one or more spaces, then one token without spaces
    cmp  w23, #8
    b.lo 80f
    addr x10, str_bearer
    mov  w11, #0
1:  ldrb w9, [x22, w11, uxtw]
    ldrb w12, [x10, w11, uxtw]
    orr  w9, w9, #0x20
    cmp  w9, w12
    b.ne 80f
    add  w11, w11, #1
    cmp  w11, #6
    b.lo 1b
    ldrb w9, [x22, w11, uxtw]
    cmp  w9, #' '
    b.ne 80f
2:  add  w11, w11, #1
    cmp  w11, w23
    b.hs 80f
    ldrb w9, [x22, w11, uxtw]
    cmp  w9, #' '
    b.eq 2b
    add  x22, x22, w11, uxtw
    sub  w23, w23, w11
    cmp  w23, #(SEAL_TEXT_LEN + SEAL_PATH_MAX)
    b.hi 80f
    mov  w11, #0
3:  ldrb w9, [x22, w11, uxtw]
    sub  w9, w9, #33
    cmp  w9, #93
    b.hi 80f
    add  w11, w11, #1
    cmp  w11, w23
    b.lo 3b

    mov  x0, x22
    mov  w1, w23
    bl   is_seal_text
    cbz  w0, 5f

    // cap_<16 hex word><16 hex extension>_<32 hex tag>, and for a limited seal its path
    cmp  w23, #SEAL_TEXT_LEN
    b.lo 80f
    ldrb w9, [x22, #36]
    cmp  w9, #'_'
    b.ne 80f
    mov  w25, #0
4:  addr x10, tbl_seal_fields
    ldrb w9, [x10, w25, uxtw]
    add  x0, x22, x9
    mov  w1, #16
    bl   parse_hex
    cbz  w1, 80f
    cmp  w25, #2
    b.lo 41f
    rev  x0, x0                 // the tag is text in byte order
41: add  x9, sp, #48
    str  x0, [x9, w25, uxtw #3]
    add  w25, w25, #1
    cmp  w25, #4
    b.lo 4b
    ldp  x0, x1, [sp, #48]
    add  x2, sp, #64
    add  x3, x22, #SEAL_TEXT_LEN
    sub  w4, w23, #SEAL_TEXT_LEN
    bl   seal_accept
    cbz  w0, 80f
    mov  w0, #2
    b    99f

5:  // Owner or bootstrap token
    cmp  w23, #95
    b.hi 80f
    mov  x0, x22
    mov  w1, w23
    add  x2, sp, #48
    bl   root_verifier
    add  x0, sp, #48
    mov  x1, #ST_ROOT_VERIFIER
    add  x1, x19, x1
    bl   crypto_eq32
    eor  x1, x0, #1
    mov  x2, #0
    uxtw x3, w23
    ldr  w9, [x19, #ST_AUTH_MODE]
    cmp  w9, #0
    mov  w10, #2
    cinc w0, w10, ne            // a verifier is installed | a token was presented
    invoke beacon_auth
    cbz  x0, 80f
    ldr  w9, [x19, #ST_AUTH_MODE]
    cmp  w9, #3
    b.ne 6f
    mov  w0, #1
    str  w0, [x19, #SVP_CLASS]
    str  w0, [x19, #ST_CALLER_ROOT]
    mov  x9, #PRINCIPAL_OWNER
    str  x9, [x19, #ST_CALLER_ID]
    mov  x9, #-1
    str  x9, [x19, #ST_CALLER_META]
    b    99f
6:  mov  w0, #3
    str  w0, [x19, #SVP_CLASS]
    mov  x9, #PRINCIPAL_BOOTSTRAP
    str  x9, [x19, #ST_CALLER_ID]
    b    99f

80: ldr  w9, [x24, #4]
    cbz  w9, 90f
    sub  w9, w9, #1
    str  w9, [x24, #4]
90: mov  w0, #0
    b    99f
94: mov  w0, #429
99: ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

.section .rodata.boot,"a"
str_bearer:       .ascii "bearer"
tbl_seal_fields:  .byte 4, 20, 37, 53
.section .text.boot,"ax"
.balign 4

// Does the text at x0 (w1 bytes) start with "cap_"? -> w0. Clobbers w9.
is_seal_text:
    cmp  w1, #4
    b.lo 8f
    ldrb w9, [x0, #0]
    cmp  w9, #'c'
    b.ne 8f
    ldrb w9, [x0, #1]
    cmp  w9, #'a'
    b.ne 8f
    ldrb w9, [x0, #2]
    cmp  w9, #'p'
    b.ne 8f
    ldrb w9, [x0, #3]
    cmp  w9, #'_'
    b.ne 8f
    mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// May this text become the owner token? x0 = text, w1 = length -> w0 = 1/0 (bf_root_token_admit)
owner_token_ok:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    bl   is_seal_text
    mov  w9, #5                 // printable, base64url: until a character says otherwise
    orr  w9, w9, w0, lsl #1
    mov  w10, #0
1:  cmp  w10, w23
    b.hs 3f
    ldrb w11, [x22, w10, uxtw]
    add  w10, w10, #1
    sub  w12, w11, #33
    cmp  w12, #93
    b.ls 2f
    and  w9, w9, #~1
2:  sub  w12, w11, #'0'
    cmp  w12, #9
    b.ls 1b
    orr  w12, w11, #0x20
    sub  w12, w12, #'a'
    cmp  w12, #25
    b.ls 1b
    cmp  w11, #'-'
    b.eq 1b
    cmp  w11, #'_'
    b.eq 1b
    and  w9, w9, #~4
    b    1b
3:  uxtw x0, w23
    uxtw x1, w9
    invoke root_token_admit
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Replace the owner token by the text at x0 (w1 bytes, already admitted) and commit. The caller holds the old one or the
// bootstrap token. x0 = 1: durable, the old credential is dead. x0 = 0: the commit failed and nothing was changed.
owner_token_install:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x9, #ST_ROOT_VERIFIER
    add  x9, x19, x9
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [sp, #32]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [sp, #48]
    ldr  w22, [x19, #ST_AUTH_MODE]
    mov  x2, x9
    bl   root_verifier
    mov  w9, #3
    str  w9, [x19, #ST_AUTH_MODE]
    bfi  x21, x9, #20, #4
    bl   svc_commit
    cbnz x0, 9f
    mov  x9, #ST_ROOT_VERIFIER
    add  x9, x19, x9
    ldp  x10, x11, [sp, #32]
    stp  x10, x11, [x9, #0]
    ldp  x10, x11, [sp, #48]
    stp  x10, x11, [x9, #16]
    str  w22, [x19, #ST_AUTH_MODE]
    bfi  x21, x22, #20, #4
    mov  x0, #0
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// ---------------------------------------------------------------------------------------------------------------------
// Authorization: bf_authz_row / bf_authz_decide applied to the current request
// ---------------------------------------------------------------------------------------------------------------------

// w0 = operation -> w0 = HTTP status, w1 = reason. Only asks; use it to describe, not to gate.
authz_query:
    stp  x29, x30, [sp, #-16]!
    sxtw x0, w0
    invoke authz_row
    ldr  x1, [x19, #ST_CALLER_META]
    ldr  w2, [x19, #SVP_CLASS]
    ldr  w9, [x19, #ST_REQ_TLS]
    bfi  w2, w9, #2, #1
    ldr  w9, [x19, #SVP_DIRTY]
    bfi  w2, w9, #8, #8
    invoke authz_decide
    ubfx w1, w0, #16, #8
    and  w0, w0, #0xffff
    str  w1, [x19, #SVP_REASON]
    ldp  x29, x30, [sp], #16
    ret

// The gate of every operation. w0 = operation -> w0 = 200, or the status to refuse with. A refusal of an operation that
// changes something is recorded with the caller, the operation and the reason.
authz_op:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    mov  w22, w0
    bl   authz_query
    mov  w23, w0
    cmp  w0, #200
    b.eq 9f
    str  w1, [sp, #40]
    sxtw x0, w22
    invoke authz_row
    invoke authz_audited
    cbz  x0, 9f
    bl   deny_budget
    cbz  w0, 9f
    add  x0, sp, #48
    addr x1, str_aud_denied
    bl   buf_puts
    mov  w1, w22
    bl   buf_put_u64
    addr x1, str_aud_why
    bl   buf_puts
    ldr  w9, [sp, #40]
    addr x10, tbl_authz_why
    ldrsw x9, [x10, x9, lsl #2]
    add  x1, x10, x9
    bl   buf_puts
    add  x9, sp, #48
    sub  w1, w0, w9
    mov  x0, x9
    mov  w2, w23
    bl   audit_record_event
9:  mov  w0, w23
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

// May one more refusal be recorded? The ring has 64 entries; refused requests must not be able to push out the rest,
// however slowly they come: once DENY_RING_MAX of them are in the ring, more are only counted until changes replace them.
deny_budget:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x9, x9, x10
    mov  x10, #(COW_AUDIT_OFF + 0x20)
    add  x9, x9, x10            // text of the first record
    addr x10, str_aud_denied
    ldr  x10, [x10]             // "denied o"
    mov  w11, #0
    mov  w12, #0
3:  ldr  x13, [x9], #COW_AUDIT_STRIDE
    cmp  x13, x10
    cinc w12, w12, eq
    add  w11, w11, #1
    cmp  w11, #COW_AUDIT_MAX
    b.lo 3b
    cmp  w12, #DENY_RING_MAX
    b.hs 2f
    bl   uptime_s
    mov  w22, w0
    ldr  w9, [x19, #SVP_DENY_SEC]
    sub  w1, w0, w9
    ldr  w0, [x19, #SVP_DENY_TOKENS]
    str  w0, [sp, #24]
    mov  x2, #DENY_REFILL_LOG2
    mov  x3, #DENY_BURST
    invoke bucket_refill
    ldr  w9, [sp, #24]
    cmp  w0, w9
    b.eq 1f
    str  w22, [x19, #SVP_DENY_SEC]
1:  cbz  w0, 2f
    sub  w0, w0, #1
    str  w0, [x19, #SVP_DENY_TOKENS]
    mov  w0, #1
    b    9f
2:  ldr  w9, [x19, #SVP_SUPPRESSED]
    add  w9, w9, #1
    str  w9, [x19, #SVP_SUPPRESSED]
    mov  w0, #0
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

.pushsection .rodata.boot,"a"
.balign 8
.balign 8
str_aud_denied: .asciz "denied op="
str_aud_why:    .asciz " why="
.balign 4
tbl_authz_why:
    .word str_why_0 - tbl_authz_why, str_why_1 - tbl_authz_why, str_why_2 - tbl_authz_why, str_why_3 - tbl_authz_why
    .word str_why_4 - tbl_authz_why, str_why_5 - tbl_authz_why, str_why_6 - tbl_authz_why, str_why_7 - tbl_authz_why
    .word str_why_8 - tbl_authz_why, str_why_9 - tbl_authz_why, str_why_10 - tbl_authz_why
str_why_0: .asciz "none"
str_why_1: .asciz "tls_required"
str_why_2: .asciz "no_credential"
str_why_3: .asciz "bootstrap_token"
str_why_4: .asciz "seal_kind_or_scope"
str_why_5: .asciz "owner_only"
str_why_6: .asciz "namespace"
str_why_7: .asciz "rights"
str_why_8: .asciz "uncommitted_changes_of_others"
str_why_9: .asciz "unknown_operation"
str_why_10: .asciz "seal_path"
.popsection
.balign 4

// w0 = namespaces (authz_cell bits) that now hold uncommitted changes, or SVP_DIRTY_SVC. Clobbers w9.
svc_note_change:
    ldr  w9, [x19, #SVP_DIRTY]
    orr  w9, w9, w0
    str  w9, [x19, #SVP_DIRTY]
    ret

// Whatever was uncommitted besides drafts was committed. Clobbers x9, w10.
svc_all_committed:
    str  wzr, [x19, #SVP_DIRTY]
    staddr x9, ST_KV_AUTHOR
    mov  w10, #(COW_KV_MAX / 2)
1:  stp  xzr, xzr, [x9], #16
    subs w10, w10, #1
    b.ne 1b
    ret

// Every commit of this file and of the handlers. x0 = 1 committed, 0 = nothing changed; the caller has to say so.
svc_commit:
    stp  x29, x30, [sp, #-16]!
    bl   storage_commit_staged
    cbz  x0, 9f
    bl   svc_all_committed
    bl   dirty_refresh          // drafts of others are still drafts
    mov  x0, #1
9:  ldp  x29, x30, [sp], #16
    ret
