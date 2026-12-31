// ============================================================================
// Adamant OS 1.0 — Pure-AArch64 + Verified-BAIFAI Cryptography & Native TLS 1.3
// Implements RFC 6234 SHA-256 & SHA-512, RFC 2104 HMAC, RFC 5869/8446 HKDF,
// RFC 8439 ChaCha20-Poly1305 AEAD, RFC 7748 X25519, RFC 8032 Ed25519, dynamic
// X.509v3 Ed25519 certificate synthesis, and full RFC 8446 TLS 1.3 (:443).
// Zero OpenSSL, zero C, zero Rust, zero Go.
// ============================================================================

// Numbers with their highest byte first: read at x0, written there
read_be32:
    ldrb w9, [x0, #0]
    ldrb w10, [x0, #1]
    ldrb w11, [x0, #2]
    ldrb w12, [x0, #3]
    lsl  w9, w9, #24
    orr  w9, w9, w10, lsl #16
    orr  w9, w9, w11, lsl #8
    orr  w0, w9, w12
    ret

write_be16:
    lsr  w9, w1, #8
    strb w9, [x0, #0]
    strb w1, [x0, #1]
    ret

write_be32:
    lsr  w9, w1, #24
    strb w9, [x0, #0]
    lsr  w9, w1, #16
    strb w9, [x0, #1]
    lsr  w9, w1, #8
    strb w9, [x0, #2]
    strb w1, [x0, #3]
    ret

write_be64:
    rev  x9, x1
    stur x9, [x0, #0]
    ret

// Helper: copy x2 bytes from x1 to x0 (overlap-safe forward copy, preserves nothing in x9..x11)
mem_copy_bytes:
    cbz  x2, 2f
    mov  x9, #0
1:  ldrb w10, [x1, x9]
    strb w10, [x0, x9]
    add  x9, x9, #1
    cmp  x9, x2
    b.lo 1b
2:  ret

// Helper: zero x1 bytes at x0
mem_zero_bytes:
    cbz  x1, 2f
    mov  x9, #0
1:  strb wzr, [x0, x9]
    add  x9, x9, #1
    cmp  x9, x1
    b.lo 1b
2:  ret

// ============================================================================
// 1. SHA-256 (RFC 6234) — invokes verified BAIFAI bf_sha256_w_next / t1 / t2
// ============================================================================

// Compress one 64-byte big-endian block at x1 into 8*u32 state at x0
sha256_compress_block:
    sub  sp, sp, #336
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0                // state ptr (8 * u32)
    mov  x23, x1                // 64B block ptr

    mov  w24, #0
1:  add  x0, x23, x24, lsl #2
    bl   read_be32
    add  x9, sp, #80
    str  w0, [x9, x24, lsl #2]
    add  w24, w24, #1
    cmp  w24, #16
    b.lo 1b

    mov  w24, #16
2:  add  x9, sp, #80
    sub  w10, w24, #16
    ldr  w0, [x9, x10, lsl #2]
    sub  w10, w24, #15
    ldr  w1, [x9, x10, lsl #2]
    sub  w10, w24, #7
    ldr  w2, [x9, x10, lsl #2]
    sub  w10, w24, #2
    ldr  w3, [x9, x10, lsl #2]
    invoke sha256_w_next
    add  x9, sp, #80
    str  w0, [x9, x24, lsl #2]
    add  w24, w24, #1
    cmp  w24, #64
    b.lo 2b

    ldr  w9,  [x22, #0]
    ldr  w10, [x22, #4]
    orr  x23, x10, x9, lsl #32
    ldr  w9,  [x22, #8]
    ldr  w10, [x22, #12]
    orr  x25, x10, x9, lsl #32
    ldr  w9,  [x22, #16]
    ldr  w10, [x22, #20]
    orr  x26, x10, x9, lsl #32
    ldr  w9,  [x22, #24]
    ldr  w10, [x22, #28]
    orr  x27, x10, x9, lsl #32

    mov  w24, #0
3:  addr x9, tbl_sha256_k
    ldr  w10, [x9, x24, lsl #2]
    add  x11, sp, #80
    ldr  w11, [x11, x24, lsl #2]
    add  w2, w10, w11           // kw = u32(K[t] + W[t])
    mov  x0, x26                // ef
    mov  x1, x27                // gh
    invoke sha256_t1
    mov  w28, w0                // t1

    mov  x0, x23                // ab
    lsr  x1, x25, #32           // c
    invoke sha256_t2            // w0 = t2

    add  w9, w28, w0            // new_a = u32(t1 + t2)
    lsr  x10, x23, #32          // new_b = old_a
    mov  w11, w23               // new_c = old_b (zero-extended)
    lsr  x12, x25, #32          // new_d = old_c
    mov  w13, w25               // old_d
    add  w13, w13, w28          // new_e = u32(old_d + t1)
    lsr  x14, x26, #32          // new_f = old_e
    mov  w15, w26               // new_g = old_f (zero-extended)
    lsr  x16, x27, #32          // new_h = old_g

    orr  x23, x10, x9, lsl #32
    orr  x25, x12, x11, lsl #32
    orr  x26, x14, x13, lsl #32
    orr  x27, x16, x15, lsl #32

    add  w24, w24, #1
    cmp  w24, #64
    b.lo 3b

    // Add working registers back into H[0..7]
    lsr  x9, x23, #32
    ldr  w10, [x22, #0]
    add  w10, w10, w9
    str  w10, [x22, #0]
    mov  w9, w23
    ldr  w10, [x22, #4]
    add  w10, w10, w9
    str  w10, [x22, #4]

    lsr  x9, x25, #32
    ldr  w10, [x22, #8]
    add  w10, w10, w9
    str  w10, [x22, #8]
    mov  w9, w25
    ldr  w10, [x22, #12]
    add  w10, w10, w9
    str  w10, [x22, #12]

    lsr  x9, x26, #32
    ldr  w10, [x22, #16]
    add  w10, w10, w9
    str  w10, [x22, #16]
    mov  w9, w26
    ldr  w10, [x22, #20]
    add  w10, w10, w9
    str  w10, [x22, #20]

    lsr  x9, x27, #32
    ldr  w10, [x22, #24]
    add  w10, w10, w9
    str  w10, [x22, #24]
    mov  w9, w27
    ldr  w10, [x22, #28]
    add  w10, w10, w9
    str  w10, [x22, #28]

    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #336
    ret

// w0 = 1 when x0[0..x2) equals x1[0..x2). For public data only.
mem_eq:
    mov  x9, #0
1:  cmp  x9, x2
    b.eq 2f
    ldrb w10, [x0, x9]
    ldrb w11, [x1, x9]
    add  x9, x9, #1
    cmp  w10, w11
    b.eq 1b
    mov  w0, #0
    ret
2:  mov  w0, #1
    ret

// Wipe the stack this deep below the caller once a secret computation is over. Deeper than any frame chain here.
.equ CRYPTO_STACK_SPAN,     8192
crypto_scrub_stack:
    mov  x10, #CRYPTO_STACK_SPAN
    sub  x11, sp, x10
    mov  x9, sp
    mov  sp, x11
1:  stp  xzr, xzr, [x11], #16
    cmp  x11, x9
    b.lo 1b
    mov  sp, x9
    ret

// Streaming SHA-256. Context (SHA256_CTX bytes): +0 H[8], +32 bytes hashed so far, +40 pending block.
.equ SHA256_CTX,            112
sha256_init:                    // x0 = ctx
    addr x9, tbl_sha256_h0
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [x0, #0]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [x0, #16]
    str  xzr, [x0, #32]
    ret

sha256_update:                  // x0 = ctx, x1 = data, x2 = length
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    ldr  x9, [x22, #32]
    and  x25, x9, #63           // bytes pending
    add  x9, x9, x2
    str  x9, [x22, #32]
1:  cbz  x24, 9f
    cbnz x25, 2f
    cmp  x24, #64
    b.lo 2f
    mov  x0, x22
    mov  x1, x23
    bl   sha256_compress_block
    add  x23, x23, #64
    sub  x24, x24, #64
    b    1b
2:  mov  x9, #64
    sub  x9, x9, x25
    cmp  x24, x9
    csel x2, x24, x9, lo
    add  x0, x22, #40
    add  x0, x0, x25
    mov  x1, x23
    add  x25, x25, x2
    add  x23, x23, x2
    sub  x24, x24, x2
    bl   mem_copy_bytes
    cmp  x25, #64
    b.lo 9f
    mov  x25, #0
    mov  x0, x22
    add  x1, x22, #40
    bl   sha256_compress_block
    b    1b
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

sha256_final:                   // x0 = ctx (wiped), x1 = out32
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    ldr  x9, [x22, #32]
    and  x24, x9, #63
    add  x10, x22, #40
    mov  w11, #0x80
    strb w11, [x10, x24]
    add  x24, x24, #1
    cmp  x24, #56
    b.ls 1f
    add  x0, x10, x24           // no room for the length: one more block
    mov  x1, #64
    sub  x1, x1, x24
    bl   mem_zero_bytes
    mov  x0, x22
    add  x1, x22, #40
    bl   sha256_compress_block
    mov  x24, #0
1:  add  x0, x22, #40
    add  x0, x0, x24
    mov  x1, #56
    sub  x1, x1, x24
    bl   mem_zero_bytes
    ldr  x1, [x22, #32]
    lsl  x1, x1, #3
    add  x0, x22, #96
    bl   write_be64
    mov  x0, x22
    add  x1, x22, #40
    bl   sha256_compress_block
    mov  x24, #0
2:  ldr  w1, [x22, x24, lsl #2]
    add  x0, x23, x24, lsl #2
    bl   write_be32
    add  x24, x24, #1
    cmp  x24, #8
    b.lo 2b
    mov  x0, x22
    mov  x1, #SHA256_CTX
    bl   mem_zero_bytes
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// SHA-256 of one buffer: x0 = msg, x1 = len, x2 = out32
crypto_sha256:
    sub  sp, sp, #160
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #144]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    add  x0, sp, #32
    bl   sha256_init
    add  x0, sp, #32
    mov  x1, x22
    mov  x2, x23
    bl   sha256_update
    add  x0, sp, #32
    mov  x1, x24
    bl   sha256_final
    ldr  x24, [sp, #144]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #160
    ret

2:  // Zero 128B padding buffer [sp + 96 .. sp + 223]
    add  x0, sp, #96
    mov  x1, #128
    bl   mem_zero_bytes

    add  x0, sp, #96
    mov  x1, x22
    mov  x2, x25
    bl   mem_copy_bytes

    add  x9, sp, #96
    mov  w10, #0x80
    strb w10, [x9, x25]

    // Total bit length = x23 * 8 in big-endian u64 at end of 1 block (if rem < 56) or 2 blocks (if rem >= 56)
    lsl  x1, x23, #3
    cmp  x25, #56
    b.hs 3f
    add  x0, sp, #(96 + 56)
    bl   write_be64
    add  x0, sp, #64
    add  x1, sp, #96
    bl   sha256_compress_block
    b    4f

3:  add  x0, sp, #(96 + 120)
    bl   write_be64
    add  x0, sp, #64
    add  x1, sp, #96
    bl   sha256_compress_block
    add  x0, sp, #64
    add  x1, sp, #(96 + 64)
    bl   sha256_compress_block

4:  // Serialize H[0..7] big-endian into out32_ptr
    mov  w26, #0
5:  add  x9, sp, #64
    ldr  w1, [x9, x26, lsl #2]
    add  x0, x24, x26, lsl #2
    bl   write_be32
    add  w26, w26, #1
    cmp  w26, #8
    b.lo 5b

    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #240
    ret

// Constant-time 256-bit (32-byte) equality check using verified BAIFAI bf_ct_eq256:
// Input: x0 = ptr_a (32B), x1 = ptr_b (32B) -> Output: x0 = 1 if equal, 0 otherwise
crypto_eq32:
    stp  x29, x30, [sp, #-16]!
    ldur x9,  [x0, #0]
    ldur x10, [x1, #0]
    eor  x9, x9, x10
    ldur x11, [x0, #8]
    ldur x12, [x1, #8]
    eor  x10, x11, x12
    ldur x11, [x0, #16]
    ldur x12, [x1, #16]
    eor  x2, x11, x12
    ldur x11, [x0, #24]
    ldur x12, [x1, #24]
    eor  x3, x11, x12
    mov  x0, x9
    mov  x1, x10
    invoke ct_eq256
    ldp  x29, x30, [sp], #16
    ret

// Constant-time 128-bit (16-byte) equality check using verified BAIFAI bf_ct_eq256:
// Input: x0 = ptr_a (16B), x1 = ptr_b (16B) -> Output: x0 = 1 if equal, 0 otherwise
crypto_eq16:
    stp  x29, x30, [sp, #-16]!
    ldur x9,  [x0, #0]
    ldur x10, [x1, #0]
    eor  x9, x9, x10
    ldur x11, [x0, #8]
    ldur x12, [x1, #8]
    eor  x1, x11, x12
    mov  x0, x9
    mov  x2, #0
    mov  x3, #0
    invoke ct_eq256
    ldp  x29, x30, [sp], #16
    ret

// HMAC-SHA-256 (RFC 2104), any key and message length:
// x0 = key, x1 = key_len, x2 = msg, x3 = msg_len, x4 = out32 (may alias key or msg)
crypto_hmac_sha256:
    sub  sp, sp, #288
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // [sp + 64 .. 127] K0 xor pad, [sp + 128 .. 239] SHA-256 context, [sp + 240 .. 271] inner digest
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    mov  x25, x3
    mov  x26, x4

    add  x0, sp, #64
    mov  x1, #64
    bl   mem_zero_bytes
    cmp  x23, #64
    b.hi 1f
    add  x0, sp, #64
    mov  x1, x22
    mov  x2, x23
    bl   mem_copy_bytes
    b    2f
1:  mov  x0, x22
    mov  x1, x23
    add  x2, sp, #64
    bl   crypto_sha256

2:  add  x0, sp, #64
    mov  w1, #0x36              // ipad
    bl   hmac_xor_pad
    add  x0, sp, #128
    bl   sha256_init
    add  x0, sp, #128
    add  x1, sp, #64
    mov  x2, #64
    bl   sha256_update
    add  x0, sp, #128
    mov  x1, x24
    mov  x2, x25
    bl   sha256_update
    add  x0, sp, #128
    add  x1, sp, #240
    bl   sha256_final

    add  x0, sp, #64
    mov  w1, #0x6a              // ipad -> opad
    bl   hmac_xor_pad
    add  x0, sp, #128
    bl   sha256_init
    add  x0, sp, #128
    add  x1, sp, #64
    mov  x2, #64
    bl   sha256_update
    add  x0, sp, #128
    add  x1, sp, #240
    mov  x2, #32
    bl   sha256_update
    add  x0, sp, #128
    mov  x1, x26
    bl   sha256_final

    add  x0, sp, #64
    mov  x1, #64
    bl   mem_zero_bytes
    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #288
    ret

hmac_xor_pad:                   // x0 = 64 bytes, w1 = pad byte
    mov  x9, #0
1:  ldrb w10, [x0, x9]
    eor  w10, w10, w1
    strb w10, [x0, x9]
    add  x9, x9, #1
    cmp  x9, #64
    b.lo 1b
    ret

23: // Finalize inner hash with total_bytes = 64 + msg_len
    sub  sp, sp, #128
    mov  x0, sp
    mov  x1, #128
    bl   mem_zero_bytes
    mov  x0, sp
    mov  x1, x24
    mov  x2, x27
    bl   mem_copy_bytes
    mov  w9, #0x80
    strb w9, [sp, x27]
    add  x10, x25, #64
    lsl  x1, x10, #3            // total bits
    cmp  x27, #56
    b.hs 24f
    add  x0, sp, #56
    bl   write_be64
    add  x0, sp, #(128 + 224)
    mov  x1, sp
    bl   sha256_compress_block
    b    25f
24: add  x0, sp, #120
    bl   write_be64
    add  x0, sp, #(128 + 224)
    mov  x1, sp
    bl   sha256_compress_block
    add  x0, sp, #(128 + 224)
    add  x1, sp, #64
    bl   sha256_compress_block
25: add  sp, sp, #128

    // Build outer buffer [sp + 128 .. 223]: 64B (K0 ^ 0x5c) || 32B inner_digest
    mov  x9, #0
    mov  w13, #0x5c
31: add  x11, sp, #64
    ldrb w10, [x11, x9]
    eor  w10, w10, w13
    add  x12, sp, #128
    strb w10, [x12, x9]
    add  x9, x9, #1
    cmp  x9, #64
    b.lo 31b

    mov  w27, #0
32: add  x9, sp, #224
    ldr  w1, [x9, x27, lsl #2]
    add  x0, sp, #(128 + 64)
    add  x0, x0, x27, lsl #2
    bl   write_be32
    add  w27, w27, #1
    cmp  w27, #8
    b.lo 32b

    add  x0, sp, #128
    mov  x1, #96
    mov  x2, x26
    bl   crypto_sha256

    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #320
    ret

// HKDF-Extract (RFC 5869):
// Input: x0 = salt32_ptr (or 0 for 32 zero bytes), x1 = ikm_ptr, x2 = ikm_len, x3 = prk32_out
crypto_hkdf_extract:
    sub  sp, sp, #80
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x1
    mov  x23, x2
    mov  x24, x3
    cbnz x0, 1f
    add  x0, sp, #48
    stp  xzr, xzr, [x0, #0]
    stp  xzr, xzr, [x0, #16]
1:  mov  x1, #32
    mov  x2, x22
    mov  x3, x23
    mov  x4, x24
    bl   crypto_hmac_sha256
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #80
    ret

// TLS 1.3 HKDF-Expand-Label (RFC 8446 Section 7.1):
// x0=secret32, x1=label, w2=label_len, x3=ctx, w4=ctx_len, w5=out_len, x6=out
// Returns w0 = 1, or 0 with nothing written unless label_len <= 18, ctx_len <= 64 and 1 <= out_len <= 32.
crypto_hkdf_expand_label:
    cmp  w2, #18
    b.hi 8f
    cmp  w4, #64
    b.hi 8f
    sub  w9, w5, #1
    cmp  w9, #31
    b.hi 8f
    sub  sp, sp, #208
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0                // secret32
    mov  x23, x1                // label_ptr
    mov  w24, w2                // label_len
    mov  x25, x3                // ctx_ptr
    mov  w26, w4                // ctx_len
    mov  w27, w5                // out_len
    str  x6,  [sp, #64]         // out_ptr

    // HkdfLabel || 0x01 at [sp + 80 .. 175], at most 2 + 1 + 6 + 18 + 1 + 64 + 1 = 93 bytes:
    // be16(out_len), 6 + label_len, "tls13 ", label, ctx_len, ctx, 0x01
    add  x0, sp, #80
    mov  w1, w27
    bl   write_be16
    add  w9, w24, #6
    strb w9, [sp, #82]
    movz w9, #0x6c74            // "tl"
    movk w9, #0x3173, lsl #16   // "s1"
    stur w9, [sp, #83]
    mov  w9, #0x2033            // "3 "
    sturh w9, [sp, #87]

    add  x0, sp, #89
    mov  x1, x23
    uxtw x2, w24
    bl   mem_copy_bytes

    add  x10, sp, #89
    add  x10, x10, w24, uxtw
    strb w26, [x10], #1
    cbz  w26, 1f
    mov  x0, x10
    mov  x1, x25
    uxtw x2, w26
    bl   mem_copy_bytes
1:  add  x10, sp, #90
    add  x10, x10, w24, uxtw
    add  x10, x10, w26, uxtw
    mov  w9, #1
    strb w9, [x10], #1

    add  x2, sp, #80
    sub  x3, x10, x2            // info_plus_one_len
    mov  x0, x22
    mov  x1, #32
    add  x4, sp, #176           // 32B digest scratch
    bl   crypto_hmac_sha256

    ldr  x0, [sp, #64]
    add  x1, sp, #176
    uxtw x2, w27
    bl   mem_copy_bytes
    stp  xzr, xzr, [sp, #176]
    stp  xzr, xzr, [sp, #192]

    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #208
    mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// ============================================================================
// 2. ChaCha20 & Poly1305 AEAD (RFC 8439) — invokes bf_chacha_qr_* & bf_poly1305_*
// ============================================================================

// Helper: execute one ChaCha20 Quarter Round on working state u32[16] at x22
// Input: w0=idx_a, w1=idx_b, w2=idx_c, w3=idx_d
chacha_do_qr:
    stp  x29, x30, [sp, #-48]!
    stp  x23, x24, [sp, #16]
    stp  x25, x26, [sp, #32]
    mov  w23, w0
    mov  w24, w1
    mov  w25, w2
    mov  w26, w3

    ldr  w9,  [x22, x23, lsl #2]
    ldr  w10, [x22, x24, lsl #2]
    orr  x0, x10, x9, lsl #32   // ab
    ldr  w11, [x22, x25, lsl #2]
    ldr  w12, [x22, x26, lsl #2]
    orr  x1, x12, x11, lsl #32  // cd
    stp  x0, x1, [sp, #-16]!
    invoke chacha_qr_ab
    lsr  x9, x0, #32
    str  w9, [x22, x23, lsl #2]
    str  w0, [x22, x24, lsl #2]
    ldp  x0, x1, [sp], #16
    invoke chacha_qr_cd
    lsr  x9, x0, #32
    str  w9, [x22, x25, lsl #2]
    str  w0, [x22, x26, lsl #2]

    ldp  x25, x26, [sp, #32]
    ldp  x23, x24, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Compute one 64-byte ChaCha20 keystream block:
// Input: x0 = key32_ptr, w1 = counter32, x2 = nonce12_ptr, x3 = out64_ptr
crypto_chacha20_block:
    sub  sp, sp, #192
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    // initial[16] at [sp + 64 .. 127], working[16] at [sp + 128 .. 191]
    mov  x24, x3                // out64_ptr

    add  x9, sp, #64
    // "expand 32-byte k"
    movz w10, #0x7865
    movk w10, #0x6170, lsl #16  // 0x61707865
    str  w10, [x9, #0]
    movz w10, #0x646e
    movk w10, #0x3320, lsl #16  // 0x3320646e
    str  w10, [x9, #4]
    movz w10, #0x2d32
    movk w10, #0x7962, lsl #16  // 0x79622d32
    str  w10, [x9, #8]
    movz w10, #0x6574
    movk w10, #0x6b20, lsl #16  // 0x6b206574
    str  w10, [x9, #12]

    // 8 little-endian u32 words of key32
    mov  x11, #0
1:  ldur w10, [x0, #0]
    add  x12, x9, #16
    str  w10, [x12, x11]
    add  x0, x0, #4
    add  x11, x11, #4
    cmp  x11, #32
    b.lo 1b

    // counter + 3 little-endian u32 words of nonce12
    str  w1, [x9, #48]
    ldur w10, [x2, #0]
    str  w10, [x9, #52]
    ldur w10, [x2, #4]
    str  w10, [x9, #56]
    ldur w10, [x2, #8]
    str  w10, [x9, #60]

    // Copy initial -> working (x22)
    add  x22, sp, #128
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [x22, #0]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [x22, #16]
    ldp  x10, x11, [x9, #32]
    stp  x10, x11, [x22, #32]
    ldp  x10, x11, [x9, #48]
    stp  x10, x11, [x22, #48]

    // 10 Double Rounds (20 rounds = 80 verified BAIFAI quarter rounds)
    mov  w23, #10
2:  mov  w0, #0
    mov  w1, #4
    mov  w2, #8
    mov  w3, #12
    bl   chacha_do_qr
    mov  w0, #1
    mov  w1, #5
    mov  w2, #9
    mov  w3, #13
    bl   chacha_do_qr
    mov  w0, #2
    mov  w1, #6
    mov  w2, #10
    mov  w3, #14
    bl   chacha_do_qr
    mov  w0, #3
    mov  w1, #7
    mov  w2, #11
    mov  w3, #15
    bl   chacha_do_qr

    mov  w0, #0
    mov  w1, #5
    mov  w2, #10
    mov  w3, #15
    bl   chacha_do_qr
    mov  w0, #1
    mov  w1, #6
    mov  w2, #11
    mov  w3, #12
    bl   chacha_do_qr
    mov  w0, #2
    mov  w1, #7
    mov  w2, #8
    mov  w3, #13
    bl   chacha_do_qr
    mov  w0, #3
    mov  w1, #4
    mov  w2, #9
    mov  w3, #14
    bl   chacha_do_qr

    subs w23, w23, #1
    b.ne 2b

    // out[i] = le32(working[i] + initial[i])
    add  x9, sp, #64
    mov  x10, #0
3:  ldr  w11, [x22, x10]
    ldr  w12, [x9, x10]
    add  w11, w11, w12
    stur w11, [x24, #0]
    add  x24, x24, #4
    add  x10, x10, #4
    cmp  x10, #64
    b.lo 3b

    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #192
    ret

// ChaCha20 XOR stream cipher:
// Input: x0=key32, w1=init_counter, x2=nonce12, x3=in_ptr, x4=len, x5=out_ptr
crypto_chacha20_xor:
    sub  sp, sp, #144
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // block64 at [sp + 80 .. 143]
    mov  x22, x0                // key32
    mov  w23, w1                // counter
    mov  x24, x2                // nonce12
    mov  x25, x3                // in_ptr
    mov  x26, x4                // rem_len
    mov  x27, x5                // out_ptr

1:  cbz  x26, 9f
    mov  x0, x22
    mov  w1, w23
    mov  x2, x24
    add  x3, sp, #80
    bl   crypto_chacha20_block
    add  w23, w23, #1

    mov  x9, #64
    cmp  x26, x9
    csel x28, x26, x9, lo       // chunk = min(rem, 64)
    add  x10, sp, #80
    mov  x11, #0
2:  ldrb w12, [x25, x11]
    ldrb w13, [x10, x11]
    eor  w12, w12, w13
    strb w12, [x27, x11]
    add  x11, x11, #1
    cmp  x11, x28
    b.lo 2b

    add  x25, x25, x28
    add  x27, x27, x28
    sub  x26, x26, x28
    b    1b

9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #144
    ret

// Poly1305 (RFC 8439 Section 2.5) with 5 x 26-bit limbs. Context (POLY_CTX bytes):
// +0 r0..r4, +40 5*r1..5*r4, +72 h0..h4, +112 s (16 bytes)
.equ POLY_CTX,              128
poly1305_init:                  // x0 = ctx, x1 = one-time key32
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x26, x27, [sp, #32]
    mov  x23, x0
    mov  x22, x1
    ldur x0, [x22, #16]
    ldur x1, [x22, #24]
    stp  x0, x1, [x23, #112]     // save s_lo, s_hi

    // Clamp r via verified BAIFAI bf_poly1305_clamp_lo & bf_poly1305_clamp_hi
    ldur x0, [x22, #0]
    invoke poly1305_clamp_lo
    mov  x26, x0                // r_lo
    ldur x0, [x22, #8]
    invoke poly1305_clamp_hi
    mov  x27, x0                // r_hi

    // Unpack 128-bit r into 5 x 26-bit limbs r0..r4
    and  x9, x26, #0x3ffffff
    str  x9, [x23, #0]          // r0 = r_lo[0..25]
    lsr  x9, x26, #26
    and  x9, x9, #0x3ffffff
    str  x9, [x23, #8]          // r1 = r_lo[26..51]
    lsr  x9, x26, #52
    lsl  x10, x27, #12
    orr  x9, x9, x10
    and  x9, x9, #0x3ffffff
    str  x9, [x23, #16]          // r2 = r_lo[52..63] | (r_hi[0..13] << 12)
    lsr  x9, x27, #14
    and  x9, x9, #0x3ffffff
    str  x9, [x23, #24]         // r3 = r_hi[14..39]
    lsr  x9, x27, #40
    str  x9, [x23, #32]         // r4 = r_hi[40..63]

    // Precompute s1..s4 = 5 * r1..r4
    mov  x11, #5
    ldr  x9, [x23, #8]
    mul  x9, x9, x11
    str  x9, [x23, #40]
    ldr  x9, [x23, #16]
    mul  x9, x9, x11
    str  x9, [x23, #48]
    ldr  x9, [x23, #24]
    mul  x9, x9, x11
    str  x9, [x23, #56]
    ldr  x9, [x23, #32]
    mul  x9, x9, x11
    str  x9, [x23, #64]

    // Zero accumulator h0..h4
    stp  xzr, xzr, [x23, #72]
    stp  xzr, xzr, [x23, #88]
    str  xzr, [x23, #104]
    ldp  x26, x27, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

poly1305_block:                 // x0 = ctx, x1 = 16 bytes, x2 = 2^128 bit in limb 4: 1 << 24, or 0
    stp  x29, x30, [sp, #-32]!
    stp  x22, x26, [sp, #16]
    mov  x22, x0
    ldp  x9, x10, [x1]
    ldr  x11, [x22, #72]
    and  x12, x9, #0x3ffffff
    add  x11, x11, x12
    str  x11, [x22, #72]        // h0

    ldr  x11, [x22, #80]
    lsr  x12, x9, #26
    and  x12, x12, #0x3ffffff
    add  x11, x11, x12
    str  x11, [x22, #80]        // h1

    ldr  x11, [x22, #88]
    lsr  x12, x9, #52
    orr  x12, x12, x10, lsl #12
    and  x12, x12, #0x3ffffff
    add  x11, x11, x12
    str  x11, [x22, #88]        // h2

    ldr  x11, [x22, #96]
    lsr  x12, x10, #14
    and  x12, x12, #0x3ffffff
    add  x11, x11, x12
    str  x11, [x22, #96]        // h3

    ldr  x11, [x22, #104]
    lsr  x12, x10, #40
    orr  x12, x12, x2
    add  x11, x11, x12
    str  x11, [x22, #104]        // h4

    // Multiply d = h * r (mod 2^130 - 5) in 64-bit registers (max product sum < 2^56!)
    ldp  x0, x1, [x22, #72]     // h0, h1
    ldp  x2, x3, [x22, #88]     // h2, h3
    ldr  x4, [x22, #104]         // h4
    ldp  x5, x6, [x22, #0]      // r0, r1
    ldp  x7, x8, [x22, #16]      // r2, r3
    ldr  x9, [x22, #32]         // r4
    ldp  x10, x11, [x22, #40]   // s1, s2
    ldp  x12, x13, [x22, #56]   // s3, s4

    // d0 = h0*r0 + h1*s4 + h2*s3 + h3*s2 + h4*s1
    mul  x14, x0, x5
    madd x14, x1, x13, x14
    madd x14, x2, x12, x14
    madd x14, x3, x11, x14
    madd x14, x4, x10, x14

    // d1 = h0*r1 + h1*r0 + h2*s4 + h3*s3 + h4*s2
    mul  x15, x0, x6
    madd x15, x1, x5,  x15
    madd x15, x2, x13, x15
    madd x15, x3, x12, x15
    madd x15, x4, x11, x15

    // d2 = h0*r2 + h1*r1 + h2*r0 + h3*s4 + h4*s3
    mul  x16, x0, x7
    madd x16, x1, x6,  x16
    madd x16, x2, x5,  x16
    madd x16, x3, x13, x16
    madd x16, x4, x12, x16

    // d3 = h0*r3 + h1*r2 + h2*r1 + h3*r0 + h4*s4
    mul  x17, x0, x8
    madd x17, x1, x7,  x17
    madd x17, x2, x6,  x17
    madd x17, x3, x5,  x17
    madd x17, x4, x13, x17

    // d4 = h0*r4 + h1*r3 + h2*r2 + h3*r1 + h4*r0
    mul  x26, x0, x9
    madd x26, x1, x8,  x26
    madd x26, x2, x7,  x26
    madd x26, x3, x6,  x26
    madd x26, x4, x5,  x26

    // Carry chain d0 -> d1 -> d2 -> d3 -> d4 -> wrap5(d0, d4) -> d1
    lsr  x0, x14, #26
    and  x14, x14, #0x3ffffff
    add  x15, x15, x0
    lsr  x0, x15, #26
    and  x15, x15, #0x3ffffff
    add  x16, x16, x0
    lsr  x0, x16, #26
    and  x16, x16, #0x3ffffff
    add  x17, x17, x0
    lsr  x0, x17, #26
    and  x17, x17, #0x3ffffff
    add  x26, x26, x0           // full d4 before wrap5

    stp  x15, x16, [x22, #80]
    str  x17, [x22, #96]
    and  x9, x26, #0x3ffffff
    str  x9,  [x22, #104]        // h4 = d4 & 0x3ffffff

    // Invoke verified BAIFAI bf_poly1305_wrap5(d0, d4)
    mov  x0, x14
    mov  x1, x26
    invoke poly1305_wrap5
    lsr  x9, x0, #26
    and  x0, x0, #0x3ffffff
    str  x0, [x22, #72]         // h0
    ldr  x10, [x22, #80]
    add  x10, x10, x9
    str  x10, [x22, #80]        // h1
    ldp  x22, x26, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// x0 = ctx, x1 = data, x2 = length, x3 = how a last partial block ends:
// 0 = zero padding (the AEAD's pad16), 1 = the closing 0x01 byte of a plain Poly1305 message.
poly1305_update:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    mov  x25, x3
1:  cmp  x24, #16
    b.lo 2f
    mov  x0, x22
    mov  x1, x23
    movz x2, #0x0100, lsl #16
    bl   poly1305_block
    add  x23, x23, #16
    sub  x24, x24, #16
    b    1b
2:  cbz  x24, 3f
    stp  xzr, xzr, [sp, #48]
    add  x0, sp, #48
    mov  x1, x23
    mov  x2, x24
    bl   mem_copy_bytes
    add  x1, sp, #48
    movz x2, #0x0100, lsl #16
    cbz  x25, 4f
    mov  w9, #1
    strb w9, [x1, x24]
    mov  x2, #0
4:  mov  x0, x22
    bl   poly1305_block
    stp  xzr, xzr, [sp, #48]
3:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

poly1305_final:                 // x0 = ctx (wiped), x1 = tag16 out
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  x23, x1
    // Final full reduction mod (2^130 - 5) & + s (mod 2^128)
    ldp  x0, x1, [x22, #72]     // h0, h1
    ldp  x2, x3, [x22, #88]     // h2, h3
    ldr  x4, [x22, #104]         // h4

    lsr  x9, x1, #26
    and  x1, x1, #0x3ffffff
    add  x2, x2, x9
    lsr  x9, x2, #26
    and  x2, x2, #0x3ffffff
    add  x3, x3, x9
    lsr  x9, x3, #26
    and  x3, x3, #0x3ffffff
    add  x4, x4, x9
    lsr  x9, x4, #26
    and  x4, x4, #0x3ffffff
    mov  x10, #5
    madd x0, x9, x10, x0
    lsr  x9, x0, #26
    and  x0, x0, #0x3ffffff
    add  x1, x1, x9

    // Compute g = h + 5
    add  x5, x0, #5
    lsr  x9, x5, #26
    and  x5, x5, #0x3ffffff
    add  x6, x1, x9
    lsr  x9, x6, #26
    and  x6, x6, #0x3ffffff
    add  x7, x2, x9
    lsr  x9, x7, #26
    and  x7, x7, #0x3ffffff
    add  x8, x3, x9
    lsr  x9, x8, #26
    and  x8, x8, #0x3ffffff
    add  x9, x4, x9
    movz x10, #0x0400, lsl #16
    sub  x9, x9, x10

    // If bit 63 of x9 == 0 (h >= 2^130 - 5), select g (x5..x8,x9), else keep h (x0..x4)
    lsr  x10, x9, #63           // 1 if negative (keep h), 0 if >=0 (pick g)
    sub  x10, x10, #1           // mask = 0xffffffffffffffff if pick g, 0 if keep h
    mvn  x11, x10
    and  x0, x0, x11
    and  x5, x5, x10
    orr  x0, x0, x5
    and  x1, x1, x11
    and  x6, x6, x10
    orr  x1, x1, x6
    and  x2, x2, x11
    and  x7, x7, x10
    orr  x2, x2, x7
    and  x3, x3, x11
    and  x8, x8, x10
    orr  x3, x3, x8
    and  x4, x4, x11
    and  x9, x9, x10
    orr  x4, x4, x9

    // Reassemble 128-bit integer (lo64, hi64) and add s (128-bit little-endian add)
    orr  x12, x0, x1, lsl #26
    orr  x12, x12, x2, lsl #52  // h_lo64
    lsr  x13, x2, #12
    orr  x13, x13, x3, lsl #14
    orr  x13, x13, x4, lsl #40  // h_hi64

    ldp  x14, x15, [x22, #112]   // s_lo, s_hi
    adds x12, x12, x14
    adc  x13, x13, x15
    stur x12, [x23, #0]
    stur x13, [x23, #8]
    mov  x0, x22
    mov  x1, #POLY_CTX
    bl   mem_zero_bytes
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// RFC 8439 Section 2.8 tag over aad || pad16 || ct || pad16 || le64(aad_len) || le64(ct_len), read in place:
// x0 = one-time key32, x1 = aad, x2 = aad_len, x3 = ct, x4 = ct_len, x5 = tag16 out
aead_compute_tag:
    sub  sp, sp, #208
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // [sp + 64 .. 79] lengths, [sp + 80 .. 207] Poly1305 context
    mov  x22, x1
    mov  x23, x2
    mov  x24, x3
    mov  x25, x4
    mov  x26, x5
    mov  x1, x0
    add  x0, sp, #80
    bl   poly1305_init
    add  x0, sp, #80
    mov  x1, x22
    mov  x2, x23
    mov  x3, #0
    bl   poly1305_update
    add  x0, sp, #80
    mov  x1, x24
    mov  x2, x25
    mov  x3, #0
    bl   poly1305_update
    stp  x23, x25, [sp, #64]
    add  x0, sp, #80
    add  x1, sp, #64
    mov  x2, #16
    mov  x3, #0
    bl   poly1305_update
    add  x0, sp, #80
    mov  x1, x26
    bl   poly1305_final
    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #208
    ret

// Longest text or additional data one AEAD call accepts; far below the 2^32-block counter limit.
.equ AEAD_LEN_MAX,          0x40000000

// ChaCha20-Poly1305 AEAD Seal (RFC 8439 Section 2.8):
// Input: x0=key32, x1=nonce12, x2=aad_ptr, x3=aad_len, x4=plain_ptr, x5=plain_len, x6=out_ct_and_tag (may be plain_ptr)
// Writes plain_len ciphertext bytes + 16-byte Poly1305 tag at x6. Returns x0 = plain_len + 16,
// or 0 with nothing written when a length exceeds AEAD_LEN_MAX.
crypto_aead_seal:
    mov  x9, #AEAD_LEN_MAX
    cmp  x3, x9
    ccmp x5, x9, #2, ls
    b.hi 8f
    sub  sp, sp, #144
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // otk64 at [sp + 80 .. 143]
    mov  x22, x0                // key32
    mov  x23, x1                // nonce12
    mov  x24, x2                // aad_ptr
    mov  x25, x3                // aad_len
    mov  x26, x4                // plain_ptr
    mov  x27, x5                // plain_len
    mov  x28, x6                // out_ptr

    // Block 0 -> 32-byte Poly1305 one-time key
    mov  x0, x22
    mov  w1, #0
    mov  x2, x23
    add  x3, sp, #80
    bl   crypto_chacha20_block

    // Encrypt plaintext starting at counter = 1
    mov  x0, x22
    mov  w1, #1
    mov  x2, x23
    mov  x3, x26
    mov  x4, x27
    mov  x5, x28
    bl   crypto_chacha20_xor

    // Tag over (aad, ct) -> out_ptr + plain_len
    add  x0, sp, #80
    mov  x1, x24
    mov  x2, x25
    mov  x3, x28
    mov  x4, x27
    add  x5, x28, x27
    bl   aead_compute_tag

    stp  xzr, xzr, [sp, #80]
    stp  xzr, xzr, [sp, #96]
    add  x0, x27, #16
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #144
    ret
8:  mov  x0, #0
    ret

2:  // Final partial block (1..15 bytes): append 0x01 byte, zero rest, hibit = 0
    stp  xzr, xzr, [sp, #192]
    add  x0, sp, #192
    mov  x1, x23
    mov  x2, x24
    bl   mem_copy_bytes
    add  x11, sp, #192
    mov  w12, #1
    strb w12, [x11, x24]
    ldr  x9,  [sp, #192]
    ldr  x10, [sp, #200]
    mov  x28, #0
    mov  x24, #0

3:  // h += block_limbs
    ldr  x11, [sp, #152]
    and  x12, x9, #0x3ffffff
    add  x11, x11, x12
    str  x11, [sp, #152]        // h0

    ldr  x11, [sp, #160]
    lsr  x12, x9, #26
    and  x12, x12, #0x3ffffff
    add  x11, x11, x12
    str  x11, [sp, #160]        // h1

    ldr  x11, [sp, #168]
    lsr  x12, x9, #52
    orr  x12, x12, x10, lsl #12
    and  x12, x12, #0x3ffffff
    add  x11, x11, x12
    str  x11, [sp, #168]        // h2

    ldr  x11, [sp, #176]
    lsr  x12, x10, #14
    and  x12, x12, #0x3ffffff
    add  x11, x11, x12
    str  x11, [sp, #176]        // h3

    ldr  x11, [sp, #184]
    lsr  x12, x10, #40
    orr  x12, x12, x28
    add  x11, x11, x12
    str  x11, [sp, #184]        // h4

    // Multiply d = h * r (mod 2^130 - 5) in 64-bit registers (max product sum < 2^56!)
    ldp  x0, x1, [sp, #152]     // h0, h1
    ldp  x2, x3, [sp, #168]     // h2, h3
    ldr  x4, [sp, #184]         // h4
    ldp  x5, x6, [sp, #80]      // r0, r1
    ldp  x7, x8, [sp, #96]      // r2, r3
    ldr  x9, [sp, #112]         // r4
    ldp  x10, x11, [sp, #120]   // s1, s2
    ldp  x12, x13, [sp, #136]   // s3, s4

    // d0 = h0*r0 + h1*s4 + h2*s3 + h3*s2 + h4*s1
    mul  x14, x0, x5
    madd x14, x1, x13, x14
    madd x14, x2, x12, x14
    madd x14, x3, x11, x14
    madd x14, x4, x10, x14

    // d1 = h0*r1 + h1*r0 + h2*s4 + h3*s3 + h4*s2
    mul  x15, x0, x6
    madd x15, x1, x5,  x15
    madd x15, x2, x13, x15
    madd x15, x3, x12, x15
    madd x15, x4, x11, x15

    // d2 = h0*r2 + h1*r1 + h2*r0 + h3*s4 + h4*s3
    mul  x16, x0, x7
    madd x16, x1, x6,  x16
    madd x16, x2, x5,  x16
    madd x16, x3, x13, x16
    madd x16, x4, x12, x16

    // d3 = h0*r3 + h1*r2 + h2*r1 + h3*r0 + h4*s4
    mul  x17, x0, x8
    madd x17, x1, x7,  x17
    madd x17, x2, x6,  x17
    madd x17, x3, x5,  x17
    madd x17, x4, x13, x17

    // d4 = h0*r4 + h1*r3 + h2*r2 + h3*r1 + h4*r0
    mul  x26, x0, x9
    madd x26, x1, x8,  x26
    madd x26, x2, x7,  x26
    madd x26, x3, x6,  x26
    madd x26, x4, x5,  x26

    // Carry chain d0 -> d1 -> d2 -> d3 -> d4 -> wrap5(d0, d4) -> d1
    lsr  x0, x14, #26
    and  x14, x14, #0x3ffffff
    add  x15, x15, x0
    lsr  x0, x15, #26
    and  x15, x15, #0x3ffffff
    add  x16, x16, x0
    lsr  x0, x16, #26
    and  x16, x16, #0x3ffffff
    add  x17, x17, x0
    lsr  x0, x17, #26
    and  x17, x17, #0x3ffffff
    add  x26, x26, x0           // full d4 before wrap5

    stp  x15, x16, [sp, #160]
    str  x17, [sp, #176]
    and  x9, x26, #0x3ffffff
    str  x9,  [sp, #184]        // h4 = d4 & 0x3ffffff

    // Invoke verified BAIFAI bf_poly1305_wrap5(d0, d4)
    mov  x0, x14
    mov  x1, x26
    invoke poly1305_wrap5
    lsr  x9, x0, #26
    and  x0, x0, #0x3ffffff
    str  x0, [sp, #152]         // h0
    ldr  x10, [sp, #160]
    add  x10, x10, x9
    str  x10, [sp, #160]        // h1
    b    1b

5:  // Final full reduction mod (2^130 - 5) & + s (mod 2^128)
    ldp  x0, x1, [sp, #152]     // h0, h1
    ldp  x2, x3, [sp, #168]     // h2, h3
    ldr  x4, [sp, #184]         // h4

    lsr  x9, x1, #26
    and  x1, x1, #0x3ffffff
    add  x2, x2, x9
    lsr  x9, x2, #26
    and  x2, x2, #0x3ffffff
    add  x3, x3, x9
    lsr  x9, x3, #26
    and  x3, x3, #0x3ffffff
    add  x4, x4, x9
    lsr  x9, x4, #26
    and  x4, x4, #0x3ffffff
    mov  x10, #5
    madd x0, x9, x10, x0
    lsr  x9, x0, #26
    and  x0, x0, #0x3ffffff
    add  x1, x1, x9

    // Compute g = h + 5
    add  x5, x0, #5
    lsr  x9, x5, #26
    and  x5, x5, #0x3ffffff
    add  x6, x1, x9
    lsr  x9, x6, #26
    and  x6, x6, #0x3ffffff
    add  x7, x2, x9
    lsr  x9, x7, #26
    and  x7, x7, #0x3ffffff
    add  x8, x3, x9
    lsr  x9, x8, #26
    and  x8, x8, #0x3ffffff
    add  x9, x4, x9
    movz x10, #0x0400, lsl #16
    sub  x9, x9, x10

    // If bit 63 of x9 == 0 (h >= 2^130 - 5), select g (x5..x8,x9), else keep h (x0..x4)
    lsr  x10, x9, #63           // 1 if negative (keep h), 0 if >=0 (pick g)
    sub  x10, x10, #1           // mask = 0xffffffffffffffff if pick g, 0 if keep h
    mvn  x11, x10
    and  x0, x0, x11
    and  x5, x5, x10
    orr  x0, x0, x5
    and  x1, x1, x11
    and  x6, x6, x10
    orr  x1, x1, x6
    and  x2, x2, x11
    and  x7, x7, x10
    orr  x2, x2, x7
    and  x3, x3, x11
    and  x8, x8, x10
    orr  x3, x3, x8
    and  x4, x4, x11
    and  x9, x9, x10
    orr  x4, x4, x9

    // Reassemble 128-bit integer (lo64, hi64) and add s (128-bit little-endian add)
    orr  x12, x0, x1, lsl #26
    orr  x12, x12, x2, lsl #52  // h_lo64
    lsr  x13, x2, #12
    orr  x13, x13, x3, lsl #14
    orr  x13, x13, x4, lsl #40  // h_hi64

    ldp  x14, x15, [sp, #208]   // s_lo, s_hi
    adds x12, x12, x14
    adc  x13, x13, x15
    stur x12, [x25, #0]
    stur x13, [x25, #8]

    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #240
    ret

// ChaCha20-Poly1305 AEAD Open (RFC 8439 Section 2.8):
// Input: x0=key32, x1=nonce12, x2=aad_ptr, x3=aad_len, x4=ct_and_tag_ptr, x5=ct_and_tag_len, x6=plain_out
// Returns: x0 = 1 on authentic tag (decrypts len-16 bytes to x6, which may be ct_and_tag_ptr), 0 on authentication
// failure or a length beyond AEAD_LEN_MAX, with nothing decrypted.
crypto_aead_open:
    sub  sp, sp, #160
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // otk64 at [sp + 80 .. 143], calc_tag16 at [sp + 144 .. 159]
    mov  x22, x0                // key32
    mov  x23, x1                // nonce12
    mov  x24, x2                // aad_ptr
    mov  x25, x3                // aad_len
    mov  x26, x4                // ct_ptr
    subs x27, x5, #16           // ct_len
    mov  x28, x6                // plain_out
    b.lo 8f
    mov  x9, #AEAD_LEN_MAX
    cmp  x25, x9
    ccmp x27, x9, #2, ls
    b.hi 8f

    mov  x0, x22
    mov  w1, #0
    mov  x2, x23
    add  x3, sp, #80
    bl   crypto_chacha20_block

    add  x0, sp, #80
    mov  x1, x24
    mov  x2, x25
    mov  x3, x26
    mov  x4, x27
    add  x5, sp, #144
    bl   aead_compute_tag

    add  x0, sp, #144
    add  x1, x26, x27           // received 16B tag
    bl   crypto_eq16
    cbz  x0, 8f                 // reject forged ciphertext BEFORE decrypting!

    mov  x0, x22
    mov  w1, #1
    mov  x2, x23
    mov  x3, x26
    mov  x4, x27
    mov  x5, x28
    bl   crypto_chacha20_xor
    mov  x0, #1
    b    9f

8:  mov  x0, #0
9:  stp  xzr, xzr, [sp, #80]    // one-time key and expected tag
    stp  xzr, xzr, [sp, #96]
    stp  xzr, xzr, [sp, #144]
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #160
    ret

// ============================================================================
// 3. SHA-512 (RFC 6234 Section 6.4) — used for RFC 8032 Ed25519
// ============================================================================

// Compress one 128-byte big-endian block at x1 into 8*u64 state at x0
sha512_compress_block:
    sub  sp, sp, #720
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // W[0..79] at [sp + 80 .. 719] (640 bytes)
    mov  x22, x0
    mov  x23, x1

    mov  x9, #0
1:  ldur x10, [x23, #0]
    rev  x10, x10
    add  x11, sp, #80
    str  x10, [x11, x9, lsl #3]
    add  x23, x23, #8
    add  x9, x9, #1
    cmp  x9, #16
    b.lo 1b

    // Expand W[16..79]: s0 = ror(x,1)^ror(x,8)^(x>>7), s1 = ror(x,19)^ror(x,61)^(x>>6)
    add  x11, sp, #80
    mov  x9, #16
2:  sub  x10, x9, #15
    ldr  x12, [x11, x10, lsl #3]
    ror  x13, x12, #1
    ror  x14, x12, #8
    eor  x13, x13, x14
    lsr  x14, x12, #7
    eor  x13, x13, x14          // s0

    sub  x10, x9, #2
    ldr  x12, [x11, x10, lsl #3]
    ror  x14, x12, #19
    ror  x15, x12, #61
    eor  x14, x14, x15
    lsr  x15, x12, #6
    eor  x14, x14, x15          // s1

    sub  x10, x9, #16
    ldr  x15, [x11, x10, lsl #3]
    sub  x10, x9, #7
    ldr  x16, [x11, x10, lsl #3]
    add  x15, x15, x13
    add  x16, x16, x14
    add  x15, x15, x16
    str  x15, [x11, x9, lsl #3]
    add  x9, x9, #1
    cmp  x9, #80
    b.lo 2b

    // Working vars a..h in x0..x7 (pure leaf loop — zero bl/invoke inside loop!)
    ldp  x0, x1, [x22, #0]
    ldp  x2, x3, [x22, #16]
    ldp  x4, x5, [x22, #32]
    ldp  x6, x7, [x22, #48]

    addr x24, tbl_sha512_k
    add  x25, sp, #80
    mov  x9, #0
3:  // S1 = ror(e,14) ^ ror(e,18) ^ ror(e,41)
    ror  x10, x4, #14
    ror  x11, x4, #18
    eor  x10, x10, x11
    ror  x11, x4, #41
    eor  x10, x10, x11
    // Ch = (e & f) ^ (~e & g)
    and  x11, x4, x5
    bic  x12, x6, x4
    eor  x11, x11, x12
    // T1 = h + S1 + Ch + K[t] + W[t]
    ldr  x12, [x24, x9, lsl #3]
    ldr  x13, [x25, x9, lsl #3]
    add  x14, x7, x10
    add  x14, x14, x11
    add  x14, x14, x12
    add  x14, x14, x13          // T1

    // S0 = ror(a,28) ^ ror(a,34) ^ ror(a,39)
    ror  x10, x0, #28
    ror  x11, x0, #34
    eor  x10, x10, x11
    ror  x11, x0, #39
    eor  x10, x10, x11
    // Maj = (a & b) ^ (a & c) ^ (b & c)
    and  x11, x0, x1
    and  x12, x0, x2
    eor  x11, x11, x12
    and  x12, x1, x2
    eor  x11, x11, x12
    add  x15, x10, x11          // T2

    mov  x7, x6
    mov  x6, x5
    mov  x5, x4
    add  x4, x3, x14
    mov  x3, x2
    mov  x2, x1
    mov  x1, x0
    add  x0, x14, x15

    add  x9, x9, #1
    cmp  x9, #80
    b.lo 3b

    ldp  x10, x11, [x22, #0]
    add  x0, x0, x10
    add  x1, x1, x11
    stp  x0, x1, [x22, #0]
    ldp  x10, x11, [x22, #16]
    add  x2, x2, x10
    add  x3, x3, x11
    stp  x2, x3, [x22, #16]
    ldp  x10, x11, [x22, #32]
    add  x4, x4, x10
    add  x5, x5, x11
    stp  x4, x5, [x22, #32]
    ldp  x10, x11, [x22, #48]
    add  x6, x6, x10
    add  x7, x7, x11
    stp  x6, x7, [x22, #48]

    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #720
    ret

// Streaming SHA-512. Context (SHA512_CTX bytes): +0 H[8], +64 bytes hashed so far, +72 pending block.
.equ SHA512_CTX,            208
sha512_init:                    // x0 = ctx
    addr x9, tbl_sha512_h0
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [x0, #0]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [x0, #16]
    ldp  x10, x11, [x9, #32]
    stp  x10, x11, [x0, #32]
    ldp  x10, x11, [x9, #48]
    stp  x10, x11, [x0, #48]
    str  xzr, [x0, #64]
    ret

sha512_update:                  // x0 = ctx, x1 = data, x2 = length
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    ldr  x9, [x22, #64]
    and  x25, x9, #127          // bytes pending
    add  x9, x9, x2
    str  x9, [x22, #64]
1:  cbz  x24, 9f
    cbnz x25, 2f
    cmp  x24, #128
    b.lo 2f
    mov  x0, x22
    mov  x1, x23
    bl   sha512_compress_block
    add  x23, x23, #128
    sub  x24, x24, #128
    b    1b
2:  mov  x9, #128
    sub  x9, x9, x25
    cmp  x24, x9
    csel x2, x24, x9, lo
    add  x0, x22, #72
    add  x0, x0, x25
    mov  x1, x23
    add  x25, x25, x2
    add  x23, x23, x2
    sub  x24, x24, x2
    bl   mem_copy_bytes
    cmp  x25, #128
    b.lo 9f
    mov  x25, #0
    mov  x0, x22
    add  x1, x22, #72
    bl   sha512_compress_block
    b    1b
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

sha512_final:                   // x0 = ctx (wiped), x1 = out64
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    ldr  x9, [x22, #64]
    and  x24, x9, #127
    add  x10, x22, #72
    mov  w11, #0x80
    strb w11, [x10, x24]
    add  x24, x24, #1
    cmp  x24, #112
    b.ls 1f
    add  x0, x10, x24           // no room for the length: one more block
    mov  x1, #128
    sub  x1, x1, x24
    bl   mem_zero_bytes
    mov  x0, x22
    add  x1, x22, #72
    bl   sha512_compress_block
    mov  x24, #0
1:  add  x0, x22, #72
    add  x0, x0, x24
    mov  x1, #120
    sub  x1, x1, x24
    bl   mem_zero_bytes
    ldr  x1, [x22, #64]
    lsl  x1, x1, #3
    add  x0, x22, #192
    bl   write_be64
    mov  x0, x22
    add  x1, x22, #72
    bl   sha512_compress_block
    mov  x9, #0
2:  ldr  x10, [x22, x9]
    rev  x10, x10
    str  x10, [x23, x9]
    add  x9, x9, #8
    cmp  x9, #64
    b.lo 2b
    mov  x0, x22
    mov  x1, #SHA512_CTX
    bl   mem_zero_bytes
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// SHA-512 of one buffer: x0 = msg, x1 = len, x2 = out64
crypto_sha512:
    sub  sp, sp, #256
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    add  x0, sp, #48
    bl   sha512_init
    add  x0, sp, #48
    mov  x1, x22
    mov  x2, x23
    bl   sha512_update
    add  x0, sp, #48
    mov  x1, x24
    bl   sha512_final
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #256
    ret

2:  add  x0, sp, #128
    mov  x1, #256
    bl   mem_zero_bytes
    add  x0, sp, #128
    mov  x1, x22
    mov  x2, x25
    bl   mem_copy_bytes
    add  x9, sp, #128
    mov  w10, #0x80
    strb w10, [x9, x25]

    lsl  x1, x23, #3
    cmp  x25, #112
    b.hs 3f
    add  x0, sp, #(128 + 120)
    bl   write_be64
    add  x0, sp, #64
    add  x1, sp, #128
    bl   sha512_compress_block
    b    4f

3:  add  x0, sp, #(128 + 248)
    bl   write_be64
    add  x0, sp, #64
    add  x1, sp, #128
    bl   sha512_compress_block
    add  x0, sp, #64
    add  x1, sp, #(128 + 128)
    bl   sha512_compress_block

4:  mov  x9, #0
5:  add  x10, sp, #64
    ldr  x11, [x10, x9]
    rev  x11, x11
    stur x11, [x24, #0]
    add  x24, x24, #8
    add  x9, x9, #8
    cmp  x9, #64
    b.lo 5b

    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #400
    ret

// ============================================================================
// 4. GF(2^255 - 19), RFC 7748 X25519 & RFC 8032 Ed25519
//    16 signed 64-bit limbs (128B per field element), zero overflow!
// ============================================================================

// Carry-propagate 16x16-bit limbs mod (2^255 - 19) using BAIFAI bf_fe16_reduce38:
// Input: x0 = gf128_ptr
gf_car25519:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x0
    mov  x9, #0
    mov  x12, #0x10000
1:  ldr  x10, [x22, x9, lsl #3]
    add  x10, x10, x12
    asr  x11, x10, #16          // signed carry c
    and  x10, x10, #0xffff
    str  x10, [x22, x9, lsl #3]
    sub  x11, x11, #1           // c - 1
    cmp  x9, #15
    b.eq 2f
    add  x13, x9, #1
    ldr  x14, [x22, x13, lsl #3]
    add  x14, x14, x11
    str  x14, [x22, x13, lsl #3]
    add  x9, x9, #1
    b    1b
2:  ldr  x0, [x22, #0]
    mov  x1, x11
    invoke fe16_reduce38
    str  x0, [x22, #0]
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Constant-time conditional swap of two 16-limb field elements p (x0) and q (x1) if b (w2) == 1
// Invokes verified BAIFAI bf_fe_ct_select on every limb!
gf_sel25519:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    and  w24, w2, #1
    mov  x25, #0
1:  ldr  x0, [x22, x25, lsl #3] // a
    ldr  x1, [x23, x25, lsl #3] // b
    eor  x9, x0, x1
    stp  x9, x0, [sp, #-16]!
    mov  w2, w24
    invoke fe_ct_select         // returns b if w24==1 else a -> new p[i]
    ldp  x9, x10, [sp], #16
    str  x0, [x22, x25, lsl #3]
    eor  x1, x0, x9             // new q[i] = a ^ b ^ new_p[i]
    str  x1, [x23, x25, lsl #3]
    add  x25, x25, #1
    cmp  x25, #16
    b.lo 1b
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Copy gf element: x0 = dst128, x1 = src128
gf_copy:
    mov  x9, #0
1:  ldr  x10, [x1, x9]
    str  x10, [x0, x9]
    add  x9, x9, #8
    cmp  x9, #128
    b.lo 1b
    ret

// Add: o (x0) = a (x1) + b (x2)
gf_add:
    mov  x9, #0
1:  ldr  x10, [x1, x9]
    ldr  x11, [x2, x9]
    add  x10, x10, x11
    str  x10, [x0, x9]
    add  x9, x9, #8
    cmp  x9, #128
    b.lo 1b
    ret

// Sub: o (x0) = a (x1) - b (x2)
gf_sub:
    mov  x9, #0
1:  ldr  x10, [x1, x9]
    ldr  x11, [x2, x9]
    sub  x10, x10, x11
    str  x10, [x0, x9]
    add  x9, x9, #8
    cmp  x9, #128
    b.lo 1b
    ret

// Mul: o (x0) = a (x1) * b (x2) mod (2^255 - 19) (safe for o == a or o == b)
gf_mul:
    sub  sp, sp, #288
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x22, x0                // dst128
    // t[0..30] at [sp + 32 .. 279] (248 bytes)
    add  x9, sp, #32
    mov  x10, #0
0:  str  xzr, [x9, x10]
    add  x10, x10, #8
    cmp  x10, #256
    b.lo 0b

    mov  x10, #0                // i = 0..15
1:  ldr  x12, [x1, x10, lsl #3] // a[i]
    mov  x11, #0                // j = 0..15
2:  ldr  x13, [x2, x11, lsl #3] // b[j]
    add  x14, x10, x11
    ldr  x15, [x9, x14, lsl #3]
    madd x15, x12, x13, x15
    str  x15, [x9, x14, lsl #3]
    add  x11, x11, #1
    cmp  x11, #16
    b.lo 2b
    add  x10, x10, #1
    cmp  x10, #16
    b.lo 1b

    // Fold t[16..30] into t[0..14] with factor 38 (2^256 == 38 mod 2^255-19)
    mov  x10, #0
    mov  x13, #38
3:  add  x11, x10, #16
    ldr  x12, [x9, x11, lsl #3]
    ldr  x14, [x9, x10, lsl #3]
    madd x14, x12, x13, x14
    str  x14, [x22, x10, lsl #3]
    add  x10, x10, #1
    cmp  x10, #15
    b.lo 3b
    ldr  x14, [x9, #(15 * 8)]
    str  x14, [x22, #(15 * 8)]

    mov  x0, x22
    bl   gf_car25519
    mov  x0, x22
    bl   gf_car25519

    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #288
    ret

// Sqr: o (x0) = a (x1)^2
gf_sqr:
    mov  x2, x1
    b    gf_mul

// Invert: o (x0) = a (x1)^(2^255 - 21) mod (2^255 - 19)
gf_inv25519:
    sub  sp, sp, #176
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    // c[16] at [sp + 48 .. 175]
    mov  x22, x0                // out
    mov  x23, x1                // in a (save copy if out == in!)

    // Copy in -> c, and also keep immutable copy of original a if x22 == x23
    sub  sp, sp, #128           // orig_a at [sp + 0 .. 127], c at [sp + 176 .. 303]
    mov  x0, sp
    mov  x1, x23
    bl   gf_copy
    add  x0, sp, #176
    mov  x1, sp
    bl   gf_copy

    mov  w24, #253
1:  add  x0, sp, #176
    add  x1, sp, #176
    bl   gf_sqr
    cmp  w24, #2
    b.eq 2f
    cmp  w24, #4
    b.eq 2f
    add  x0, sp, #176
    add  x1, sp, #176
    mov  x2, sp
    bl   gf_mul
2:  subs w24, w24, #1
    b.pl 1b

    mov  x0, x22
    add  x1, sp, #176
    bl   gf_copy
    add  sp, sp, #128

    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #176
    ret

// Unpack 32-byte little-endian Curve25519 u-coordinate at x1 into gf128 at x0
gf_unpack25519:
    mov  x9, #0
1:  add  x10, x1, x9, lsl #1
    ldrb w11, [x10, #0]
    ldrb w12, [x10, #1]
    orr  w11, w11, w12, lsl #8
    str  x11, [x0, x9, lsl #3]
    add  x9, x9, #1
    cmp  x9, #16
    b.lo 1b
    ldr  x11, [x0, #(15 * 8)]
    and  x11, x11, #0x7fff
    str  x11, [x0, #(15 * 8)]
    ret

// Canonical pack gf128 at x1 into 32-byte little-endian buffer at x0
gf_pack25519:
    sub  sp, sp, #304
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    // t[16] at [sp + 48 .. 175], m[16] at [sp + 176 .. 303]
    mov  x22, x0                // out32
    add  x0, sp, #48
    mov  x1, x1
    bl   gf_copy

    add  x0, sp, #48
    bl   gf_car25519
    add  x0, sp, #48
    bl   gf_car25519
    add  x0, sp, #48
    bl   gf_car25519

    mov  w23, #2
1:  add  x9, sp, #48            // t
    add  x10, sp, #176          // m
    ldr  x11, [x9, #0]
    mov  x12, #0xffed
    sub  x11, x11, x12
    str  x11, [x10, #0]

    mov  x13, #1
    mov  x15, #0xffff
2:  sub  x14, x13, #1
    ldr  x11, [x10, x14, lsl #3]
    lsr  x11, x11, #16
    and  x11, x11, #1           // borrow
    ldr  x12, [x9, x13, lsl #3]
    sub  x12, x12, x15
    sub  x12, x12, x11
    str  x12, [x10, x13, lsl #3]
    add  x13, x13, #1
    cmp  x13, #15
    b.lo 2b

    ldr  x11, [x10, #(14 * 8)]
    lsr  x11, x11, #16
    and  x11, x11, #1
    ldr  x12, [x9, #(15 * 8)]
    mov  x15, #0x7fff
    sub  x12, x12, x15
    sub  x12, x12, x11
    str  x12, [x10, #(15 * 8)]

    lsr  x11, x12, #16
    and  w11, w11, #1           // b = 1 if underflow (t < p), 0 if t >= p
    mov  x13, #0
3:  and  x14, x12, #0xffff
    ldr  x14, [x10, x13, lsl #3]
    and  x14, x14, #0xffff
    str  x14, [x10, x13, lsl #3]
    add  x13, x13, #1
    cmp  x13, #16
    b.lo 3b

    add  x0, sp, #48
    add  x1, sp, #176
    mov  w2, #1
    sub  w2, w2, w11            // swap in m iff b == 0
    bl   gf_sel25519

    subs w23, w23, #1
    b.ne 1b

    add  x9, sp, #48
    mov  x10, #0
4:  ldr  x11, [x9, x10, lsl #3]
    add  x12, x22, x10, lsl #1
    strb w11, [x12, #0]
    lsr  x11, x11, #8
    strb w11, [x12, #1]
    add  x10, x10, #1
    cmp  x10, #16
    b.lo 4b

    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #304
    ret

// RFC 7748 X25519 Scalar Multiplication:
// Input: x0 = out32, x1 = scalar32, x2 = point32
// Invokes verified BAIFAI bf_x25519_clamp_lo, bf_x25519_clamp_hi, & bf_fe_ct_select!
crypto_x25519:
    sub  sp, sp, #1120
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    // Stack layout:
    //   [sp +  64 ..  95]: z[32] clamped scalar
    //   [sp +  96 .. 223]: x (unpacked point)
    //   [sp + 224 .. 351]: a
    //   [sp + 352 .. 479]: b
    //   [sp + 480 .. 607]: c
    //   [sp + 608 .. 735]: d
    //   [sp + 736 .. 863]: e
    //   [sp + 864 .. 991]: f
    //   [sp + 992 ..1119]: _121665 ([0xdb41, 1, 0..0])
    mov  x22, x0                // out32
    mov  x23, x2                // point32

    // Clamp scalar[0..31] using verified BAIFAI bf_x25519_clamp_lo & bf_x25519_clamp_hi
    ldur x0, [x1, #0]
    ldur x24, [x1, #8]
    ldur x25, [x1, #16]
    str  x1, [sp, #48]
    invoke x25519_clamp_lo
    str  x0, [sp, #64]
    stp  x24, x25, [sp, #72]
    ldr  x1, [sp, #48]
    ldur x0, [x1, #24]
    invoke x25519_clamp_hi
    str  x0, [sp, #88]

    // Unpack point -> x
    add  x0, sp, #96
    mov  x1, x23
    bl   gf_unpack25519

    // Zero a, c, d, _121665; set a[0]=1, d[0]=1, b=x, _121665=[0xdb41, 1]
    add  x0, sp, #224
    mov  x1, #896
    bl   mem_zero_bytes

    mov  x9, #1
    str  x9, [sp, #224]         // a[0] = 1
    str  x9, [sp, #608]         // d[0] = 1
    mov  x10, #0xdb41
    str  x10, [sp, #992]        // _121665[0] = 0xdb41
    str  x9,  [sp, #1000]       // _121665[1] = 1
    add  x0, sp, #352           // b = x
    add  x1, sp, #96
    bl   gf_copy

    // Constant-time Montgomery ladder i = 254 down to 0
    mov  w24, #254
1:  lsr  w9, w24, #3
    add  x10, sp, #64
    ldrb w10, [x10, x9]
    and  w9, w24, #7
    lsr  w25, w10, w9
    and  w25, w25, #1           // r = bit i

    add  x0, sp, #224           // a
    add  x1, sp, #352           // b
    mov  w2, w25
    bl   gf_sel25519
    add  x0, sp, #480           // c
    add  x1, sp, #608           // d
    mov  w2, w25
    bl   gf_sel25519

    add  x0, sp, #736           // e = a + c
    add  x1, sp, #224
    add  x2, sp, #480
    bl   gf_add
    add  x0, sp, #224           // a = a - c
    add  x1, sp, #224
    add  x2, sp, #480
    bl   gf_sub
    add  x0, sp, #480           // c = b + d
    add  x1, sp, #352
    add  x2, sp, #608
    bl   gf_add
    add  x0, sp, #352           // b = b - d
    add  x1, sp, #352
    add  x2, sp, #608
    bl   gf_sub

    add  x0, sp, #608           // d = e^2
    add  x1, sp, #736
    bl   gf_sqr
    add  x0, sp, #864           // f = a^2
    add  x1, sp, #224
    bl   gf_sqr
    add  x0, sp, #224           // a = c * a
    add  x1, sp, #480
    add  x2, sp, #224
    bl   gf_mul
    add  x0, sp, #480           // c = b * e
    add  x1, sp, #352
    add  x2, sp, #736
    bl   gf_mul

    add  x0, sp, #736           // e = a + c
    add  x1, sp, #224
    add  x2, sp, #480
    bl   gf_add
    add  x0, sp, #224           // a = a - c
    add  x1, sp, #224
    add  x2, sp, #480
    bl   gf_sub
    add  x0, sp, #352           // b = a^2
    add  x1, sp, #224
    bl   gf_sqr
    add  x0, sp, #480           // c = d - f
    add  x1, sp, #608
    add  x2, sp, #864
    bl   gf_sub

    add  x0, sp, #224           // a = c * 121665
    add  x1, sp, #480
    add  x2, sp, #992
    bl   gf_mul
    add  x0, sp, #224           // a = a + d
    add  x1, sp, #224
    add  x2, sp, #608
    bl   gf_add
    add  x0, sp, #480           // c = c * a
    add  x1, sp, #480
    add  x2, sp, #224
    bl   gf_mul
    add  x0, sp, #224           // a = d * f
    add  x1, sp, #608
    add  x2, sp, #864
    bl   gf_mul
    add  x0, sp, #608           // d = b * x
    add  x1, sp, #352
    add  x2, sp, #96
    bl   gf_mul
    add  x0, sp, #352           // b = e^2
    add  x1, sp, #736
    bl   gf_sqr

    add  x0, sp, #224
    add  x1, sp, #352
    mov  w2, w25
    bl   gf_sel25519
    add  x0, sp, #480
    add  x1, sp, #608
    mov  w2, w25
    bl   gf_sel25519

    subs w24, w24, #1
    b.pl 1b

    add  x0, sp, #480
    add  x1, sp, #480
    bl   gf_inv25519
    add  x0, sp, #224
    add  x1, sp, #224
    add  x2, sp, #480
    bl   gf_mul
    mov  x0, x22
    add  x1, sp, #224
    bl   gf_pack25519

    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1120
    ret

// X25519 Basepoint (u = 9): x0 = out32, x1 = scalar32
crypto_x25519_base:
    sub  sp, sp, #48
    stp  x29, x30, [sp, #0]
    stp  xzr, xzr, [sp, #16]
    stp  xzr, xzr, [sp, #32]
    mov  w9, #9
    strb w9, [sp, #16]
    add  x2, sp, #16
    bl   crypto_x25519
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #48
    ret

// --- RFC 8032 Ed25519 Extended Twisted Edwards Arithmetic ---
// Unified point addition P (x0 = 4*gf128 = 512B) = P + Q (x1 = 512B)
ed25519_add:
    sub  sp, sp, #1088
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    mov  x22, x0                // P: X1=+0, Y1=+128, Z1=+256, T1=+384
    mov  x23, x1                // Q: X2=+0, Y2=+128, Z2=+256, T2=+384
    // Scratch gf128s:
    //   a = sp+64, b = sp+192, c = sp+320, dd = sp+448,
    //   e = sp+576, f = sp+704, g = sp+832, h = sp+960

    // e = Y1 - X1, f = Y2 - X2 -> a = e * f
    add  x0, sp, #576
    add  x1, x22, #128
    mov  x2, x22
    bl   gf_sub
    add  x0, sp, #704
    add  x1, x23, #128
    mov  x2, x23
    bl   gf_sub
    add  x0, sp, #64            // a
    add  x1, sp, #576
    add  x2, sp, #704
    bl   gf_mul

    // e = Y1 + X1, f = Y2 + X2 -> b = e * f
    add  x0, sp, #576
    add  x1, x22, #128
    mov  x2, x22
    bl   gf_add
    add  x0, sp, #704
    add  x1, x23, #128
    mov  x2, x23
    bl   gf_add
    add  x0, sp, #192           // b
    add  x1, sp, #576
    add  x2, sp, #704
    bl   gf_mul

    // c = (T1 * T2) * D2
    add  x0, sp, #320
    add  x1, x22, #384
    add  x2, x23, #384
    bl   gf_mul
    add  x0, sp, #320
    add  x1, sp, #320
    addr x2, tbl_ed25519_d2
    bl   gf_mul

    // dd = 2 * (Z1 * Z2)
    add  x0, sp, #448
    add  x1, x22, #256
    add  x2, x23, #256
    bl   gf_mul
    add  x0, sp, #448
    add  x1, sp, #448
    add  x2, sp, #448
    bl   gf_add

    // e = b - a, f = dd - c, g = dd + c, h = b + a
    add  x0, sp, #576           // e
    add  x1, sp, #192
    add  x2, sp, #64
    bl   gf_sub
    add  x0, sp, #704           // f
    add  x1, sp, #448
    add  x2, sp, #320
    bl   gf_sub
    add  x0, sp, #832           // g
    add  x1, sp, #448
    add  x2, sp, #320
    bl   gf_add
    add  x0, sp, #960           // h
    add  x1, sp, #192
    add  x2, sp, #64
    bl   gf_add

    // X3 = e * f, Y3 = g * h, Z3 = f * g, T3 = e * h
    mov  x0, x22
    add  x1, sp, #576
    add  x2, sp, #704
    bl   gf_mul
    add  x0, x22, #128
    add  x1, sp, #832
    add  x2, sp, #960
    bl   gf_mul
    add  x0, x22, #256
    add  x1, sp, #704
    add  x2, sp, #832
    bl   gf_mul
    add  x0, x22, #384
    add  x1, sp, #576
    add  x2, sp, #960
    bl   gf_mul

    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1088
    ret

// Constant-time conditional swap of two 512B Edwards points P (x0) and Q (x1) on bit w2
ed25519_cswap:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  w24, w2

    mov  x0, x22
    mov  x1, x23
    mov  w2, w24
    bl   gf_sel25519
    add  x0, x22, #128
    add  x1, x23, #128
    mov  w2, w24
    bl   gf_sel25519
    add  x0, x22, #256
    add  x1, x23, #256
    mov  w2, w24
    bl   gf_sel25519
    add  x0, x22, #384
    add  x1, x23, #384
    mov  w2, w24
    bl   gf_sel25519

    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Compute compressed 32-byte Ed25519 point [s]B:
// Input: x0 = out32, x1 = scalar32 (little-endian)
ed25519_scalarbase:
    sub  sp, sp, #1472
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    // P (512B) at [sp + 64 .. 575], Q (512B) at [sp + 576 .. 1087]
    // zinv/tx/ty (3*128B) at [sp + 1088 .. 1471]
    mov  x22, x0                // out32
    mov  x23, x1                // scalar32

    // Initialize P = (0, 1, 1, 0), Q = (GX, GY, 1, GX*GY)
    add  x0, sp, #64
    mov  x1, #1024
    bl   mem_zero_bytes
    mov  x9, #1
    str  x9, [sp, #(64 + 128)]  // P.Y[0] = 1
    str  x9, [sp, #(64 + 256)]  // P.Z[0] = 1

    add  x0, sp, #576
    addr x1, tbl_ed25519_gx
    bl   gf_copy
    add  x0, sp, #(576 + 128)
    addr x1, tbl_ed25519_gy
    bl   gf_copy
    mov  x9, #1
    str  x9, [sp, #(576 + 256)] // Q.Z[0] = 1
    add  x0, sp, #(576 + 384)
    add  x1, sp, #576
    add  x2, sp, #(576 + 128)
    bl   gf_mul                 // Q.T = GX * GY

    // Constant-time Montgomery ladder i = 255 down to 0
    mov  w24, #255
1:  lsr  w9, w24, #3
    ldrb w10, [x23, x9]
    and  w9, w24, #7
    lsr  w25, w10, w9
    and  w25, w25, #1

    add  x0, sp, #64
    add  x1, sp, #576
    mov  w2, w25
    bl   ed25519_cswap

    add  x0, sp, #576           // Q = Q + P
    add  x1, sp, #64
    bl   ed25519_add
    add  x0, sp, #64            // P = P + P
    add  x1, sp, #64
    bl   ed25519_add

    add  x0, sp, #64
    add  x1, sp, #576
    mov  w2, w25
    bl   ed25519_cswap

    subs w24, w24, #1
    b.pl 1b

    // Pack P: zinv = inv(P.Z), x = P.X * zinv, y = P.Y * zinv, out = pack(y) | ((pack(x)[0] & 1) << 7)
    add  x0, sp, #1088          // zinv
    add  x1, sp, #(64 + 256)
    bl   gf_inv25519

    add  x0, sp, #1216          // tx = P.X * zinv
    add  x1, sp, #64
    add  x2, sp, #1088
    bl   gf_mul

    add  x0, sp, #1344          // ty = P.Y * zinv
    add  x1, sp, #(64 + 128)
    add  x2, sp, #1088
    bl   gf_mul

    add  x0, sp, #1088          // scratch 32B packed x
    add  x1, sp, #1216
    bl   gf_pack25519
    ldrb w24, [sp, #1088]
    and  w24, w24, #1           // parity of x

    mov  x0, x22                // pack y into out32
    add  x1, sp, #1344
    bl   gf_pack25519
    ldrb w9, [x22, #31]
    orr  w9, w9, w24, lsl #7
    strb w9, [x22, #31]

    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1472
    ret

// Reduce 64 signed 64-bit byte-limbs x[0..63] at x1 modulo Ed25519 group order L into out32 at x0:
ed25519_modL:
    addr x9, tbl_ed25519_L      // L_ARR[0..31] (bytes)
    mov  x10, #63               // i = 63 down to 32
1:  mov  x11, #0                // carry = 0
    sub  x12, x10, #32          // j = i - 32
    sub  x13, x10, #12          // stop = i - 12
    ldr  x14, [x1, x10, lsl #3] // x[i]
    lsl  x14, x14, #4           // 16 * x[i]
2:  sub  x15, x12, x10
    add  x15, x15, #32          // j - (i - 32)
    ldrb w16, [x9, x15]         // L[j - (i - 32)]
    ldr  x17, [x1, x12, lsl #3] // x[j]
    add  x17, x17, x11
    msub x17, x14, x16, x17     // x[j] + carry - 16*x[i]*L[...]
    add  x11, x17, #128
    asr  x11, x11, #8           // carry = (x[j] + 128) >> 8
    sub  x17, x17, x11, lsl #8
    str  x17, [x1, x12, lsl #3]
    add  x12, x12, #1
    cmp  x12, x13
    b.lo 2b

    ldr  x17, [x1, x13, lsl #3]
    add  x17, x17, x11
    str  x17, [x1, x13, lsl #3]
    str  xzr, [x1, x10, lsl #3]
    sub  x10, x10, #1
    cmp  x10, #32
    b.hs 1b

    mov  x11, #0                // carry = 0
    ldr  x14, [x1, #(31 * 8)]
    asr  x14, x14, #4           // x[31] >> 4
    mov  x12, #0
3:  ldrb w16, [x9, x12]
    ldr  x17, [x1, x12, lsl #3]
    add  x17, x17, x11
    msub x17, x14, x16, x17
    asr  x11, x17, #8
    and  x17, x17, #255
    str  x17, [x1, x12, lsl #3]
    add  x12, x12, #1
    cmp  x12, #32
    b.lo 3b

    mov  x12, #0
4:  ldrb w16, [x9, x12]
    ldr  x17, [x1, x12, lsl #3]
    msub x17, x11, x16, x17
    str  x17, [x1, x12, lsl #3]
    add  x12, x12, #1
    cmp  x12, #32
    b.lo 4b

    mov  x12, #0
5:  ldr  x17, [x1, x12, lsl #3]
    strb w17, [x0, x12]
    asr  x11, x17, #8
    add  x13, x12, #1
    ldr  x16, [x1, x13, lsl #3]
    add  x16, x16, x11
    str  x16, [x1, x13, lsl #3]
    add  x12, x12, #1
    cmp  x12, #32
    b.lo 5b
    ret

// Derive Ed25519 expanded secret (64B) & 32B public key from 32B seed:
// Input: x0 = seed32_ptr, x1 = exp64_out, x2 = pub32_out
crypto_ed25519_keypair:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x1                // exp64_out
    mov  x23, x2                // pub32_out

    mov  x1, #32
    mov  x2, x22
    bl   crypto_sha512

    ldrb w9, [x22, #0]
    and  w9, w9, #248
    strb w9, [x22, #0]
    ldrb w9, [x22, #31]
    and  w9, w9, #63
    orr  w9, w9, #64
    strb w9, [x22, #31]

    mov  x0, x23
    mov  x1, x22
    bl   ed25519_scalarbase

    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// SHA-512 context at x0 -> its digest mod L in out32 at x1. The context is wiped.
ed25519_hash_scalar:
    sub  sp, sp, #608
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    // [sp + 32 .. 95] digest, [sp + 96 .. 607] 64 limbs for modL
    mov  x22, x1
    add  x1, sp, #32
    bl   sha512_final
    mov  x9, #0
1:  add  x10, sp, #32
    ldrb w11, [x10, x9]
    add  x12, sp, #96
    str  x11, [x12, x9, lsl #3]
    add  x9, x9, #1
    cmp  x9, #64
    b.lo 1b
    mov  x0, x22
    add  x1, sp, #96
    bl   ed25519_modL
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #608
    ret

// RFC 8032 Ed25519 signature over prefix || msg, hashed as a stream so no length can overrun a buffer:
// x0 = exp64 (a || hash prefix), x1 = pub32, x2 = message prefix, x3 = its length, x4 = msg, x5 = msg_len, x6 = sig64 out
ed25519_sign_parts:
    sub  sp, sp, #896
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // [sp + 80 .. 111] r, [sp + 112 .. 143] k, [sp + 144 .. 351] SHA-512 context, [sp + 352 .. 863] limbs
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    mov  x25, x3
    mov  x26, x4
    mov  x27, x5
    mov  x28, x6

    // 1. r = SHA512(hash prefix || message) mod L
    add  x0, sp, #144
    bl   sha512_init
    add  x0, sp, #144
    add  x1, x22, #32
    mov  x2, #32
    bl   sha512_update
    add  x0, sp, #144
    mov  x1, x24
    mov  x2, x25
    bl   sha512_update
    add  x0, sp, #144
    mov  x1, x26
    mov  x2, x27
    bl   sha512_update
    add  x0, sp, #144
    add  x1, sp, #80
    bl   ed25519_hash_scalar

    // 2. R = [r]B -> sig[0..31]
    mov  x0, x28
    add  x1, sp, #80
    bl   ed25519_scalarbase

    // 3. k = SHA512(R || pub || message) mod L
    add  x0, sp, #144
    bl   sha512_init
    add  x0, sp, #144
    mov  x1, x28
    mov  x2, #32
    bl   sha512_update
    add  x0, sp, #144
    mov  x1, x23
    mov  x2, #32
    bl   sha512_update
    add  x0, sp, #144
    mov  x1, x24
    mov  x2, x25
    bl   sha512_update
    add  x0, sp, #144
    mov  x1, x26
    mov  x2, x27
    bl   sha512_update
    add  x0, sp, #144
    add  x1, sp, #112
    bl   ed25519_hash_scalar

    // 4. S = (r + k * a) mod L -> sig[32..63]
    add  x12, sp, #352
    mov  x9, #0
3:  add  x10, sp, #80
    ldrb w11, [x10, x9]
    str  x11, [x12, x9, lsl #3] // x[0..31] = r[0..31]
    add  x13, x9, #32
    str  xzr, [x12, x13, lsl #3]
    add  x9, x9, #1
    cmp  x9, #32
    b.lo 3b

    mov  x9, #0                 // i = 0..31
4:  add  x10, sp, #112
    ldrb w13, [x10, x9]         // k[i]
    mov  x11, #0                // j = 0..31
5:  ldrb w14, [x22, x11]        // a[j]
    add  x15, x9, x11
    ldr  x16, [x12, x15, lsl #3]
    madd x16, x13, x14, x16
    str  x16, [x12, x15, lsl #3]
    add  x11, x11, #1
    cmp  x11, #32
    b.lo 5b
    add  x9, x9, #1
    cmp  x9, #32
    b.lo 4b

    add  x0, x28, #32
    add  x1, sp, #352
    bl   ed25519_modL

    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #896
    b    crypto_scrub_stack

// Ed25519 signature over one message: x0 = exp64, x1 = pub32, x2 = msg, x3 = msg_len, x4 = sig64 out
crypto_ed25519_sign:
    mov  x6, x4
    mov  x5, x3
    mov  x4, x2
    mov  x3, #0
    b    ed25519_sign_parts

#include "p256.S"

// ============================================================================
// 5. Boot Cryptographic Power-On Self-Test (POST) & Ephemeral TLS 1.3 Cert Init
// ============================================================================

// Where the CPU has PSTATE.DIT, make data-independent timing architectural rather than customary. The bit is lost with every
// return from EL0 (el0_leave sets it again) and may be lost in firmware (the TLS entry point sets it again). Changes x9 only.
crypto_dit_on:
    mrs  x9, id_aa64pfr0_el1
    ubfx x9, x9, #48, #4
    cbz  x9, 1f
    .inst 0xd503415f            // msr dit, #1
1:  ret

// Power-on self-test of every primitive against published vectors. Returns x0 = 1, or 0 when a test fails (the machine then
// does not serve). The keys of the machine are the program's, which hands over the one for TLS (prog_identity).
crypto_boot_init:
    sub  sp, sp, #256
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  wzr, [x19, #ST_CRYPTO_POST_OK]

    bl   crypto_dit_on
    // RFC 6234 SHA-256("abc")
    addr x0, str_post_abc
    mov  x1, #3
    add  x2, sp, #64
    bl   crypto_sha256
    add  x0, sp, #64
    addr x1, tbl_post_sha256_abc
    bl   crypto_eq32
    cbz  x0, 8f

    // ChaCha20-Poly1305: seal against a known answer, open, and refuse a changed bit
    add  x0, sp, #64            // key = the digest above
    addr x1, tbl_zeros32
    addr x2, str_post_abc
    mov  x3, #3
    addr x4, tbl_post_sha256_abc
    mov  x5, #16
    add  x6, sp, #128
    bl   crypto_aead_seal
    add  x0, sp, #128
    addr x1, tbl_post_aead
    bl   crypto_eq32
    cbz  x0, 8f
    mov  w22, #0
2:  add  x0, sp, #64
    addr x1, tbl_zeros32
    addr x2, str_post_abc
    mov  x3, #3
    add  x4, sp, #128
    mov  x5, #32
    add  x6, sp, #192
    bl   crypto_aead_open
    eor  w0, w0, #1
    cmp  w0, w22                // accepted the first time, refused the second
    b.ne 8f
    cbnz w22, 3f
    add  x0, sp, #192
    addr x1, tbl_post_sha256_abc
    bl   crypto_eq16
    cbz  x0, 8f
    ldrb w9, [sp, #128]
    eor  w9, w9, #1
    strb w9, [sp, #128]
    mov  w22, #1
    b    2b

3:  // RFC 6979 A.2.5: public key, and the deterministic signature of "test"
    addr x0, tbl_post_p256_d
    add  x1, sp, #128
    bl   crypto_p256_pubkey
    cbz  w0, 8f
    add  x0, sp, #129
    addr x1, tbl_post_p256_qx
    bl   crypto_eq32
    cbz  x0, 8f
    add  x0, sp, #161
    addr x1, tbl_post_p256_qy
    bl   crypto_eq32
    cbz  x0, 8f
    addr x0, tbl_post_p256_d
    addr x1, str_post_test
    mov  x2, #4
    add  x3, sp, #128
    mov  x4, #0
    mov  x5, #0
    bl   ecdsa_p256_sign
    cmp  w0, #(tbl_post_p256_sig_end - tbl_post_p256_sig)
    b.ne 8f
    add  x0, sp, #128
    addr x1, tbl_post_p256_sig
    mov  x2, #(tbl_post_p256_sig_end - tbl_post_p256_sig)
    bl   mem_eq
    cbz  w0, 8f

    // RFC 7748 5.2 X25519, and an RFC 8032 7.1 Ed25519 public key
    add  x0, sp, #128
    addr x1, tbl_post_x25519_k
    addr x2, tbl_post_x25519_u
    bl   crypto_x25519
    add  x0, sp, #128
    addr x1, tbl_post_x25519_out
    bl   crypto_eq32
    cbz  x0, 8f
    addr x0, tbl_post_ed25519_seed
    add  x1, sp, #160
    add  x2, sp, #128
    bl   crypto_ed25519_keypair
    add  x0, sp, #128
    addr x1, tbl_post_ed25519_pub
    bl   crypto_eq32
    cbz  x0, 8f

    // The generator never repeats itself
    add  x0, sp, #64
    mov  x1, #32
    bl   crypto_random
    add  x0, sp, #96
    mov  x1, #32
    bl   crypto_random
    add  x0, sp, #64
    add  x1, sp, #96
    bl   crypto_eq32
    cbnz x0, 8f

    mov  w9, #1
    str  w9, [x19, #ST_CRYPTO_POST_OK]
    mov  x22, #1
    b    9f
8:  mov  x22, #0
9:  add  x0, sp, #32
    mov  x1, #224
    bl   mem_zero_bytes
    mov  x0, x22
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #256
    b    crypto_scrub_stack

#include "tls13.S"

// ============================================================================
// Read-Only RFC Cryptographic Tables & X.509v3 Zero-Key ASN.1 DER Template
// ============================================================================
.section .rodata.boot,"a"
.balign 8

tbl_zeros32:
    .zero 32

// SHA-256("") = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
tbl_sha256_empty:
    .byte 0xe3,0xb0,0xc4,0x42,0x98,0xfc,0x1c,0x14,0x9a,0xfb,0xf4,0xc8,0x99,0x6f,0xb9,0x24
    .byte 0x27,0xae,0x41,0xe4,0x64,0x9b,0x93,0x4c,0xa4,0x95,0x99,0x1b,0x78,0x52,0xb8,0x55

// SHA-256("abc") = ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
tbl_post_sha256_abc:
    .byte 0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23
    .byte 0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad

.balign 4
tbl_sha256_h0:
    .word 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a
    .word 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19

tbl_sha256_k:
    .word 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
    .word 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
    .word 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
    .word 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
    .word 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
    .word 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
    .word 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
    .word 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2

.balign 8
tbl_sha512_h0:
    .quad 0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1
    .quad 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179

tbl_sha512_k:
    .quad 0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc
    .quad 0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118
    .quad 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2
    .quad 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694
    .quad 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65
    .quad 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5
    .quad 0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4
    .quad 0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70
    .quad 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df
    .quad 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b
    .quad 0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30
    .quad 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8
    .quad 0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8
    .quad 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3
    .quad 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec
    .quad 0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b
    .quad 0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178
    .quad 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b
    .quad 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c
    .quad 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817

tbl_ed25519_d2:
    .quad 0xf159, 0x26b2, 0x9b94, 0xebd6, 0xb156, 0x8283, 0x149a, 0x00e0
    .quad 0xd130, 0xeef3, 0x80f2, 0x198e, 0xfce7, 0x56df, 0xd9dc, 0x2406

tbl_ed25519_gx:
    .quad 0xd51a, 0x8f25, 0x2d60, 0xc956, 0xa7b2, 0x9525, 0xc760, 0x692c
    .quad 0xdc5c, 0xfdd6, 0xe231, 0xc0a4, 0x53fe, 0xcd6e, 0x36d3, 0x2169

tbl_ed25519_gy:
    .quad 0x6658, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666
    .quad 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666

tbl_ed25519_L:
    .byte 0xed,0xd3,0xf5,0x5c,0x1a,0x63,0x12,0x58,0xd6,0x9c,0xf7,0xa2,0xde,0xf9,0xde,0x14
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x10

// Self-test vectors
str_post_abc:
    .ascii "abc"
str_post_test:
    .ascii "test"
tbl_post_aead:                  // key = SHA-256("abc"), nonce 0, aad "abc", text = the key's first 16 bytes
    .byte 0x96,0x08,0x1f,0x93,0xdb,0x62,0x23,0x99,0x40,0x0f,0x7a,0xee,0xfe,0x89,0x94,0x00
    .byte 0x37,0x44,0x89,0xad,0x68,0xb9,0x80,0xea,0x24,0x2b,0xb0,0x5c,0x3c,0x99,0xa3,0xa7
tbl_post_x25519_k:              // RFC 7748 5.2, first vector
    .byte 0xa5,0x46,0xe3,0x6b,0xf0,0x52,0x7c,0x9d,0x3b,0x16,0x15,0x4b,0x82,0x46,0x5e,0xdd
    .byte 0x62,0x14,0x4c,0x0a,0xc1,0xfc,0x5a,0x18,0x50,0x6a,0x22,0x44,0xba,0x44,0x9a,0xc4
tbl_post_x25519_u:
    .byte 0xe6,0xdb,0x68,0x67,0x58,0x30,0x30,0xdb,0x35,0x94,0xc1,0xa4,0x24,0xb1,0x5f,0x7c
    .byte 0x72,0x66,0x24,0xec,0x26,0xb3,0x35,0x3b,0x10,0xa9,0x03,0xa6,0xd0,0xab,0x1c,0x4c
tbl_post_x25519_out:
    .byte 0xc3,0xda,0x55,0x37,0x9d,0xe9,0xc6,0x90,0x8e,0x94,0xea,0x4d,0xf2,0x8d,0x08,0x4f
    .byte 0x32,0xec,0xcf,0x03,0x49,0x1c,0x71,0xf7,0x54,0xb4,0x07,0x55,0x77,0xa2,0x85,0x52
tbl_post_ed25519_seed:          // RFC 8032 7.1, test 1
    .byte 0x9d,0x61,0xb1,0x9d,0xef,0xfd,0x5a,0x60,0xba,0x84,0x4a,0xf4,0x92,0xec,0x2c,0xc4
    .byte 0x44,0x49,0xc5,0x69,0x7b,0x32,0x69,0x19,0x70,0x3b,0xac,0x03,0x1c,0xae,0x7f,0x60
tbl_post_ed25519_pub:
    .byte 0xd7,0x5a,0x98,0x01,0x82,0xb1,0x0a,0xb7,0xd5,0x4b,0xfe,0xd3,0xc9,0x64,0x07,0x3a
    .byte 0x0e,0xe1,0x72,0xf3,0xda,0xa6,0x23,0x25,0xaf,0x02,0x1a,0x68,0xf7,0x07,0x51,0x1a
// Labels that keep one draw of the generator from ever serving two purposes

tbl_x509_p256_sigalg:
    .byte 0x30,0x0a,0x06,0x08,0x2a,0x86,0x48,0xce,0x3d,0x04,0x03,0x02

// Zero-key ASN.1 DER X.509v3 ECDSA-P256 TBSCertificate Template (373B; serial=+11..30, pub65=+205..269, <398d validity, SAN)
tbl_x509_p256_tbs_tmpl:
    .byte 0x30,0x82,0x01,0x71,0xa0,0x03,0x02,0x01,0x02,0x02,0x14,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x30
    .byte 0x0a,0x06,0x08,0x2a,0x86,0x48,0xce,0x3d,0x04,0x03,0x02,0x30,0x32,0x31,0x1b,0x30
    .byte 0x19,0x06,0x03,0x55,0x04,0x03,0x0c,0x12,0x61,0x64,0x61,0x6d,0x61,0x6e,0x74,0x2e
    .byte 0x62,0x61,0x69,0x66,0x61,0x69,0x2e,0x64,0x65,0x76,0x31,0x13,0x30,0x11,0x06,0x03
    .byte 0x55,0x04,0x0a,0x0c,0x0a,0x41,0x64,0x61,0x6d,0x61,0x6e,0x74,0x20,0x4f,0x53,0x30
    .byte 0x1e,0x17,0x0d,0x32,0x36,0x31,0x32,0x32,0x33,0x30,0x34,0x32,0x34,0x34,0x32,0x5a
    .byte 0x17,0x0d,0x32,0x37,0x31,0x32,0x32,0x33,0x30,0x34,0x32,0x34,0x34,0x32,0x5a,0x30
    .byte 0x32,0x31,0x1b,0x30,0x19,0x06,0x03,0x55,0x04,0x03,0x0c,0x12,0x61,0x64,0x61,0x6d
    .byte 0x61,0x6e,0x74,0x2e,0x62,0x61,0x69,0x66,0x61,0x69,0x2e,0x64,0x65,0x76,0x31,0x13
    .byte 0x30,0x11,0x06,0x03,0x55,0x04,0x0a,0x0c,0x0a,0x41,0x64,0x61,0x6d,0x61,0x6e,0x74
    .byte 0x20,0x4f,0x53,0x30,0x59,0x30,0x13,0x06,0x07,0x2a,0x86,0x48,0xce,0x3d,0x02,0x01
    .byte 0x06,0x08,0x2a,0x86,0x48,0xce,0x3d,0x03,0x01,0x07,0x03,0x42,0x00,0x04,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0xa3,0x65
    .byte 0x30,0x63,0x30,0x0c,0x06,0x03,0x55,0x1d,0x13,0x01,0x01,0xff,0x04,0x02,0x30,0x00
    .byte 0x30,0x0e,0x06,0x03,0x55,0x1d,0x0f,0x01,0x01,0xff,0x04,0x04,0x03,0x02,0x07,0x80
    .byte 0x30,0x13,0x06,0x03,0x55,0x1d,0x25,0x04,0x0c,0x30,0x0a,0x06,0x08,0x2b,0x06,0x01
    .byte 0x05,0x05,0x07,0x03,0x01,0x30,0x2e,0x06,0x03,0x55,0x1d,0x11,0x04,0x27,0x30,0x25
    .byte 0x82,0x12,0x61,0x64,0x61,0x6d,0x61,0x6e,0x74,0x2e,0x62,0x61,0x69,0x66,0x61,0x69
    .byte 0x2e,0x64,0x65,0x76,0x82,0x09,0x6c,0x6f,0x63,0x61,0x6c,0x68,0x6f,0x73,0x74,0x87
    .byte 0x04,0x7f,0x00,0x00,0x01

.section .text.boot,"ax"

// --- the generator that every key, nonce and token comes from. metal/uefi.bfc seeds it while the firmware is there. ---
.equ ENT_RNDR_TRIES,        1024            // attempts per RNDR word

// Fill x0[0..x1) with random bytes. Clobbers x0-x17.
// ChaCha20 with fast key erasure: the first 32 bytes of each keystream replace the key before any output leaves, so
// memory read later says nothing about earlier output. Each call also mixes in RNDR where the CPU has it. Without a
// seed the machine stops: there is no predictable fallback.
crypto_random:
    sub  sp, sp, #160
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    // [sp + 40 .. 51] zero nonce, [sp + 64 .. 127] keystream block or RNDR words, [sp + 128 .. 159] this call's key
    ldr  w9, [x19, #ST_DRBG_READY]
    cmp  w9, #1
    b.ne crypto_random_halt
    mov  x22, x0
    mov  x23, x1

    add  x0, sp, #64
    mov  x1, #32
    bl   ent_rndr
    cbz  w0, 1f
    add  x0, sp, #64
    mov  x1, #32
    bl   crypto_random_mix

1:  mov  x1, #ST_DRBG_KEY
    add  x1, x19, x1
    ldp  x9, x10, [x1, #0]
    stp  x9, x10, [sp, #128]
    ldp  x9, x10, [x1, #16]
    stp  x9, x10, [sp, #144]
    stp  xzr, xzr, [sp, #40]
    mov  w24, #0
    bl   random_block
    mov  x9, #ST_DRBG_KEY
    add  x9, x19, x9
    ldp  x10, x11, [sp, #64]
    stp  x10, x11, [x9, #0]
    ldp  x10, x11, [sp, #80]
    stp  x10, x11, [x9, #16]
    add  x1, sp, #96            // the block's other half is output
    mov  x2, #32
2:  cmp  x23, x2
    csel x2, x23, x2, lo
    mov  x0, x22
    add  x22, x22, x2
    sub  x23, x23, x2
    bl   mem_copy_bytes
    cbz  x23, 3f
    add  w24, w24, #1
    bl   random_block
    add  x1, sp, #64
    mov  x2, #64
    b    2b

3:  add  x0, sp, #64
    mov  x1, #96
    bl   mem_zero_bytes
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #160
    b    crypto_scrub_stack

random_block:                   // on crypto_random's frame: keystream block w24
    add  x0, sp, #128
    mov  w1, w24
    add  x2, sp, #40
    add  x3, sp, #64
    b    crypto_chacha20_block

// Mix x0[0..x1) into the generator: key = HMAC(key, data). Never lowers what the key already holds.
crypto_random_mix:
    mov  x3, x1
    mov  x2, x0
    mov  x0, #ST_DRBG_KEY
    add  x0, x19, x0
    mov  x1, #32
    mov  x4, x0
    b    crypto_hmac_sha256

crypto_random_halt:
    addr x0, str_ent_halt
    bl   uart_puts
    b    cpu_halt

// A 32-byte secret for one purpose: x0 = label, x1 = label length, x2 = out32. out = HMAC(fresh 32 random bytes, label)
crypto_random_key:
    sub  sp, sp, #80
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    add  x0, sp, #48
    mov  x1, #32
    bl   crypto_random
    add  x0, sp, #48
    mov  x1, #32
    mov  x2, x22
    mov  x3, x23
    mov  x4, x24
    bl   crypto_hmac_sha256
    stp  xzr, xzr, [sp, #48]
    stp  xzr, xzr, [sp, #64]
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #80
    b    crypto_scrub_stack

// Fill x0[0..x1) (a multiple of 8) from RNDRRS, falling back to RNDR per word.
// Returns w0 = 1, or 0 when the CPU has no such instructions or they keep failing.
ent_rndr:
    mrs  x9, id_aa64isar0_el1
    lsr  x9, x9, #60
    cbz  x9, 8f
1:  cbz  x1, 7f
    mov  w10, #ENT_RNDR_TRIES
2:  .inst 0xd53b242b            // mrs x11, RNDRRS; Z is set when no number was available
    b.ne 3f
    .inst 0xd53b240b            // mrs x11, RNDR
    b.ne 3f
    yield
    subs w10, w10, #1
    b.ne 2b
    b    8f
3:  str  x11, [x0], #8
    sub  x1, x1, #8
    b    1b
7:  mov  x11, #0
    mov  w0, #1
    ret
8:  mov  w0, #0
    ret

.section .rodata.boot,"a"
str_ent_halt:
    .asciz "[ENTROPY] generator used before it was seeded: halted\r\n"
.section .text.boot,"ax"
