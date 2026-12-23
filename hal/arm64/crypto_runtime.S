// ============================================================================
// Adamant OS 1.0 — Pure-AArch64 + Verified-BAIFAI Cryptography & Native TLS 1.3
// Implements RFC 6234 SHA-256 & SHA-512, RFC 2104 HMAC, RFC 5869/8446 HKDF,
// RFC 8439 ChaCha20-Poly1305 AEAD, RFC 7748 X25519, RFC 8032 Ed25519, dynamic
// X.509v3 Ed25519 certificate synthesis, and full RFC 8446 TLS 1.3 (:443).
// Zero OpenSSL, zero C, zero Rust, zero Go.
// ============================================================================

// Helper: write 64-bit big-endian integer x1 at x0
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

// Compute SHA-256 over arbitrary message:
// Input: x0 = msg_ptr, x1 = msg_len, x2 = out32_ptr
crypto_sha256:
    sub  sp, sp, #240
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // H[0..7] at [sp + 64 .. sp + 95] (32B), pad buf at [sp + 96 .. sp + 223] (128B)
    mov  x22, x0                // msg_ptr
    mov  x23, x1                // total_len
    mov  x24, x2                // out32_ptr
    mov  x25, x1                // rem_len

    addr x9, tbl_sha256_h0
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [sp, #64]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [sp, #80]

1:  cmp  x25, #64
    b.lo 2f
    add  x0, sp, #64
    mov  x1, x22
    bl   sha256_compress_block
    add  x22, x22, #64
    sub  x25, x25, #64
    b    1b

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

// HMAC-SHA-256 (RFC 2104):
// Input: x0 = key_ptr, x1 = key_len, x2 = msg_ptr, x3 = msg_len, x4 = out32_ptr
// Supports msg_len up to 8192 bytes cleanly on stack/workspace!
crypto_hmac_sha256:
    sub  sp, sp, #320
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    // [sp + 64 .. sp + 127]: 64B normalized key K0
    // [sp + 128 .. sp + 223]: 96B outer buffer (64B opad || 32B inner_digest)
    mov  x22, x0                // key_ptr
    mov  x23, x1                // key_len
    mov  x24, x2                // msg_ptr
    mov  x25, x3                // msg_len
    mov  x26, x4                // out32_ptr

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

2:  // For inner SHA-256( (K0 ^ 0x36) || msg ):
    // Compress first 64-byte block (K0 ^ 0x36) directly into H[0..7], then hash msg with total_len = 64 + msg_len!
    // Zero-allocation streaming inner hash works for ANY msg_len (0 B to gigabytes)!
    addr x9, tbl_sha256_h0
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [sp, #224]   // inner H[0..7] at [sp + 224 .. 255]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [sp, #240]

    // Build ipad = K0 ^ 0x36 at [sp + 128 .. 191]
    mov  x9, #0
    mov  w13, #0x36
21: add  x11, sp, #64
    ldrb w10, [x11, x9]
    eor  w10, w10, w13
    add  x12, sp, #128
    strb w10, [x12, x9]
    add  x9, x9, #1
    cmp  x9, #64
    b.lo 21b

    add  x0, sp, #224
    add  x1, sp, #128
    bl   sha256_compress_block

    // Stream full 64B blocks of msg
    mov  x27, x25               // rem
22: cmp  x27, #64
    b.lo 23f
    add  x0, sp, #224
    mov  x1, x24
    bl   sha256_compress_block
    add  x24, x24, #64
    sub  x27, x27, #64
    b    22b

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

// TLS 1.3 HKDF-Expand-Label (RFC 8446 Section 7.1, out_len 1..32):
// Input: x0=secret32_ptr, x1=label_ptr, w2=label_len, x3=ctx_ptr, w4=ctx_len, w5=out_len, x6=out_ptr
crypto_hkdf_expand_label:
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

    // Build HkdfLabel || 0x01 at [sp + 80 .. sp + 175]:
    // [0..1]  = be16(out_len)
    // [2]     = 6 + label_len
    // [3..8]  = "tls13 "
    // [9..]   = label
    // [..]    = ctx_len
    // [..]    = ctx
    // [end]   = 0x01
    add  x0, sp, #80
    mov  w1, w27
    bl   write_be16
    add  w9, w24, #6
    strb w9, [sp, #82]
    mov  w9, #'t'
    strb w9, [sp, #83]
    mov  w9, #'l'
    strb w9, [sp, #84]
    mov  w9, #'s'
    strb w9, [sp, #85]
    mov  w9, #'1'
    strb w9, [sp, #86]
    mov  w9, #'3'
    strb w9, [sp, #87]
    mov  w9, #' '
    strb w9, [sp, #88]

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

    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #208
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

// Poly1305 One-Time Authenticator (RFC 8439 Section 2.5, exact 5x26-bit limbs):
// Input: x0 = otk32_ptr (r[0..15] || s[16..31]), x1 = msg_ptr, x2 = msg_len, x3 = tag16_out
crypto_poly1305_mac:
    sub  sp, sp, #240
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // Stack layout:
    //   [sp + 80 .. 119] : r0..r4 (5 * u64)
    //   [sp + 120 .. 151]: s1..s4 (4 * u64, 5*r1 .. 5*r4)
    //   [sp + 152 .. 191]: h0..h4 (5 * u64 accumulator)
    //   [sp + 192 .. 207]: 16B partial block scratch
    //   [sp + 208 .. 223]: pad_s_lo, pad_s_hi (s[16..31])
    mov  x22, x0                // otk32
    mov  x23, x1                // msg_ptr
    mov  x24, x2                // rem_len
    mov  x25, x3                // tag16_out

    ldur x0, [x22, #16]
    ldur x1, [x22, #24]
    stp  x0, x1, [sp, #208]     // save s_lo, s_hi

    // Clamp r via verified BAIFAI bf_poly1305_clamp_lo & bf_poly1305_clamp_hi
    ldur x0, [x22, #0]
    invoke poly1305_clamp_lo
    mov  x26, x0                // r_lo
    ldur x0, [x22, #8]
    invoke poly1305_clamp_hi
    mov  x27, x0                // r_hi

    // Unpack 128-bit r into 5 x 26-bit limbs r0..r4
    and  x9, x26, #0x3ffffff
    str  x9, [sp, #80]          // r0 = r_lo[0..25]
    lsr  x9, x26, #26
    and  x9, x9, #0x3ffffff
    str  x9, [sp, #88]          // r1 = r_lo[26..51]
    lsr  x9, x26, #52
    lsl  x10, x27, #12
    orr  x9, x9, x10
    and  x9, x9, #0x3ffffff
    str  x9, [sp, #96]          // r2 = r_lo[52..63] | (r_hi[0..13] << 12)
    lsr  x9, x27, #14
    and  x9, x9, #0x3ffffff
    str  x9, [sp, #104]         // r3 = r_hi[14..39]
    lsr  x9, x27, #40
    str  x9, [sp, #112]         // r4 = r_hi[40..63]

    // Precompute s1..s4 = 5 * r1..r4
    mov  x11, #5
    ldr  x9, [sp, #88]
    mul  x9, x9, x11
    str  x9, [sp, #120]
    ldr  x9, [sp, #96]
    mul  x9, x9, x11
    str  x9, [sp, #128]
    ldr  x9, [sp, #104]
    mul  x9, x9, x11
    str  x9, [sp, #136]
    ldr  x9, [sp, #112]
    mul  x9, x9, x11
    str  x9, [sp, #144]

    // Zero accumulator h0..h4
    stp  xzr, xzr, [sp, #152]
    stp  xzr, xzr, [sp, #168]
    str  xzr, [sp, #184]

1:  cbz  x24, 5f
    cmp  x24, #16
    b.lo 2f
    ldur x9,  [x23, #0]         // b_lo
    ldur x10, [x23, #8]         // b_hi
    mov  x28, #(1 << 24)        // hibit for full 16-byte block
    add  x23, x23, #16
    sub  x24, x24, #16
    b    3f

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

// Compute RFC 8439 Section 2.8 AEAD Poly1305 tag over (aad, ct) using scratch arena:
// Input: x0=otk32, x1=aad_ptr, x2=aad_len, x3=ct_ptr, x4=ct_len, x5=tag16_out
// Uses WS_SCRATCH_COW_OFF + 0x1E0000 (128 KiB dedicated AEAD MAC scratch) so stack stays tiny!
aead_compute_tag:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0                // otk32
    mov  x23, x1                // aad_ptr
    mov  x24, x2                // aad_len
    mov  x25, x3                // ct_ptr
    mov  x26, x4                // ct_len
    mov  x27, x5                // tag16_out

    ldr  x9, [x19, #ST_WS_BASE]
    movz x10, #0x0000
    movk x10, #0x009e, lsl #16  // WS_SCRATCH_COW_OFF(0x800000) + 0x1E0000 = 0x9E0000
    add  x10, x9, x10           // mac_buf base
    str  x10, [sp, #-16]!

    // Copy AAD + zero pad to 16B
    mov  x0, x10
    mov  x1, x23
    mov  x2, x24
    bl   mem_copy_bytes
    add  x11, x24, #15
    bic  x11, x11, #15          // aad_padded
    ldr  x10, [sp]
    add  x0, x10, x24
    sub  x1, x11, x24
    str  x11, [sp, #8]
    bl   mem_zero_bytes

    // Copy CT + zero pad to 16B
    ldr  x10, [sp]
    ldr  x11, [sp, #8]
    add  x0, x10, x11
    mov  x1, x25
    mov  x2, x26
    bl   mem_copy_bytes
    add  x12, x26, #15
    bic  x12, x12, #15          // ct_padded
    ldr  x10, [sp]
    ldr  x11, [sp, #8]
    add  x0, x10, x11
    add  x0, x0, x26
    sub  x1, x12, x26
    add  x11, x11, x12          // total padded bytes before lengths
    str  x11, [sp, #8]
    bl   mem_zero_bytes

    // Append le64(aad_len) || le64(ct_len)
    ldr  x10, [sp]
    ldr  x11, [sp, #8]
    add  x12, x10, x11
    stp  x24, x26, [x12, #0]
    add  x2, x11, #16           // total mac_data_len
    mov  x0, x22
    mov  x1, x10
    mov  x3, x27
    bl   crypto_poly1305_mac
    add  sp, sp, #16

    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// ChaCha20-Poly1305 AEAD Seal (RFC 8439 Section 2.8):
// Input: x0=key32, x1=nonce12, x2=aad_ptr, x3=aad_len, x4=plain_ptr, x5=plain_len, x6=out_ct_and_tag
// Writes plain_len ciphertext bytes + 16-byte Poly1305 tag at x6. Returns x0 = plain_len + 16.
crypto_aead_seal:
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

    add  x0, x27, #16
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #144
    ret

// ChaCha20-Poly1305 AEAD Open (RFC 8439 Section 2.8):
// Input: x0=key32, x1=nonce12, x2=aad_ptr, x3=aad_len, x4=ct_and_tag_ptr, x5=ct_and_tag_len, x6=plain_out
// Returns: x0 = 1 on authentic tag (decrypts ct_len = len-16 bytes to x6), 0 on authentication failure!
crypto_aead_open:
    sub  sp, sp, #160
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // otk64 at [sp + 80 .. 143], calc_tag16 at [sp + 144 .. 159]
    cmp  x5, #16
    b.lo 8f

    mov  x22, x0                // key32
    mov  x23, x1                // nonce12
    mov  x24, x2                // aad_ptr
    mov  x25, x3                // aad_len
    mov  x26, x4                // ct_ptr
    sub  x27, x5, #16           // ct_len
    mov  x28, x6                // plain_out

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
9:  ldr  x28, [sp, #64]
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

// Compute SHA-512 over arbitrary message: x0 = msg_ptr, x1 = msg_len, x2 = out64_ptr
crypto_sha512:
    sub  sp, sp, #400
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    // H[0..7] at [sp + 64 .. 127] (64B), pad256 at [sp + 128 .. 383] (256B)
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    mov  x25, x1

    addr x9, tbl_sha512_h0
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [sp, #64]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [sp, #80]
    ldp  x10, x11, [x9, #32]
    stp  x10, x11, [sp, #96]
    ldp  x10, x11, [x9, #48]
    stp  x10, x11, [sp, #112]

1:  cmp  x25, #128
    b.lo 2f
    add  x0, sp, #64
    mov  x1, x22
    bl   sha512_compress_block
    add  x22, x22, #128
    sub  x25, x25, #128
    b    1b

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

// RFC 8032 Ed25519 Sign (supports msg_len <= 1024 bytes):
// Input: x0 = exp64_ptr (a[0..31] || prefix[32..63]), x1 = pub32_ptr, x2 = msg_ptr, x3 = msg_len, x4 = sig64_out
crypto_ed25519_sign:
    sub  sp, sp, #1760
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // Stack layout:
    //   [sp +   64 ..  127]: 64B SHA-512 digest scratch
    //   [sp +  128 ..  159]: 32B r_scalar
    //   [sp +  160 ..  191]: 32B k_scalar
    //   [sp +  192 ..  703]: 64 * i64 = 512B modL limb array
    //   [sp +  704 .. 1759]: 1056B message concat scratch (64B + up to 992B msg)
    mov  x22, x0                // exp64
    mov  x23, x1                // pub32
    mov  x24, x2                // msg_ptr
    mov  x25, x3                // msg_len
    mov  x26, x4                // sig64_out

    // 1. r = SHA512(prefix[32..63] || msg) mod L
    add  x0, sp, #704
    add  x1, x22, #32
    mov  x2, #32
    bl   mem_copy_bytes
    add  x0, sp, #(704 + 32)
    mov  x1, x24
    mov  x2, x25
    bl   mem_copy_bytes

    add  x0, sp, #704
    add  x1, x25, #32
    add  x2, sp, #64
    bl   crypto_sha512

    mov  x9, #0
1:  add  x10, sp, #64
    ldrb w11, [x10, x9]
    add  x12, sp, #192
    str  x11, [x12, x9, lsl #3]
    add  x9, x9, #1
    cmp  x9, #64
    b.lo 1b

    add  x0, sp, #128           // r_scalar (32B)
    add  x1, sp, #192
    bl   ed25519_modL

    // 2. R = [r]B -> sig64_out[0..31]
    mov  x0, x26
    add  x1, sp, #128
    bl   ed25519_scalarbase

    // 3. k = SHA512(R[0..31] || pub[0..31] || msg) mod L
    add  x0, sp, #704
    mov  x1, x26
    mov  x2, #32
    bl   mem_copy_bytes
    add  x0, sp, #(704 + 32)
    mov  x1, x23
    mov  x2, #32
    bl   mem_copy_bytes
    add  x0, sp, #(704 + 64)
    mov  x1, x24
    mov  x2, x25
    bl   mem_copy_bytes

    add  x0, sp, #704
    add  x1, x25, #64
    add  x2, sp, #64
    bl   crypto_sha512

    mov  x9, #0
2:  add  x10, sp, #64
    ldrb w11, [x10, x9]
    add  x12, sp, #192
    str  x11, [x12, x9, lsl #3]
    add  x9, x9, #1
    cmp  x9, #64
    b.lo 2b

    add  x0, sp, #160           // k_scalar (32B)
    add  x1, sp, #192
    bl   ed25519_modL

    // 4. S = (r + k * a) mod L -> sig64_out[32..63]
    add  x12, sp, #192
    mov  x9, #0
3:  add  x10, sp, #128
    ldrb w11, [x10, x9]
    str  x11, [x12, x9, lsl #3] // x[0..31] = r[0..31]
    add  x13, x9, #32
    str  xzr, [x12, x13, lsl #3]
    add  x9, x9, #1
    cmp  x9, #32
    b.lo 3b

    mov  x9, #0                 // i = 0..31
4:  add  x10, sp, #160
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

    add  x0, x26, #32
    add  x1, sp, #192
    bl   ed25519_modL

    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1760
    ret

// ============================================================================
// 4B. NIST P-256 (secp256r1) 4-Limb CIOS Montgomery & ECDSA-SHA256 (0x0403)
//     Zero external libraries, 64-bit carry-exact, OpenSSL + Apple SecTrust verified.
// ============================================================================

p256_copy32:
    ldp  x9,  x10, [x1, #0]
    ldp  x11, x12, [x1, #16]
    stp  x9,  x10, [x0, #0]
    stp  x11, x12, [x0, #16]
    ret

p256_is_zero:
    ldp  x9,  x10, [x0, #0]
    ldp  x11, x12, [x0, #16]
    orr  x9,  x9,  x10
    orr  x11, x11, x12
    orr  x9,  x9,  x11
    cmp  x9,  #0
    cset w0,  eq
    ret

// Convert 32-byte big-endian integer at x1 into 4 little-endian u64 limbs at x0
p256_be32_to_limbs:
    ldur x9,  [x1, #24]
    ldur x10, [x1, #16]
    ldur x11, [x1, #8]
    ldur x12, [x1, #0]
    rev  x9,  x9
    rev  x10, x10
    rev  x11, x11
    rev  x12, x12
    stp  x9,  x10, [x0, #0]
    stp  x11, x12, [x0, #16]
    ret

// Convert 4 little-endian u64 limbs at x1 into 32-byte big-endian integer at x0
p256_limbs_to_be32:
    ldp  x9,  x10, [x1, #0]
    ldp  x11, x12, [x1, #16]
    rev  x9,  x9
    rev  x10, x10
    rev  x11, x11
    rev  x12, x12
    stur x9,  [x0, #24]
    stur x10, [x0, #16]
    stur x11, [x0, #8]
    stur x12, [x0, #0]
    ret

// Constant-time conditional subtraction: out (x0) = ((w3 << 256 | a (x1)) >= mod (x2)) ? (a - mod) : a
p256_sub_cond:
    ldp  x9,  x10, [x1, #0]
    ldp  x11, x12, [x1, #16]
    ldp  x13, x14, [x2, #0]
    ldp  x15, x16, [x2, #16]
    subs x13, x9,  x13
    sbcs x14, x10, x14
    sbcs x15, x11, x15
    sbcs x16, x12, x16
    cset w17, cs                // 1 if a >= mod (no borrow), 0 if borrow
    orr  w17, w17, w3           // pick (a - mod) iff (a >= mod) || (extra_carry != 0)
    cmp  w17, #0
    csel x9,  x13, x9,  ne
    csel x10, x14, x10, ne
    csel x11, x15, x11, ne
    csel x12, x16, x12, ne
    stp  x9,  x10, [x0, #0]
    stp  x11, x12, [x0, #16]
    ret

// Constant-time modular addition: out (x0) = (a (x1) + b (x2)) mod m (x3)
p256_mod_add:
    sub  sp, sp, #48
    stp  x29, x30, [sp, #0]
    ldp  x9,  x10, [x1, #0]
    ldp  x11, x12, [x1, #16]
    ldp  x13, x14, [x2, #0]
    ldp  x15, x16, [x2, #16]
    adds x9,  x9,  x13
    adcs x10, x10, x14
    adcs x11, x11, x15
    adcs x12, x12, x16
    cset w17, cs
    stp  x9,  x10, [sp, #16]
    stp  x11, x12, [sp, #32]
    add  x1, sp, #16
    mov  x2, x3
    mov  w3, w17
    bl   p256_sub_cond
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #48
    ret

// Constant-time modular subtraction: out (x0) = (a (x1) - b (x2)) mod m (x3)
p256_mod_sub:
    ldp  x9,  x10, [x1, #0]
    ldp  x11, x12, [x1, #16]
    ldp  x13, x14, [x2, #0]
    ldp  x15, x16, [x2, #16]
    subs x9,  x9,  x13
    sbcs x10, x10, x14
    sbcs x11, x11, x15
    sbcs x12, x12, x16
    csetm x17, cc               // -1 if borrow (a < b), 0 otherwise
    ldp  x13, x14, [x3, #0]
    ldp  x15, x16, [x3, #16]
    and  x13, x13, x17
    and  x14, x14, x17
    and  x15, x15, x17
    and  x16, x16, x17
    adds x9,  x9,  x13
    adcs x10, x10, x14
    adcs x11, x11, x15
    adc  x12, x12, x16
    stp  x9,  x10, [x0, #0]
    stp  x11, x12, [x0, #16]
    ret

// 4-Limb CIOS Montgomery Multiplication:
// out (x0) = a (x1) * b (x2) * 2^-256 mod m (x3), with m0_inv = -m[0]^-1 mod 2^64 in x4
// Safe when out aliases a or b!
p256_mont_mul:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    // t[0..5] at [sp + 16 .. 63]
    stp  xzr, xzr, [sp, #16]
    stp  xzr, xzr, [sp, #32]
    stp  xzr, xzr, [sp, #48]

    mov  x9, #0                 // i = 0..3
1:  ldr  x10, [x1, x9, lsl #3]  // ai = a[i]
    // Step A: t += ai * b[0..3]
    mov  x14, #0                // carry = 0
    mov  x11, #0                // j = 0..3
2:  ldr  x12, [x2, x11, lsl #3] // b[j]
    add  x13, sp, #16
    ldr  x17, [x13, x11, lsl #3]// t[j]
    mul  x15, x10, x12
    umulh x16, x10, x12
    adds x15, x15, x17
    adc  x16, x16, xzr
    adds x15, x15, x14
    adc  x14, x16, xzr
    str  x15, [x13, x11, lsl #3]
    add  x11, x11, #1
    cmp  x11, #4
    b.lo 2b

    ldp  x15, x16, [sp, #48]    // t[4], t[5]
    adds x15, x15, x14
    adc  x16, x16, xzr
    stp  x15, x16, [sp, #48]

    // Step B: u = (t[0] * m0_inv) mod 2^64; t = (t + u * m) >> 64
    ldr  x12, [sp, #16]         // t[0]
    mul  x10, x12, x4           // u
    ldr  x17, [x3, #0]          // m[0]
    mul  x15, x10, x17
    umulh x16, x10, x17
    adds x15, x15, x12          // low 64 bits cancel to 0!
    adc  x14, x16, xzr          // carry into j = 1

    mov  x11, #1                // j = 1..3
3:  ldr  x17, [x3, x11, lsl #3] // m[j]
    add  x13, sp, #16
    ldr  x12, [x13, x11, lsl #3]// t[j]
    mul  x15, x10, x17
    umulh x16, x10, x17
    adds x15, x15, x12
    adc  x16, x16, xzr
    adds x15, x15, x14
    adc  x14, x16, xzr
    sub  x12, x11, #1
    str  x15, [x13, x12, lsl #3]// t[j - 1]
    add  x11, x11, #1
    cmp  x11, #4
    b.lo 3b

    ldp  x15, x16, [sp, #48]    // t[4], t[5]
    adds x15, x15, x14
    adc  x16, x16, xzr
    str  x15, [sp, #40]         // t[3]
    stp  x16, xzr, [sp, #48]    // t[4] = carry, t[5] = 0

    add  x9, x9, #1
    cmp  x9, #4
    b.lo 1b

    mov  x2, x3                 // mod
    ldr  w3, [sp, #48]          // extra_carry = t[4]
    add  x1, sp, #16            // t[0..3]
    bl   p256_sub_cond
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

p256_add_p:
    addr x3, tbl_p256_p
    b    p256_mod_add

p256_sub_p:
    addr x3, tbl_p256_p
    b    p256_mod_sub

p256_mul_p:
    addr x3, tbl_p256_p
    mov  x4, #1
    b    p256_mont_mul

p256_sqr_p:
    mov  x2, x1
    addr x3, tbl_p256_p
    mov  x4, #1
    b    p256_mont_mul

// Modular exponentiation / inversion in Montgomery domain (Fermat a^(m-2)):
// Input: x0=out_mont, x1=a_mont, x2=exp_limbs, x3=mod, x4=m0_inv, x5=one_mont
p256_mod_inv:
    sub  sp, sp, #144
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // orig_a at [sp + 64 .. 95], res at [sp + 96 .. 127]
    mov  x22, x0
    mov  x23, x2
    mov  x24, x3
    mov  x25, x4

    add  x0, sp, #64
    bl   p256_copy32
    add  x0, sp, #96
    mov  x1, x5
    bl   p256_copy32

    mov  w26, #255
1:  add  x0, sp, #96
    add  x1, sp, #96
    add  x2, sp, #96
    mov  x3, x24
    mov  x4, x25
    bl   p256_mont_mul

    lsr  w9, w26, #6
    ldr  x10, [x23, x9, lsl #3]
    and  w11, w26, #63
    lsr  x10, x10, x11
    tbz  x10, #0, 2f

    add  x0, sp, #96
    add  x1, sp, #96
    add  x2, sp, #64
    mov  x3, x24
    mov  x4, x25
    bl   p256_mont_mul
2:  subs w26, w26, #1
    b.pl 1b

    mov  x0, x22
    add  x1, sp, #96
    bl   p256_copy32

    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #144
    ret

// Jacobian Point Doubling on y^2 = x^3 - 3x + b (mod p):
// Point layout (104B): +0 X (32B), +32 Y (32B), +64 Z (32B), +96 is_inf (u64)
// Input: x0 = out_P104, x1 = in_P104 (safe when out == in)
p256_j_double:
    sub  sp, sp, #336
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  x23, x1

    ldr  x9, [x23, #96]
    cbnz x9, 8f

    // Copy X1->sp+32, Y1->sp+64, Z1->sp+96
    add  x0, sp, #32
    mov  x1, x23
    bl   p256_copy32
    add  x0, sp, #64
    add  x1, x23, #32
    bl   p256_copy32
    add  x0, sp, #96
    add  x1, x23, #64
    bl   p256_copy32

    add  x0, sp, #64
    bl   p256_is_zero
    cbnz w0, 8f

    // t1 (sp+128) = Z1^2
    add  x0, sp, #128
    add  x1, sp, #96
    bl   p256_sqr_p
    // t2 (sp+160) = X1 - Z1^2
    add  x0, sp, #160
    add  x1, sp, #32
    add  x2, sp, #128
    bl   p256_sub_p
    // t1 (sp+128) = X1 + Z1^2
    add  x0, sp, #128
    add  x1, sp, #32
    add  x2, sp, #128
    bl   p256_add_p
    // t2 (sp+160) = (X1 - Z1^2) * (X1 + Z1^2)
    add  x0, sp, #160
    add  x1, sp, #160
    add  x2, sp, #128
    bl   p256_mul_p
    // M (sp+192) = 3 * t2
    add  x0, sp, #192
    add  x1, sp, #160
    add  x2, sp, #160
    bl   p256_add_p
    add  x0, sp, #192
    add  x1, sp, #192
    add  x2, sp, #160
    bl   p256_add_p

    // Y2 (sp+224) = Y1^2
    add  x0, sp, #224
    add  x1, sp, #64
    bl   p256_sqr_p
    // S (sp+256) = 4 * X1 * Y2
    add  x0, sp, #256
    add  x1, sp, #32
    add  x2, sp, #224
    bl   p256_mul_p
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #256
    bl   p256_add_p
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #256
    bl   p256_add_p

    // X3 (sp+288) = M^2 - 2*S
    add  x0, sp, #288
    add  x1, sp, #192
    bl   p256_sqr_p
    add  x0, sp, #288
    add  x1, sp, #288
    add  x2, sp, #256
    bl   p256_sub_p
    add  x0, sp, #288
    add  x1, sp, #288
    add  x2, sp, #256
    bl   p256_sub_p

    // t1 (sp+128) = 8 * Y2^2
    add  x0, sp, #128
    add  x1, sp, #224
    bl   p256_sqr_p
    add  x0, sp, #128
    add  x1, sp, #128
    add  x2, sp, #128
    bl   p256_add_p
    add  x0, sp, #128
    add  x1, sp, #128
    add  x2, sp, #128
    bl   p256_add_p
    add  x0, sp, #128
    add  x1, sp, #128
    add  x2, sp, #128
    bl   p256_add_p

    // t2 (sp+160) = M * (S - X3) - 8*Y4 -> Y3
    add  x0, sp, #160
    add  x1, sp, #256
    add  x2, sp, #288
    bl   p256_sub_p
    add  x0, sp, #160
    add  x1, sp, #192
    add  x2, sp, #160
    bl   p256_mul_p
    add  x0, x22, #32           // out.Y
    add  x1, sp, #160
    add  x2, sp, #128
    bl   p256_sub_p

    // Z3 = 2 * Y1 * Z1 -> out.Z
    add  x0, sp, #128
    add  x1, sp, #64
    add  x2, sp, #96
    bl   p256_mul_p
    add  x0, x22, #64
    add  x1, sp, #128
    add  x2, sp, #128
    bl   p256_add_p

    // out.X = X3, out.is_inf = 0
    mov  x0, x22
    add  x1, sp, #288
    bl   p256_copy32
    str  xzr, [x22, #96]
    b    9f

8:  mov  x9, #1
    str  x9, [x22, #96]
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #336
    ret

// Mixed Jacobian + Affine Basepoint G Addition: P (x0 = 104B) = P + G
p256_j_add_G:
    sub  sp, sp, #336
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x22, x0

    ldr  x9, [x22, #96]
    cbz  x9, 1f
    // P is infinity -> P = (GX_MONT, GY_MONT, ONE_MONT_P, 0)
    mov  x0, x22
    addr x1, tbl_p256_gx_mont
    bl   p256_copy32
    add  x0, x22, #32
    addr x1, tbl_p256_gy_mont
    bl   p256_copy32
    add  x0, x22, #64
    addr x1, tbl_p256_one_mont_p
    bl   p256_copy32
    str  xzr, [x22, #96]
    b    9f

1:  // HH_tmp (sp+160) = Z1^2
    add  x0, sp, #160
    add  x1, x22, #64
    bl   p256_sqr_p
    // U2 (sp+32) = GX_MONT * Z1^2
    add  x0, sp, #32
    addr x1, tbl_p256_gx_mont
    add  x2, sp, #160
    bl   p256_mul_p
    // HHH_tmp (sp+192) = Z1^3
    add  x0, sp, #192
    add  x1, x22, #64
    add  x2, sp, #160
    bl   p256_mul_p
    // S2 (sp+64) = GY_MONT * Z1^3
    add  x0, sp, #64
    addr x1, tbl_p256_gy_mont
    add  x2, sp, #192
    bl   p256_mul_p

    // H (sp+96) = U2 - X1
    add  x0, sp, #96
    add  x1, sp, #32
    mov  x2, x22
    bl   p256_sub_p
    // R (sp+128) = S2 - Y1
    add  x0, sp, #128
    add  x1, sp, #64
    add  x2, x22, #32
    bl   p256_sub_p

    add  x0, sp, #96
    bl   p256_is_zero
    cbz  w0, 2f
    // H == 0: if R == 0 -> P = 2*P, else P = infinity
    add  x0, sp, #128
    bl   p256_is_zero
    cbz  w0, 8f
    mov  x0, x22
    mov  x1, x22
    bl   p256_j_double
    b    9f

2:  // HH (sp+160) = H^2
    add  x0, sp, #160
    add  x1, sp, #96
    bl   p256_sqr_p
    // HHH (sp+192) = H * HH
    add  x0, sp, #192
    add  x1, sp, #96
    add  x2, sp, #160
    bl   p256_mul_p
    // V (sp+224) = X1 * HH
    add  x0, sp, #224
    mov  x1, x22
    add  x2, sp, #160
    bl   p256_mul_p

    // X3 (sp+256) = R^2 - HHH - 2*V
    add  x0, sp, #256
    add  x1, sp, #128
    bl   p256_sqr_p
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #192
    bl   p256_sub_p
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #224
    bl   p256_sub_p
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #224
    bl   p256_sub_p

    // Y3 (sp+288) = R * (V - X3) - Y1 * HHH
    add  x0, sp, #32
    add  x1, sp, #224
    add  x2, sp, #256
    bl   p256_sub_p
    add  x0, sp, #32
    add  x1, sp, #128
    add  x2, sp, #32
    bl   p256_mul_p
    add  x0, sp, #64
    add  x1, x22, #32
    add  x2, sp, #192
    bl   p256_mul_p
    add  x0, sp, #288
    add  x1, sp, #32
    add  x2, sp, #64
    bl   p256_sub_p

    // Z3 = Z1 * H -> P.Z
    add  x0, x22, #64
    add  x1, x22, #64
    add  x2, sp, #96
    bl   p256_mul_p
    mov  x0, x22
    add  x1, sp, #256
    bl   p256_copy32
    add  x0, x22, #32
    add  x1, sp, #288
    bl   p256_copy32
    str  xzr, [x22, #96]
    b    9f

8:  mov  x9, #1
    str  x9, [x22, #96]
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #336
    ret

// Compute affine [k]G on NIST P-256:
// Input: x0 = out_x_limbs32, x1 = out_y_limbs32, x2 = k_limbs32
// Output: w0 = 1 if finite point, 0 if infinity
p256_scalar_base:
    sub  sp, sp, #272
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    // P (104B) at [sp + 48 .. 151]: X=+48, Y=+80, Z=+112, is_inf=+144
    // z_inv at [sp + 160 .. 191], z2_inv at [sp + 192 .. 223], one_raw at [sp + 224 .. 255]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2

    mov  x9, #1
    str  x9, [sp, #144]         // P = O (infinity)

    mov  w25, #255
1:  add  x0, sp, #48
    add  x1, sp, #48
    bl   p256_j_double

    lsr  w9, w25, #6
    ldr  x10, [x24, x9, lsl #3]
    and  w11, w25, #63
    lsr  x10, x10, x11
    tbz  x10, #0, 2f
    add  x0, sp, #48
    bl   p256_j_add_G
2:  subs w25, w25, #1
    b.pl 1b

    ldr  x9, [sp, #144]
    cbnz x9, 8f

    // z_inv = P.Z^(p-2) in Montgomery mod p
    add  x0, sp, #160
    add  x1, sp, #112
    addr x2, tbl_p256_p_minus_2
    addr x3, tbl_p256_p
    mov  x4, #1
    addr x5, tbl_p256_one_mont_p
    bl   p256_mod_inv

    // z2_inv = z_inv^2
    add  x0, sp, #192
    add  x1, sp, #160
    bl   p256_sqr_p

    // one_raw = [1, 0, 0, 0] at [sp + 224]
    mov  x9, #1
    stp  x9,  xzr, [sp, #224]
    stp  xzr, xzr, [sp, #240]

    // out_x = from_mont_p(P.X * z2_inv)
    mov  x0, x22
    add  x1, sp, #48
    add  x2, sp, #192
    bl   p256_mul_p
    mov  x0, x22
    mov  x1, x22
    add  x2, sp, #224
    bl   p256_mul_p

    // z3_inv = z2_inv * z_inv -> [sp + 192]
    add  x0, sp, #192
    add  x1, sp, #192
    add  x2, sp, #160
    bl   p256_mul_p

    // out_y = from_mont_p(P.Y * z3_inv)
    mov  x0, x23
    add  x1, sp, #80
    add  x2, sp, #192
    bl   p256_mul_p
    mov  x0, x23
    mov  x1, x23
    add  x2, sp, #224
    bl   p256_mul_p

    mov  w0, #1
    b    9f
8:  mov  w0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #272
    ret

// Compute uncompressed 65-byte P-256 public key (0x04 || Qx_be32 || Qy_be32):
// Input: x0 = priv_be32_ptr, x1 = pub65_out -> Output: w0 = 1
crypto_p256_pubkey:
    sub  sp, sp, #128
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x22, x1
    // k_limbs at [sp+32..63], qx_limbs at [sp+64..95], qy_limbs at [sp+96..127]
    mov  x1, x0
    add  x0, sp, #32
    bl   p256_be32_to_limbs

    add  x0, sp, #64
    add  x1, sp, #96
    add  x2, sp, #32
    bl   p256_scalar_base
    str  w0, [sp, #24]

    mov  w9, #0x04
    strb w9, [x22, #0]
    add  x0, x22, #1
    add  x1, sp, #64
    bl   p256_limbs_to_be32
    add  x0, x22, #33
    add  x1, sp, #96
    bl   p256_limbs_to_be32

    stp  xzr, xzr, [sp, #32]
    stp  xzr, xzr, [sp, #48]
    ldr  w0, [sp, #24]
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #128
    ret

// Encode minimal positive X.690 ASN.1 DER INTEGER from 32-byte big-endian unsigned int at x1 into x0 -> returns advanced x0
asn1_put_u256_int:
    mov  x9, #0
1:  cmp  x9, #31
    b.hs 2f
    ldrb w10, [x1, x9]
    cbnz w10, 2f
    add  x9, x9, #1
    b    1b
2:  mov  x11, #32
    sub  x11, x11, x9           // rem_bytes (1..32)
    ldrb w10, [x1, x9]
    mov  w12, #0x02             // ASN.1 INTEGER tag
    strb w12, [x0], #1
    tbz  w10, #7, 3f
    add  w12, w11, #1
    strb w12, [x0], #1
    strb wzr, [x0], #1          // leading 0x00 positive sign pad
    b    4f
3:  strb w11, [x0], #1
4:  ldrb w12, [x1, x9]
    strb w12, [x0], #1
    add  x9, x9, #1
    cmp  x9, #32
    b.lo 4b
    ret

// ECDSA-P256-SHA256 Sign (ASN.1 DER output, low-S normalized, hedged HMAC-SHA256 nonce):
// Input: x0 = priv_be32_ptr, x1 = msg_ptr, x2 = msg_len, x3 = sig_der_out (<= 72B)
// Output: w0 = sig_der_len (70..72)
crypto_p256_sign_der:
    sub  sp, sp, #560
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0                // priv_be32
    mov  x23, x1                // msg_ptr
    mov  x24, x2                // msg_len
    mov  x25, x3                // sig_der_out

    addr x9, tbl_p256_n0_inv
    ldr  x27, [x9, #0]          // n0_inv

    // 1. z = SHA256(msg) mod n
    mov  x0, x23
    mov  x1, x24
    add  x2, sp, #64            // z_be32
    bl   crypto_sha256

    add  x0, sp, #96            // z_limbs
    add  x1, sp, #64
    bl   p256_be32_to_limbs
    add  x0, sp, #96
    add  x1, sp, #96
    addr x2, tbl_p256_n
    mov  w3, #0
    bl   p256_sub_cond

    // 2. d_limbs = be32_to_limbs(priv_be32)
    add  x0, sp, #128
    mov  x1, x22
    bl   p256_be32_to_limbs

    // Prepare 96B hedged nonce input at [sp + 416 .. 511]
    add  x0, sp, #416
    mov  x1, x22
    mov  x2, #32
    bl   mem_copy_bytes
    add  x0, sp, #448
    add  x1, sp, #64
    mov  x2, #32
    bl   mem_copy_bytes
    mrs  x9, cntpct_el0
    str  x9, [sp, #480]
    ldr  x10, [x19, #ST_HTTP_REQS]
    mrs  x11, id_aa64isar0_el1
    lsr  x11, x11, #60
    cbz  x11, 1f
    .inst 0xd53b240a            // mrs x10, RNDR
1:  str  x10, [sp, #488]
    movz x9, #0x3250
    movk x9, #0x3635, lsl #16
    movk x9, #0x4953, lsl #32
    movk x9, #0x4e47, lsl #48   // "P256SIGN"
    str  x9, [sp, #504]

    mov  x26, #0                // retry counter
2:  str  x26, [sp, #496]
    add  x26, x26, #1

    mov  x0, x22                // key = priv_be32
    mov  x1, #32
    add  x2, sp, #416
    mov  x3, #96
    add  x4, sp, #352           // k_be32
    bl   crypto_hmac_sha256

    add  x0, sp, #160           // k_limbs
    add  x1, sp, #352
    bl   p256_be32_to_limbs
    add  x0, sp, #160
    add  x1, sp, #160
    addr x2, tbl_p256_n
    mov  w3, #0
    bl   p256_sub_cond
    add  x0, sp, #160
    bl   p256_is_zero
    cbnz w0, 2b

    // 3. R = [k]G -> r = R.x mod n
    add  x0, sp, #192           // rx_limbs
    add  x1, sp, #224           // ry_limbs
    add  x2, sp, #160           // k_limbs
    bl   p256_scalar_base
    cbz  w0, 2b

    add  x0, sp, #192
    add  x1, sp, #192
    addr x2, tbl_p256_n
    mov  w3, #0
    bl   p256_sub_cond
    add  x0, sp, #192
    bl   p256_is_zero
    cbnz w0, 2b

    // 4. s = k^-1 * (z + r * d) mod n via Montgomery mod n
    // k_m -> sp+256
    add  x0, sp, #256
    add  x1, sp, #160
    addr x2, tbl_p256_r2_n
    addr x3, tbl_p256_n
    mov  x4, x27
    bl   p256_mont_mul
    // kinv_m -> sp+256
    add  x0, sp, #256
    add  x1, sp, #256
    addr x2, tbl_p256_n_minus_2
    addr x3, tbl_p256_n
    mov  x4, x27
    addr x5, tbl_p256_one_mont_n
    bl   p256_mod_inv

    // r_m -> sp+288, d_m -> sp+320, rd_m -> sp+288
    add  x0, sp, #288
    add  x1, sp, #192
    addr x2, tbl_p256_r2_n
    addr x3, tbl_p256_n
    mov  x4, x27
    bl   p256_mont_mul

    add  x0, sp, #320
    add  x1, sp, #128
    addr x2, tbl_p256_r2_n
    addr x3, tbl_p256_n
    mov  x4, x27
    bl   p256_mont_mul

    add  x0, sp, #288
    add  x1, sp, #288
    add  x2, sp, #320
    addr x3, tbl_p256_n
    mov  x4, x27
    bl   p256_mont_mul

    // z_m -> sp+320, sum_m = (z_m + rd_m) mod n -> sp+288
    add  x0, sp, #320
    add  x1, sp, #96
    addr x2, tbl_p256_r2_n
    addr x3, tbl_p256_n
    mov  x4, x27
    bl   p256_mont_mul

    add  x0, sp, #288
    add  x1, sp, #320
    add  x2, sp, #288
    addr x3, tbl_p256_n
    bl   p256_mod_add

    // s_m = mont_mul_n(kinv_m, sum_m) -> sp+288; s_limbs = from_mont_n(s_m) -> sp+224
    add  x0, sp, #288
    add  x1, sp, #256
    add  x2, sp, #288
    addr x3, tbl_p256_n
    mov  x4, x27
    bl   p256_mont_mul

    mov  x9, #1
    stp  x9,  xzr, [sp, #320]
    stp  xzr, xzr, [sp, #336]
    add  x0, sp, #224
    add  x1, sp, #288
    add  x2, sp, #320
    addr x3, tbl_p256_n
    mov  x4, x27
    bl   p256_mont_mul

    add  x0, sp, #224
    bl   p256_is_zero
    cbnz w0, 2b

    // 5. Low-S normalization: if s >= N_HALF_PLUS_1, s = N - s
    ldp  x9,  x10, [sp, #224]
    ldp  x11, x12, [sp, #240]
    addr x13, tbl_p256_nhalf_p1
    ldp  x14, x15, [x13, #0]
    ldp  x16, x17, [x13, #16]
    subs xzr, x9,  x14
    sbcs xzr, x10, x15
    sbcs xzr, x11, x16
    sbcs xzr, x12, x17
    b.cc 5f                     // borrow -> s <= n/2, keep s
    addr x0, tbl_p256_n
    ldp  x14, x15, [x0, #0]
    ldp  x16, x17, [x0, #16]
    subs x9,  x14, x9
    sbcs x10, x15, x10
    sbcs x11, x16, x11
    sbc  x12, x17, x12
    stp  x9,  x10, [sp, #224]
    stp  x11, x12, [sp, #240]

5:  // 6. Serialize r and s to big-endian & ASN.1 DER SEQUENCE { INTEGER r, INTEGER s }
    add  x0, sp, #352
    add  x1, sp, #192
    bl   p256_limbs_to_be32
    add  x0, sp, #384
    add  x1, sp, #224
    bl   p256_limbs_to_be32

    add  x0, x25, #2
    add  x1, sp, #352
    bl   asn1_put_u256_int
    add  x1, sp, #384
    bl   asn1_put_u256_int

    add  x9, x25, #2
    sub  x10, x0, x9            // body_len
    mov  w11, #0x30
    strb w11, [x25, #0]
    strb w10, [x25, #1]
    add  w26, w10, #2           // total sig_der_len

    // Wipe sensitive stack temporaries
    add  x0, sp, #128
    mov  x1, #384
    bl   mem_zero_bytes

    mov  w0, w26
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #560
    ret

// Synthesize & Self-Sign X.509v3 ECDSA-P256 Server Certificate into ST_TLS_CERT_LIST & ST_TLS_CERT_DER
crypto_p256_build_selfsigned_cert:
    sub  sp, sp, #608
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    // [sp + 64 .. 436]: 373B TBSCertificate
    // [sp + 448 .. 479]: 32B SHA-256(pub65) for serialNumber
    // [sp + 480 .. 559]: 80B DER ECDSA signature

    add  x0, sp, #64
    addr x1, tbl_x509_p256_tbs_tmpl
    mov  x2, #373
    bl   mem_copy_bytes

    // Unique 20B positive serialNumber at TBS + 11 from SHA256(ST_TLS_P256_PUB)
    mov  x12, #ST_TLS_P256_PUB
    add  x0, x19, x12
    mov  x1, #65
    add  x2, sp, #448
    bl   crypto_sha256
    ldrb w9, [sp, #448]
    and  w9, w9, #0x7f
    orr  w9, w9, #0x01
    strb w9, [sp, #448]

    add  x0, sp, #(64 + 11)
    add  x1, sp, #448
    mov  x2, #20
    bl   mem_copy_bytes

    // Stamp 65B uncompressed P-256 public key (04||Qx||Qy) at TBS + 205
    add  x0, sp, #(64 + 205)
    mov  x12, #ST_TLS_P256_PUB
    add  x1, x19, x12
    mov  x2, #65
    bl   mem_copy_bytes

    // Sign 373B TBSCertificate with ST_TLS_P256_PRIV
    mov  x12, #ST_TLS_P256_PRIV
    add  x0, x19, x12
    add  x1, sp, #64
    mov  x2, #373
    add  x3, sp, #480
    bl   crypto_p256_sign_der
    mov  w24, w0                // sig_der_len (70..72)

    // Assemble full DER X.509v3 certificate into ST_TLS_CERT_DER:
    //   30 82 <be16(388 + sig_der_len)> | TBS(373) | sigAlg(12) | 03 <sig_der_len+1> 00 | sig_der
    mov  x12, #ST_TLS_CERT_DER
    add  x22, x19, x12
    add  w23, w24, #388         // inner cert len
    mov  w9, #0x30
    strb w9, [x22, #0]
    mov  w9, #0x82
    strb w9, [x22, #1]
    lsr  w9, w23, #8
    strb w9, [x22, #2]
    strb w23, [x22, #3]

    add  x0, x22, #4
    add  x1, sp, #64
    mov  x2, #373
    bl   mem_copy_bytes

    add  x0, x22, #(4 + 373)
    addr x1, tbl_x509_p256_sigalg
    mov  x2, #12
    bl   mem_copy_bytes

    add  x10, x22, #(4 + 373 + 12)
    mov  w9, #0x03
    strb w9, [x10, #0]
    add  w9, w24, #1
    strb w9, [x10, #1]
    strb wzr, [x10, #2]

    add  x0, x10, #3
    add  x1, sp, #480
    uxtw x2, w24
    bl   mem_copy_bytes

    add  w23, w23, #4           // total cert_der_len (462..464)
    mov  x12, #ST_TLS_CERT_LEN
    str  w23, [x19, x12]

    // Populate RFC 8446 certificate_list at ST_TLS_CERT_LIST (0x2000): u24(cert_der_len) || cert_der || 0x0000
    add  x10, x19, #0x2000
    strb wzr, [x10, #0]
    lsr  w9, w23, #8
    strb w9, [x10, #1]
    strb w23, [x10, #2]
    add  x0, x10, #3
    mov  x1, x22
    uxtw x2, w23
    bl   mem_copy_bytes
    add  x10, x19, #0x2000
    add  x10, x10, w23, uxtw
    strb wzr, [x10, #3]
    strb wzr, [x10, #4]

    add  w9, w23, #5
    str  wzr, [x19, #ST_TLS_CERT_ALG]       // 0 = ECDSA P-256 (0x0403)
    str  wzr, [x19, #ST_TLS_CERT_CUSTOM]
    mov  w10, #1
    str  w10, [x19, #ST_TLS_CERT_COUNT]
    str  w9,  [x19, #ST_TLS_CERT_LIST_LEN]

    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #608
    ret

// ============================================================================
// 5. Boot Cryptographic Power-On Self-Test (POST) & Ephemeral TLS 1.3 Cert Init
// ============================================================================

crypto_boot_init:
    sub  sp, sp, #256
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]

    // 1. FIPS/RFC 6234 SHA-256("abc") Power-On Self-Test
    mov  w9, #'a'
    strb w9, [sp, #32]
    mov  w9, #'b'
    strb w9, [sp, #33]
    mov  w9, #'c'
    strb w9, [sp, #34]
    add  x0, sp, #32
    mov  x1, #3
    add  x2, sp, #64
    bl   crypto_sha256

    add  x0, sp, #64
    addr x1, tbl_post_sha256_abc
    bl   crypto_eq32
    cbz  x0, 8f

    // 2. ChaCha20-Poly1305 AEAD Seal -> Open -> Tamper-Reject Power-On Self-Test
    // Use [sp+64..95] as 32B key, [sp+32..43] as 12B nonce, [sp+64..79] as 16B plaintext
    add  x0, sp, #64            // key32
    add  x1, sp, #32            // nonce12
    add  x2, sp, #32            // aad
    mov  x3, #3                 // aad_len
    add  x4, sp, #64            // plain
    mov  x5, #16                // plain_len
    add  x6, sp, #128           // ct_and_tag (32B)
    bl   crypto_aead_seal

    add  x0, sp, #64
    add  x1, sp, #32
    add  x2, sp, #32
    mov  x3, #3
    add  x4, sp, #128
    mov  x5, #32
    add  x6, sp, #192           // decrypted plain (16B)
    bl   crypto_aead_open
    cbz  x0, 8f

    add  x0, sp, #64
    add  x1, sp, #192
    bl   crypto_eq16
    cbz  x0, 8f

    // Flip 1 bit in ciphertext and verify AEAD open rejects with 0!
    ldrb w9, [sp, #128]
    eor  w9, w9, #1
    strb w9, [sp, #128]
    add  x0, sp, #64
    add  x1, sp, #32
    add  x2, sp, #32
    mov  x3, #3
    add  x4, sp, #128
    mov  x5, #32
    add  x6, sp, #192
    bl   crypto_aead_open
    cbnz x0, 8f                 // MUST return 0 on tampered ciphertext!

    // 2B. RFC 6979 Section A.2.5 NIST P-256 [d_tv]G == (Qx_tv, Qy_tv) & ECDSA DER POST!
    addr x0, tbl_post_p256_d
    add  x1, sp, #128           // 65B uncompressed pubkey scratch [sp+128..192]
    bl   crypto_p256_pubkey
    cbz  w0, 8f
    add  x0, sp, #129           // Qx (32B)
    addr x1, tbl_post_p256_qx
    bl   crypto_eq32
    cbz  x0, 8f
    add  x0, sp, #161           // Qy (32B)
    addr x1, tbl_post_p256_qy
    bl   crypto_eq32
    cbz  x0, 8f

    addr x0, tbl_post_p256_d
    add  x1, sp, #32            // "abc"
    mov  x2, #3
    add  x3, sp, #128           // DER sig scratch
    bl   crypto_p256_sign_der
    cmp  w0, #68
    b.lo 8f
    cmp  w0, #72
    b.hi 8f
    ldrb w9, [sp, #128]
    cmp  w9, #0x30
    b.ne 8f

    mov  w9, #1
    str  w9, [x19, #ST_CRYPTO_POST_OK]

    // 3. Gather hardware entropy (ARMv8.5 RNDR if present in ID_AA64ISAR0_EL1[63:60], plus CNTPCT, MAC, WS_BASE)
    mrs  x9, cntpct_el0
    str  x9, [sp, #32]
    ldr  x10, [x19, #ST_BOOT_TICKS]
    str  x10, [sp, #40]
    ldr  x11, [x19, #ST_OUR_MAC48]
    str  x11, [sp, #48]
    ldr  x12, [x19, #ST_WS_BASE]
    str  x12, [sp, #56]
    mov  x13, #0
    mov  x14, #0
    mrs  x15, id_aa64isar0_el1
    lsr  x15, x15, #60
    cbz  x15, 31f
    .inst 0xd53b240d            // mrs x13, s3_3_c2_c4_0 (RNDR)
    .inst 0xd53b240e            // mrs x14, s3_3_c2_c4_0 (RNDR)
31: stp  x13, x14, [sp, #64]
    // Domain-separated SHA-256 DRBG blocks for Capability Master Key & TLS 1.3 Ephemeral Identity
    mov  x9, #1
    str  x9, [sp, #80]
    add  x0, sp, #32
    mov  x1, #56
    add  x2, sp, #96
    bl   crypto_sha256
    ldp  x9, x10, [sp, #96]
    str  x9,  [x19, #ST_CAP_K0]
    str  x10, [x19, #ST_CAP_K1]
    mov  w9, #1
    str  w9,  [x19, #ST_CAP_EPOCH]

    // X25519 Ephemeral Server Keypair
    mov  x9, #2
    str  x9, [sp, #80]
    add  x0, sp, #32
    mov  x1, #56
    add  x2, x19, #ST_TLS_PRIV_SCALAR
    bl   crypto_sha256

    add  x0, x19, #ST_TLS_X25519_PUB
    add  x1, x19, #ST_TLS_PRIV_SCALAR
    bl   crypto_x25519_base

    // Ed25519 Factotum Enclave Signing Keypair
    mov  x9, #3
    str  x9, [sp, #80]
    add  x0, sp, #32
    mov  x1, #56
    add  x2, sp, #96            // ed25519 32B seed
    bl   crypto_sha256

    add  x0, sp, #96
    mov  x12, #ST_TLS_ED25519_EXP
    add  x1, x19, x12
    add  x2, x19, #ST_TLS_ED25519_PUB
    bl   crypto_ed25519_keypair

    // NIST P-256 (secp256r1) Factotum Enclave Signing Keypair & Default X.509v3 TLS 1.3 Certificate
    mov  x9, #4
    str  x9, [sp, #80]
    add  x0, sp, #32
    mov  x1, #56
    add  x2, sp, #96            // raw 32B seed
    bl   crypto_sha256

    add  x0, sp, #128           // limbs
    add  x1, sp, #96
    bl   p256_be32_to_limbs
    add  x0, sp, #128
    add  x1, sp, #128
    addr x2, tbl_p256_n
    mov  w3, #0
    bl   p256_sub_cond
    add  x0, sp, #128
    bl   p256_is_zero
    cbz  w0, 32f
    mov  x9, #1
    str  x9, [sp, #128]
32: mov  x12, #ST_TLS_P256_PRIV
    add  x0, x19, x12
    add  x1, sp, #128
    bl   p256_limbs_to_be32

    mov  x12, #ST_TLS_P256_PRIV
    add  x0, x19, x12
    mov  x12, #ST_TLS_P256_PUB
    add  x1, x19, x12
    bl   crypto_p256_pubkey

    bl   crypto_p256_build_selfsigned_cert

    // Wipe stack key seeds cleanly!
    add  x0, sp, #32
    mov  x1, #192
    bl   mem_zero_bytes

    mov  x0, #1
    b    9f
8:  str  wzr, [x19, #ST_CRYPTO_POST_OK]
    mov  x0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #256
    ret

// ============================================================================
// 6. Native RFC 8446 TLS 1.3 Server (:443)
//    Cipher: TLS_CHACHA20_POLY1305_SHA256 (0x1303), Group: X25519 (0x001d),
//    Cert Signature: Ed25519 (0x0807).
// ============================================================================

// Get 32 KiB TLS 1.3 session context pointer for TCP slot index w0 (0..15) -> returns x0
tls13_slot_ptr:
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TLS_SESS_OFF
    add  x9, x9, x10
    and  x10, x0, #15
    add  x0, x9, x10, lsl #15   // slot * 32768
    ret

// Reset TLS 1.3 session context on new TCP :443 SYN
// Input: w0 = slot_idx (0..15)
tls13_session_reset:
    stp  x29, x30, [sp, #-16]!
    bl   tls13_slot_ptr
    mov  x1, #0x200
    bl   mem_zero_bytes
    ldp  x29, x30, [sp], #16
    ret

// Build 96-bit RFC 8446 Section 5.3 per-record nonce at x3 (12B):
// Input: x0 = iv12_ptr, x1 = seq_num (u64), x2 = nonce12_out
// Invokes verified BAIFAI bf_tls13_nonce_lo(iv[4..11], be64(seq_num))!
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

// Encrypt & append one TLS 1.3 TLSCiphertext record to output buffer:
// Input:
//   x0 = tls_sess_ptr
//   x1 = out_cursor
//   x2 = inner_plain_ptr
//   w3 = inner_plain_len (<= 16384)
//   w4 = inner_content_type (21=Alert, 22=Handshake, 23=AppData)
// Output: x0 = updated out_cursor (advances by 5 + inner_plain_len + 1 + 16)
tls13_append_encrypted_record:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // [sp + 64 .. 75]: 12B record nonce
    mov  x22, x0                // sess
    mov  x23, x1                // out_cursor
    mov  x24, x2                // plain_ptr
    mov  w25, w3                // plain_len
    mov  w26, w4                // inner_type

    // Outer 5-byte TLS record header (AAD): 23, 0x03, 0x03, be16(plain_len + 17)
    mov  w9, #23
    strb w9, [x23, #0]
    mov  w9, #3
    strb w9, [x23, #1]
    strb w9, [x23, #2]
    add  x0, x23, #3
    add  w1, w25, #17
    bl   write_be16

    // Copy inner_plain || inner_type into WS_SCRATCH_COW_OFF + 0x1D0000 (64 KiB inner plain scratch)
    ldr  x9, [x19, #ST_WS_BASE]
    movz x10, #0x0000
    movk x10, #0x009d, lsl #16  // 0x9D0000
    add  x10, x9, x10
    str  x10, [sp, #56]

    mov  x0, x10
    mov  x1, x24
    uxtw x2, w25
    bl   mem_copy_bytes
    ldr  x10, [sp, #56]
    strb w26, [x10, w25, uxtw]

    // Build 12B record nonce & increment TLSS_SRV_SEQ
    add  x0, x22, #TLSS_TX_IV
    ldr  x1, [x22, #TLSS_SRV_SEQ]
    add  x9, x1, #1
    str  x9, [x22, #TLSS_SRV_SEQ]
    add  x2, sp, #64
    bl   tls13_make_nonce

    // Seal into x23 + 5
    add  x0, x22, #TLSS_TX_KEY
    add  x1, sp, #64
    mov  x2, x23                // AAD = 5B record header
    mov  x3, #5
    ldr  x4, [sp, #56]          // inner_plain || inner_type
    add  w5, w25, #1
    uxtw x5, w5
    add  x6, x23, #5
    bl   crypto_aead_seal       // returns ct_and_tag_len = plain_len + 17

    ldr  x9, [x19, #ST_TLS_RECORDS_TX]
    add  x9, x9, #1
    str  x9, [x19, #ST_TLS_RECORDS_TX]

    add  x0, x23, #5
    add  x0, x0, w25, uxtw
    add  x0, x0, #17

    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    ret

// Parse ClientHello handshake message (x1 = hs_ptr, w2 = hs_len) on session x0,
// derive TLS 1.3 keys, and build full ServerHello..Finished wire flight at x3 (WS_HTTP_TX_OFF)!
// Output: x0 = wire bytes to transmit (>0), or 0 on fatal alert!
tls13_handle_client_hello:
    sub  sp, sp, #512
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // Stack scratch:
    //   [sp +  72]: u32 has_tls13
    //   [sp +  76]: u32 has_chacha
    //   [sp +  80]: u32 has_x25519
    //   [sp +  84]: u32 sess_id_len
    //   [sp +  88 .. 119]: 32B client_session_id
    //   [sp + 120 .. 151]: 32B client_x25519_pub
    //   [sp + 152 .. 183]: 32B ecdhe_shared
    //   [sp + 184 .. 215]: 32B secret_tmp1 (early / derived)
    //   [sp + 216 .. 247]: 32B th_hash
    //   [sp + 248 .. 279]: 32B fin_key / fin_mac
    //   [sp + 280 .. 415]: 136B CertificateVerify signing buffer / ServerHello builder
    mov  x22, x0                // tls_sess_ptr
    mov  x23, x1                // hs_ptr (starts with msg_type 0x01, 3B len)
    mov  w24, w2                // hs_len
    mov  x25, x3                // out_wire_ptr

    cmp  w24, #44
    b.lo 88f
    mov  w9, #5600
    cmp  w24, w9
    b.hi 88f
    ldrb w9, [x23, #0]
    cmp  w9, #1                 // HandshakeType.client_hello == 1
    b.ne 88f
    ldrb w9, [x23, #1]
    ldrb w10, [x23, #2]
    ldrb w11, [x23, #3]
    lsl  w9, w9, #16
    orr  w9, w9, w10, lsl #8
    orr  w9, w9, w11
    add  w9, w9, #4
    cmp  w9, w24
    b.ne 88f

    str  wzr, [sp, #72]         // has_tls13
    str  wzr, [sp, #76]         // has_chacha
    str  wzr, [sp, #80]         // has_x25519
    str  wzr, [sp, #428]        // has_alpn_h1

    // Record ClientHello into handshake transcript buffer TLSS_TRANS_BUF
    mov  x12, #TLSS_TRANS_BUF
    add  x0, x22, x12
    mov  x1, x23
    uxtw x2, w24
    bl   mem_copy_bytes
    str  w24, [x22, #TLSS_TRANS_LEN]

    // Parse legacy_version (+4..5), random (+6..37), legacy_session_id (+38)
    ldrb w9, [x23, #38]         // sess_id_len (0..32)
    cmp  w9, #32
    b.hi 88f
    str  w9, [sp, #84]
    add  x0, sp, #88
    add  x1, x23, #39
    uxtw x2, w9
    bl   mem_copy_bytes

    ldr  w9, [sp, #84]
    add  w26, w9, #39           // cursor = offset of cipher_suites_len
    add  w10, w26, #2
    cmp  w10, w24
    b.hi 88f
    add  x0, x23, w26, uxtw
    bl   read_be16              // cs_bytes
    mov  w27, w0
    add  w26, w26, #2
    add  w10, w26, w27
    cmp  w10, w24
    b.hi 88f
    tbz  w27, #0, 1f
    b    88f
1:  mov  w28, #0
11: cmp  w28, w27
    b.hs 12f
    add  w9, w26, w28
    add  x0, x23, w9, uxtw
    bl   read_be16
    mov  w9, #0x1303            // TLS_CHACHA20_POLY1305_SHA256
    cmp  w0, w9
    b.ne 115f
    mov  w9, #1
    str  w9, [sp, #76]
115:add  w28, w28, #2
    b    11b
12: add  w26, w26, w27          // cursor = legacy_compression_methods_len
    cmp  w26, w24
    b.hs 88f
    ldrb w9, [x23, w26, uxtw]
    add  w26, w26, #1
    add  w26, w26, w9           // cursor = extensions_total_len
    add  w10, w26, #2
    cmp  w10, w24
    b.hi 88f
    add  x0, x23, w26, uxtw
    bl   read_be16              // ext_total_len
    add  w26, w26, #2
    add  w27, w26, w0           // ext_end
    cmp  w27, w24
    b.hi 88f

2:  add  w9, w26, #4
    cmp  w9, w27
    b.hi 3f
    add  x0, x23, w26, uxtw
    bl   read_be16
    mov  w28, w0                // ext_type
    add  w9, w26, #2
    add  x0, x23, w9, uxtw
    bl   read_be16              // ext_len
    add  w26, w26, #4
    add  w9, w26, w0
    cmp  w9, w27
    b.hi 88f
    str  w9, [sp, #68]          // next_ext_cursor

    // Check supported_versions (0x002b = 43)
    cmp  w28, #0x002b
    b.ne 22f
    cmp  w0, #3
    b.lo 29f
    ldrb w10, [x23, w26, uxtw]  // list_bytes
    add  w11, w26, #1
    add  w12, w11, w10
    ldr  w13, [sp, #68]
    cmp  w12, w13
    b.hi 29f
21: add  w13, w11, #2
    cmp  w13, w12
    b.hi 29f
    str  w11, [sp, #416]
    str  w12, [sp, #420]
    add  x0, x23, w11, uxtw
    bl   read_be16
    ldr  w11, [sp, #416]
    ldr  w12, [sp, #420]
    mov  w14, #0x0304           // TLS 1.3!
    cmp  w0, w14
    b.ne 215f
    mov  w14, #1
    str  w14, [sp, #72]
215:add  w11, w11, #2
    b    21b

22: // Check key_share (0x0033 = 51)
    cmp  w28, #0x0033
    b.ne 26f
    cmp  w0, #2
    b.lo 29f
    add  x0, x23, w26, uxtw
    bl   read_be16              // client_shares_len
    add  w11, w26, #2
    add  w12, w11, w0
    ldr  w13, [sp, #68]
    cmp  w12, w13
    b.hi 29f
23: add  w13, w11, #4
    cmp  w13, w12
    b.hi 29f
    str  w11, [sp, #416]
    str  w12, [sp, #420]
    add  x0, x23, w11, uxtw
    bl   read_be16
    mov  w14, w0                // group
    ldr  w11, [sp, #416]
    add  w9, w11, #2
    str  w14, [sp, #424]
    add  x0, x23, w9, uxtw
    bl   read_be16              // kex_len
    ldr  w11, [sp, #416]
    ldr  w12, [sp, #420]
    ldr  w14, [sp, #424]
    add  w11, w11, #4
    add  w15, w11, w0
    cmp  w15, w12
    b.hi 29f
    str  w15, [sp, #416]
    cmp  w14, #0x001d           // X25519
    b.ne 235f
    cmp  w0, #32
    b.ne 235f
    add  x0, sp, #120
    add  x1, x23, w11, uxtw
    mov  x2, #32
    bl   mem_copy_bytes
    mov  w9, #1
    str  w9, [sp, #80]
235:ldr  w11, [sp, #416]
    ldr  w12, [sp, #420]
    b    23b

26: // Check ALPN (0x0010 = 16) for "http/1.1"
    cmp  w28, #0x0010
    b.ne 29f
    cmp  w0, #3
    b.lo 29f
    add  x0, x23, w26, uxtw
    bl   read_be16              // protocol_name_list_len
    add  w11, w26, #2
    add  w12, w11, w0
    ldr  w13, [sp, #68]
    cmp  w12, w13
    b.hi 29f
261:cmp  w11, w12
    b.hs 29f
    ldrb w14, [x23, w11, uxtw]  // proto_len
    add  w11, w11, #1
    add  w15, w11, w14
    cmp  w15, w12
    b.hi 29f
    cmp  w14, #8
    b.ne 262f
    add  x9, x23, w11, uxtw
    ldur x10, [x9, #0]
    addr x9, tbl_alpn_h1_str
    ldr  x13, [x9, #0]
    cmp  x10, x13
    b.ne 262f
    mov  w9, #1
    str  w9, [sp, #428]         // has_alpn_h1 = 1
262:mov  w11, w15
    b    261b

29: ldr  w26, [sp, #68]
    b    2b

3:  // Invoke verified BAIFAI bf_tls13_client_hello_check(has_tls13, has_chacha, has_x25519)
    ldr  w0, [sp, #72]
    ldr  w1, [sp, #76]
    ldr  w2, [sp, #80]
    invoke tls13_client_hello_check
    cmp  x0, #1
    b.ne 88f

    // Compute X25519 ECDHE shared secret = X25519(ST_TLS_PRIV_SCALAR, client_x25519_pub)
    add  x0, sp, #152
    add  x1, x19, #ST_TLS_PRIV_SCALAR
    add  x2, sp, #120
    bl   crypto_x25519

    // Reject all-zero low-order X25519 point per RFC 7748 Section 6.1!
    add  x0, sp, #152
    addr x1, tbl_zeros32
    bl   crypto_eq32
    cbnz x0, 88f

    // Build ServerHello Handshake message at x25 + 5:
    //   msg_type = 0x02 (1B)
    //   msg_len  = 38 + sess_id_len + 46 = 84 + sess_id_len (3B)
    //   legacy_version = 0x0303 (2B)
    //   server_random  = SHA256(cntpct || client_random) (32B)
    //   sess_id_len (1B) + sess_id (0..32B)
    //   cipher_suite = 0x1303 (2B)
    //   compression = 0x00 (1B)
    //   extensions_len = 0x002c = 44 (2B):
    //     ext 0x002b (supported_versions): len 0x0002, 0x0304 (6B)
    //     ext 0x0033 (key_share): len 0x0024 (36), group 0x001d, len 0x0020 (32), ST_TLS_X25519_PUB (40B)
    //   Total extensions = 6 + 40 = 46 bytes (+ 2B ext_len = 48B) -> body_len = 2+32+1+sid_len+2+1+2+46 = 86 + sid_len!
    ldr  w26, [sp, #84]         // sid_len
    add  w27, w26, #86          // sh_body_len
    add  w28, w27, #4           // sh_hs_len (handshake message bytes)

    // Outer TLSPlaintext header at x25: 22, 0x03, 0x03, be16(sh_hs_len)
    mov  w9, #22
    strb w9, [x25, #0]
    mov  w9, #3
    strb w9, [x25, #1]
    strb w9, [x25, #2]
    add  x0, x25, #3
    mov  w1, w28
    bl   write_be16

    // ServerHello handshake header at x25 + 5
    add  x10, x25, #5
    mov  w9, #2
    strb w9, [x10, #0]
    strb wzr, [x10, #1]
    lsr  w9, w27, #8
    strb w9, [x10, #2]
    strb w27, [x10, #3]
    mov  w9, #3
    strb w9, [x10, #4]
    strb w9, [x10, #5]

    // Generate 32-byte server_random = SHA256(ST_TLS_PRIV_SCALAR[0..15] || cntpct_el0 || client_random[0..7])
    add  x11, x19, #ST_TLS_PRIV_SCALAR
    ldp  x9, x10, [x11, #0]
    stp  x9, x10, [sp, #280]
    mrs  x9, cntpct_el0
    ldur x10, [x23, #6]
    stp  x9, x10, [sp, #296]
    add  x0, sp, #280
    mov  x1, #32
    add  x2, x25, #11           // x25 + 5 + 6 = server_random
    bl   crypto_sha256

    // Echo legacy_session_id
    add  x10, x25, #43          // x25 + 5 + 38
    strb w26, [x10], #1
    mov  x0, x10
    add  x1, sp, #88
    uxtw x2, w26
    bl   mem_copy_bytes

    add  x10, x25, #44
    add  x10, x10, w26, uxtw
    // cipher_suite 0x1303, compression 0x00, extensions_len 0x002e (46)
    mov  w9, #0x13
    strb w9, [x10, #0]
    mov  w9, #0x03
    strb w9, [x10, #1]
    strb wzr, [x10, #2]
    strb wzr, [x10, #3]
    mov  w9, #46
    strb w9, [x10, #4]
    // ext supported_versions: 00 2b 00 02 03 04
    strb wzr, [x10, #5]
    mov  w9, #0x2b
    strb w9, [x10, #6]
    strb wzr, [x10, #7]
    mov  w9, #0x02
    strb w9, [x10, #8]
    mov  w9, #0x03
    strb w9, [x10, #9]
    mov  w9, #0x04
    strb w9, [x10, #10]
    // ext key_share: 00 33 00 24 00 1d 00 20 <32B server X25519 pub>
    strb wzr, [x10, #11]
    mov  w9, #0x33
    strb w9, [x10, #12]
    strb wzr, [x10, #13]
    mov  w9, #36
    strb w9, [x10, #14]
    strb wzr, [x10, #15]
    mov  w9, #0x1d
    strb w9, [x10, #16]
    strb wzr, [x10, #17]
    mov  w9, #32
    strb w9, [x10, #18]
    add  x0, x10, #19
    add  x1, x19, #ST_TLS_X25519_PUB
    mov  x2, #32
    bl   mem_copy_bytes

    // Append ServerHello handshake message (x25 + 5, len w28) to transcript!
    ldr  w9, [x22, #TLSS_TRANS_LEN]
    mov  x12, #TLSS_TRANS_BUF
    add  x0, x22, x12
    add  x0, x0, w9, uxtw
    add  x1, x25, #5
    uxtw x2, w28
    add  w9, w9, w28
    str  w9, [x22, #TLSS_TRANS_LEN]
    bl   mem_copy_bytes

    // Advance wire cursor past ServerHello + append 6-byte compat ChangeCipherSpec (14 03 03 00 01 01)
    add  x26, x25, #5
    add  x26, x26, w28, uxtw
    mov  w9, #20
    strb w9, [x26, #0]
    mov  w9, #3
    strb w9, [x26, #1]
    strb w9, [x26, #2]
    strb wzr, [x26, #3]
    mov  w9, #1
    strb w9, [x26, #4]
    strb w9, [x26, #5]
    add  x26, x26, #6           // x26 = wire cursor for encrypted server flight!

    // --- RFC 8446 Section 7.1 TLS 1.3 Key Schedule ---
    // early_secret = HKDF-Extract(0, zeros32)
    mov  x0, #0
    addr x1, tbl_zeros32
    mov  x2, #32
    add  x3, sp, #184
    bl   crypto_hkdf_extract

    // derived_early = HKDF-Expand-Label(early_secret, "derived", SHA256(""), 32)
    add  x0, sp, #184
    addr x1, str_tls_derived
    mov  w2, #7
    addr x3, tbl_sha256_empty
    mov  w4, #32
    mov  w5, #32
    add  x6, sp, #184
    bl   crypto_hkdf_expand_label

    // handshake_secret = HKDF-Extract(derived_early, ecdhe_shared)
    add  x0, sp, #184
    add  x1, sp, #152
    mov  x2, #32
    add  x3, x22, #TLSS_HS_SECRET
    bl   crypto_hkdf_extract

    // th_sh = SHA256(CH || SH)
    mov  x12, #TLSS_TRANS_BUF
    add  x0, x22, x12
    ldr  w1, [x22, #TLSS_TRANS_LEN]
    add  x2, sp, #216
    bl   crypto_sha256

    // c_hs_traffic & s_hs_traffic
    add  x0, x22, #TLSS_HS_SECRET
    addr x1, str_tls_c_hs
    mov  w2, #12
    add  x3, sp, #216
    mov  w4, #32
    mov  w5, #32
    add  x6, x22, #TLSS_C_HS_TRAFFIC
    bl   crypto_hkdf_expand_label

    add  x0, x22, #TLSS_HS_SECRET
    addr x1, str_tls_s_hs
    mov  w2, #12
    add  x3, sp, #216
    mov  w4, #32
    mov  w5, #32
    add  x6, x22, #TLSS_S_HS_TRAFFIC
    bl   crypto_hkdf_expand_label

    // Install active handshake RX (client) & TX (server) AEAD keys & IVs; reset seq = 0
    str  xzr, [x22, #TLSS_CLI_SEQ]
    str  xzr, [x22, #TLSS_SRV_SEQ]

    add  x0, x22, #TLSS_C_HS_TRAFFIC
    addr x1, str_tls_key
    mov  w2, #3
    mov  x3, #0
    mov  w4, #0
    mov  w5, #32
    add  x6, x22, #TLSS_RX_KEY
    bl   crypto_hkdf_expand_label

    add  x0, x22, #TLSS_C_HS_TRAFFIC
    addr x1, str_tls_iv
    mov  w2, #2
    mov  x3, #0
    mov  w4, #0
    mov  w5, #12
    add  x6, x22, #TLSS_RX_IV
    bl   crypto_hkdf_expand_label

    add  x0, x22, #TLSS_S_HS_TRAFFIC
    addr x1, str_tls_key
    mov  w2, #3
    mov  x3, #0
    mov  w4, #0
    mov  w5, #32
    add  x6, x22, #TLSS_TX_KEY
    bl   crypto_hkdf_expand_label

    add  x0, x22, #TLSS_S_HS_TRAFFIC
    addr x1, str_tls_iv
    mov  w2, #2
    mov  x3, #0
    mov  w4, #0
    mov  w5, #12
    add  x6, x22, #TLSS_TX_IV
    bl   crypto_hkdf_expand_label

    // --- Build & Encrypt Server Handshake Flight (EE + Cert + CV + SFin) ---
    // Record start offset of encrypted handshake messages in TLSS_TRANS_BUF so we can send them in one AEAD record!
    ldr  w27, [x22, #TLSS_TRANS_LEN] // ee_start_off in TLSS_TRANS_BUF

    // 1. EncryptedExtensions: emit RFC 7301 ALPN "http/1.1" (21B) if offered by client, else empty (6B)
    mov  x12, #TLSS_TRANS_BUF
    add  x10, x22, x12
    add  x0, x10, w27, uxtw
    ldr  w9, [sp, #428]
    cbz  w9, 38f
    addr x1, tbl_tls13_ee_alpn_h1
    mov  x2, #21
    bl   mem_copy_bytes
    add  w9, w27, #21
    b    39f
38: mov  w9, #8
    strb w9, [x0, #0]
    strb wzr, [x0, #1]
    strb wzr, [x0, #2]
    mov  w9, #2
    strb w9, [x0, #3]
    strb wzr, [x0, #4]
    strb wzr, [x0, #5]
    add  w9, w27, #6
39: str  w9, [x22, #TLSS_TRANS_LEN]

    // 2. Certificate (0x0b): variable-length RFC 8446 ST_TLS_CERT_LIST (self-signed P-256 or Let's Encrypt chain!)
    ldr  w28, [x19, #ST_TLS_CERT_LIST_LEN]
    cmp  w28, #128
    b.lo 88f
    mov  w11, #6144
    cmp  w28, w11
    b.hi 88f
    add  w13, w28, #4           // cert handshake body_len = 1 (ctx=0) + 3 (list_len) + cert_list_len

    mov  x12, #TLSS_TRANS_BUF
    add  x10, x22, x12
    add  x10, x10, w9, uxtw
    mov  w11, #11
    strb w11, [x10, #0]
    lsr  w11, w13, #16
    strb w11, [x10, #1]
    lsr  w11, w13, #8
    strb w11, [x10, #2]
    strb w13, [x10, #3]
    strb wzr, [x10, #4]         // cert_request_context len = 0
    lsr  w11, w28, #16
    strb w11, [x10, #5]
    lsr  w11, w28, #8
    strb w11, [x10, #6]
    strb w28, [x10, #7]

    add  x0, x10, #8
    add  x1, x19, #0x2000       // ST_TLS_CERT_LIST
    uxtw x2, w28
    bl   mem_copy_bytes

    ldr  w9, [x22, #TLSS_TRANS_LEN]
    add  w9, w9, w28
    add  w9, w9, #8
    str  w9, [x22, #TLSS_TRANS_LEN]

    // 3. CertificateVerify (ECDSA-P256-SHA256 0x0403 or Ed25519 0x0807 selected by verified bf_tls13_sig_scheme_select)
    mov  x12, #TLSS_TRANS_BUF
    add  x0, x22, x12
    mov  w1, w9
    add  x2, sp, #216           // th_cert
    bl   crypto_sha256

    // Fill 64 spaces at [sp + 280 .. 343]
    add  x10, sp, #280
    mov  x9, #0
    mov  w11, #0x20
41: strb w11, [x10, x9]
    add  x9, x9, #1
    cmp  x9, #64
    b.lo 41b
    // Copy "TLS 1.3, server CertificateVerify" (33B) + NUL (1B) = 34B at [sp + 344 .. 377]
    add  x0, sp, #344
    addr x1, str_tls_cv_ctx
    mov  x2, #34
    bl   mem_copy_bytes
    // Copy th_cert (32B) at [sp + 378 .. 409] -> total 130 bytes
    add  x0, sp, #378
    add  x1, sp, #216
    mov  x2, #32
    bl   mem_copy_bytes

    ldr  w9, [x22, #TLSS_TRANS_LEN]
    mov  x12, #TLSS_TRANS_BUF
    add  x28, x22, x12
    add  x28, x28, w9, uxtw

    ldr  w0, [x19, #ST_TLS_CERT_ALG]
    invoke tls13_sig_scheme_select
    cmp  w0, #1027              // 0x0403 = ecdsa_secp256r1_sha256
    b.ne 42f

    mov  x12, #ST_TLS_P256_PRIV
    add  x0, x19, x12
    add  x1, sp, #280
    mov  x2, #130
    add  x3, x28, #8
    bl   crypto_p256_sign_der   // w0 = sig_der_len (70..72)

    mov  w11, #15               // HandshakeType.certificate_verify
    strb w11, [x28, #0]
    strb wzr, [x28, #1]
    strb wzr, [x28, #2]
    add  w11, w0, #4
    strb w11, [x28, #3]
    mov  w11, #0x04
    strb w11, [x28, #4]
    mov  w11, #0x03
    strb w11, [x28, #5]
    strb wzr, [x28, #6]
    strb w0,  [x28, #7]

    ldr  w9, [x22, #TLSS_TRANS_LEN]
    add  w9, w9, w0
    add  w9, w9, #8
    str  w9, [x22, #TLSS_TRANS_LEN]
    b    43f

42: mov  w11, #15
    strb w11, [x28, #0]
    strb wzr, [x28, #1]
    strb wzr, [x28, #2]
    mov  w11, #68
    strb w11, [x28, #3]
    mov  w11, #0x08
    strb w11, [x28, #4]
    mov  w11, #0x07
    strb w11, [x28, #5]
    strb wzr, [x28, #6]
    mov  w11, #64
    strb w11, [x28, #7]

    mov  x12, #ST_TLS_ED25519_EXP
    add  x0, x19, x12
    add  x1, x19, #ST_TLS_ED25519_PUB
    add  x2, sp, #280
    mov  x3, #130
    add  x4, x28, #8
    bl   crypto_ed25519_sign

    ldr  w9, [x22, #TLSS_TRANS_LEN]
    add  w9, w9, #72
    str  w9, [x22, #TLSS_TRANS_LEN]
43:

    // 4. Server Finished: 14 00 00 20 || HMAC(HKDF-Expand-Label(s_hs, "finished", "", 32), SHA256(CH..CV))
    mov  x12, #TLSS_TRANS_BUF
    add  x0, x22, x12
    mov  w1, w9
    add  x2, sp, #216           // th_cv
    bl   crypto_sha256

    add  x0, x22, #TLSS_S_HS_TRAFFIC
    addr x1, str_tls_finished
    mov  w2, #8
    mov  x3, #0
    mov  w4, #0
    mov  w5, #32
    add  x6, sp, #248           // s_fin_key
    bl   crypto_hkdf_expand_label

    ldr  w9, [x22, #TLSS_TRANS_LEN]
    mov  x12, #TLSS_TRANS_BUF
    add  x28, x22, x12
    add  x28, x28, w9, uxtw
    mov  w11, #20
    strb w11, [x28, #0]
    strb wzr, [x28, #1]
    strb wzr, [x28, #2]
    mov  w11, #32
    strb w11, [x28, #3]

    add  x0, sp, #248
    mov  x1, #32
    add  x2, sp, #216
    mov  x3, #32
    add  x4, x28, #4
    bl   crypto_hmac_sha256

    ldr  w9, [x22, #TLSS_TRANS_LEN]
    add  w9, w9, #36
    str  w9, [x22, #TLSS_TRANS_LEN]

    // Seal entire encrypted handshake flight (EE + Cert + CV + SFin = 6 + 302 + 72 + 36 = 416 bytes)
    // as one TLS 1.3 inner_type=22 AEAD record at wire cursor x26!
    mov  x0, x22
    mov  x1, x26
    mov  x12, #TLSS_TRANS_BUF
    add  x2, x22, x12
    add  x2, x2, w27, uxtw      // start of EE
    sub  w3, w9, w27            // 416 bytes
    mov  w4, #22                // Handshake
    bl   tls13_append_encrypted_record
    mov  x26, x0                // end of wire flight!

    // 5. Derive Master Secret, Application Traffic Secrets, & Expected Client Finished MAC from th_sfin!
    mov  x12, #TLSS_TRANS_BUF
    add  x0, x22, x12
    ldr  w1, [x22, #TLSS_TRANS_LEN]
    add  x2, sp, #216           // th_sfin = SHA256(CH..SFin)
    bl   crypto_sha256

    // Precompute expected Client Finished verify_data -> TLSS_CLI_FIN_KEY (32B)
    add  x0, x22, #TLSS_C_HS_TRAFFIC
    addr x1, str_tls_finished
    mov  w2, #8
    mov  x3, #0
    mov  w4, #0
    mov  w5, #32
    add  x6, sp, #248           // c_fin_key
    bl   crypto_hkdf_expand_label

    add  x0, sp, #248
    mov  x1, #32
    add  x2, sp, #216           // th_sfin
    mov  x3, #32
    mov  x12, #TLSS_CLI_FIN_KEY
    add  x4, x22, x12
    bl   crypto_hmac_sha256

    // derived_hs = HKDF-Expand-Label(handshake_secret, "derived", SHA256(""), 32)
    add  x0, x22, #TLSS_HS_SECRET
    addr x1, str_tls_derived
    mov  w2, #7
    addr x3, tbl_sha256_empty
    mov  w4, #32
    mov  w5, #32
    add  x6, sp, #184
    bl   crypto_hkdf_expand_label

    // master_secret = HKDF-Extract(derived_hs, zeros32)
    add  x0, sp, #184
    addr x1, tbl_zeros32
    mov  x2, #32
    add  x3, sp, #184
    bl   crypto_hkdf_extract

    // c_ap_traffic & s_ap_traffic
    add  x0, sp, #184
    addr x1, str_tls_c_ap
    mov  w2, #12
    add  x3, sp, #216           // th_sfin
    mov  w4, #32
    mov  w5, #32
    add  x6, x22, #TLSS_C_AP_TRAFFIC
    bl   crypto_hkdf_expand_label

    add  x0, sp, #184
    addr x1, str_tls_s_ap
    mov  w2, #12
    add  x3, sp, #216           // th_sfin
    mov  w4, #32
    mov  w5, #32
    add  x6, x22, #TLSS_S_AP_TRAFFIC
    bl   crypto_hkdf_expand_label

    // Switch server TX keys immediately to s_ap_traffic (srv_seq = 0) per RFC 8446!
    str  xzr, [x22, #TLSS_SRV_SEQ]
    add  x0, x22, #TLSS_S_AP_TRAFFIC
    addr x1, str_tls_key
    mov  w2, #3
    mov  x3, #0
    mov  w4, #0
    mov  w5, #32
    add  x6, x22, #TLSS_TX_KEY
    bl   crypto_hkdf_expand_label

    add  x0, x22, #TLSS_S_AP_TRAFFIC
    addr x1, str_tls_iv
    mov  w2, #2
    mov  x3, #0
    mov  w4, #0
    mov  w5, #12
    add  x6, x22, #TLSS_TX_IV
    bl   crypto_hkdf_expand_label

    mov  w9, #1                 // TLSS_STATE = 1 (WAIT_CFIN)
    str  w9, [x22, #TLSS_STATE]

    sub  x0, x26, x25           // total wire bytes in ServerHello..Finished flight!
    b    99f

88: mov  w9, #3
    str  w9, [x22, #TLSS_STATE]
    mov  x0, #0
99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #512
    ret

// Decrypt one TLS 1.3 TLSCiphertext outer record (x1 = rec_ptr, w2 = payload_len):
// Input: x0 = tls_sess_ptr, x1 = rec5_ptr (5B hdr + w2 ct+tag), w2 = rec_len (>= 17), x3 = plain_out
// Output: x0 = inner_content_type (21/22/23, or 0 on auth/pad failure), w1 = inner_plain_len
tls13_decrypt_record:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    cmp  w2, #17
    b.lo 8f
    mov  x22, x0                // sess
    mov  x23, x1                // rec5_ptr
    mov  w24, w2                // rec_len
    mov  x25, x3                // plain_out

    add  x0, x22, #TLSS_RX_IV
    ldr  x1, [x22, #TLSS_CLI_SEQ]
    add  x9, x1, #1
    str  x9, [x22, #TLSS_CLI_SEQ]
    add  x2, sp, #48            // 12B nonce
    bl   tls13_make_nonce

    add  x0, x22, #TLSS_RX_KEY
    add  x1, sp, #48
    mov  x2, x23                // AAD = 5B outer record header
    mov  x3, #5
    add  x4, x23, #5
    uxtw x5, w24
    mov  x6, x25
    bl   crypto_aead_open
    cbz  x0, 8f

    ldr  x9, [x19, #ST_TLS_RECORDS_RX]
    add  x9, x9, #1
    str  x9, [x19, #ST_TLS_RECORDS_RX]

    // Strip RFC 8446 Section 5.4 trailing zero padding to find inner ContentType byte
    sub  w9, w24, #16           // decrypted bytes (inner_plain + 1B type + optional 0s)
1:  cbz  w9, 8f
    sub  w9, w9, #1
    ldrb w10, [x25, w9, uxtw]
    cbz  w10, 1b

    mov  w0, w10                // inner_content_type
    mov  w1, w9                 // inner_plain_len
    b    9f

8:  mov  x0, #0
    mov  w1, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// Process newly received TCP bytes on port :443 for slot w0 (0..15):
// Input: w0 = slot_idx, x1 = tcp_payload_ptr, w2 = tcp_payload_len, x3 = wire_tx_out (WS_HTTP_TX_OFF)
// Output:
//   w0 = outcome:
//     0 = NEED_MORE_TCP_DATA (keep connection ESTABLISHED, send TCP ACK)
//     1 = SEND_TLS_HANDSHAKE_FLIGHT (transmit w1 bytes from x3, keep TCP connection ESTABLISHED!)
//     2 = SEND_TLS_HTTP_AND_CLOSE   (transmit w1 bytes from x3, then close TCP with FIN!)
//     3 = TLS_CLOSE_OR_FATAL_ALERT  (transmit w1 bytes if w1>0, close TCP!)
//   w1 = wire_tx_len in WS_HTTP_TX_OFF
tls13_on_tcp_data:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  w22, w0                // slot_idx
    mov  x23, x1                // tcp_payload_ptr
    mov  w24, w2                // tcp_payload_len
    mov  x25, x3                // wire_tx_out (WS_HTTP_TX_OFF)
    str  wzr, [sp, #72]         // pending handshake flight len

    bl   tls13_slot_ptr
    mov  x26, x0                // tls_sess_ptr

    // Append incoming TCP bytes to TLSS_ENC_BUF (19.5 KiB capacity = 19968B)
    ldr  w9, [x26, #TLSS_ENC_LEN]
    add  w10, w9, w24
    mov  w11, #19900
    cmp  w10, w11
    b.hi 80f
    mov  x12, #TLSS_ENC_BUF
    add  x0, x26, x12
    add  x0, x0, w9, uxtw
    mov  x1, x23
    uxtw x2, w24
    str  w10, [x26, #TLSS_ENC_LEN]
    bl   mem_copy_bytes

    // Loop over all complete 5+rec_len TLS outer records buffered in TLSS_ENC_BUF!
1:  ldr  w27, [x26, #TLSS_ENC_LEN]
    cmp  w27, #5
    b.lo 70f                    // wait for more TCP bytes

    mov  x12, #TLSS_ENC_BUF
    add  x28, x26, x12          // record start
    ldrb w9, [x28, #0]          // content_type
    str  w9, [sp, #76]
    add  x0, x28, #1
    bl   read_be16              // legacy_version
    str  w0, [sp, #80]
    add  x0, x28, #3
    bl   read_be16              // record_len
    mov  w24, w0

    // Validate 5-byte outer header via verified BAIFAI bf_tls13_record_decide!
    ldr  w0, [sp, #76]
    ldr  w1, [sp, #80]
    mov  w2, w24
    ldr  w3, [x26, #TLSS_STATE]
    invoke tls13_record_decide
    cbz  x0, 80f                // protocol fatal!
    mov  w23, w0                // action (1=CH, 2=CCS, 3=CFIN, 4=APPDATA, 5=ALERT)

    // Check if full outer record (5 + w24 bytes) has arrived across TCP segments!
    add  w9, w24, #5
    cmp  w27, w9
    b.lo 70f                    // multi-segment record (e.g. 1471B OpenSSL 3.6.2 ClientHello) -> wait for next segment!
    str  w9, [sp, #84]          // consumed_rec_bytes

    cmp  w23, #2                // IGNORE_COMPAT_CCS
    b.eq 60f
    cmp  w23, #5                // CLOSE_NOTIFY_OR_ALERT
    b.eq 85f
    cmp  w23, #1                // PROCESS_CLIENT_HELLO
    b.eq 20f
    cmp  w23, #3                // DECRYPT_HANDSHAKE_FIN
    b.eq 30f
    cmp  w23, #4                // DECRYPT_APP_DATA
    b.eq 40f
    b    80f

20: // Action 1: ClientHello!
    mov  x0, x26
    add  x1, x28, #5
    mov  w2, w24
    mov  x3, x25
    bl   tls13_handle_client_hello
    cbz  x0, 80f
    str  w0, [sp, #72]          // wire bytes of ServerHello..Finished to send!
    b    60f

30: // Action 3: Decrypt Client Finished (into scratch WS_SCRATCH_COW_OFF + 0x1C0000)
    ldr  x9, [x19, #ST_WS_BASE]
    movz x10, #0x0000
    movk x10, #0x009c, lsl #16  // 0x9C0000
    add  x10, x9, x10
    str  x10, [sp, #88]

    mov  x0, x26
    mov  x1, x28
    mov  w2, w24
    mov  x3, x10
    bl   tls13_decrypt_record
    cmp  w0, #21                // client sent encrypted alert
    b.eq 85f
    cmp  w0, #22                // inner Handshake
    b.ne 80f
    cmp  w1, #36                // Finished = 4B hdr (14 00 00 20) + 32B verify_data
    b.ne 80f

    ldr  x10, [sp, #88]
    ldrb w9, [x10, #0]
    cmp  w9, #20
    b.ne 80f
    ldrb w9, [x10, #1]
    cbnz w9, 80f
    ldrb w9, [x10, #2]
    cbnz w9, 80f
    ldrb w9, [x10, #3]
    cmp  w9, #32
    b.ne 80f

    add  x0, x10, #4
    mov  x12, #TLSS_CLI_FIN_KEY
    add  x1, x26, x12
    bl   crypto_eq32
    cbz  x0, 80f                // forged ClientFinished rejected!

    // Client Finished verified! Switch client RX keys to c_ap_traffic (cli_seq = 0) & mark ESTABLISHED (2)!
    str  xzr, [x26, #TLSS_CLI_SEQ]
    add  x0, x26, #TLSS_C_AP_TRAFFIC
    addr x1, str_tls_key
    mov  w2, #3
    mov  x3, #0
    mov  w4, #0
    mov  w5, #32
    add  x6, x26, #TLSS_RX_KEY
    bl   crypto_hkdf_expand_label

    add  x0, x26, #TLSS_C_AP_TRAFFIC
    addr x1, str_tls_iv
    mov  w2, #2
    mov  x3, #0
    mov  w4, #0
    mov  w5, #12
    add  x6, x26, #TLSS_RX_IV
    bl   crypto_hkdf_expand_label

    mov  w9, #2
    str  w9, [x26, #TLSS_STATE]
    ldr  x9, [x19, #ST_TLS_HANDSHAKES]
    add  x9, x9, #1
    str  x9, [x19, #ST_TLS_HANDSHAKES]
    b    60f

40: // Action 4: Decrypt ApplicationData into scratch 0x9C0000 and append to slot's 64 KiB HTTP RX buffer!
    ldr  x9, [x19, #ST_WS_BASE]
    movz x10, #0x0000
    movk x10, #0x009c, lsl #16
    add  x10, x9, x10
    str  x10, [sp, #88]

    mov  x0, x26
    mov  x1, x28
    mov  w2, w24
    mov  x3, x10
    bl   tls13_decrypt_record
    cmp  w0, #21                // encrypted close_notify alert
    b.eq 85f
    cmp  w0, #22                // ignore post-handshake client message if any
    b.eq 60f
    cmp  w0, #23                // ApplicationData
    b.ne 80f

    // Append w1 plaintext HTTP bytes to TCP slot w22's 64 KiB HTTP RX buffer
    mov  x12, #ST_TCP_TABLE
    add  x13, x19, x12
    and  x14, x22, #15
    add  x13, x13, x14, lsl #6  // tcp_slot_ptr
    ldr  w15, [x13, #TCS_RX_LEN]
    add  w16, w15, w1
    mov  w17, #65520
    cmp  w16, w17
    b.hi 80f

    str  x13, [sp, #40]
    str  w16, [sp, #48]
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TCP_RX_OFF
    add  x9, x9, x10
    add  x9, x9, x14, lsl #16   // slot http_rx_buf
    str  x9, [sp, #56]

    add  x0, x9, w15, uxtw
    ldr  x10, [sp, #88]
    uxtw x2, w1
    mov  x1, x10
    bl   mem_copy_bytes

    ldr  x9,  [sp, #56]
    ldr  w16, [sp, #48]
    ldr  x13, [sp, #40]
    strb wzr, [x9, w16, uxtw]
    str  w16, [x13, #TCS_RX_LEN]

60: // Shift remaining bytes in TLSS_ENC_BUF down by consumed_rec_bytes [sp + 84]
    ldr  w9, [sp, #84]
    ldr  w10, [x26, #TLSS_ENC_LEN]
    sub  w10, w10, w9
    str  w10, [x26, #TLSS_ENC_LEN]
    cbz  w10, 61f
    mov  x12, #TLSS_ENC_BUF
    add  x0, x26, x12
    add  x1, x0, w9, uxtw
    uxtw x2, w10
    bl   mem_copy_bytes
61: b    1b

70: // Finished consuming all complete records currently in TLSS_ENC_BUF:
    // 1) If we are in ESTABLISHED (state 2) and slot's HTTP RX buffer has a complete HTTP/MCP request,
    //    execute beacon_handle_http(is_tls=1) and encrypt response into TLS 1.3 ApplicationData records!
    ldr  w9, [x26, #TLSS_STATE]
    cmp  w9, #2
    b.ne 75f
    mov  x12, #ST_TCP_TABLE
    add  x13, x19, x12
    and  x14, x22, #15
    add  x13, x13, x14, lsl #6
    ldr  w1, [x13, #TCS_RX_LEN]
    cbz  w1, 75f

    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TCP_RX_OFF
    add  x0, x9, x10
    add  x0, x0, x14, lsl #16
    bl   http_check_complete
    cbz  x0, 75f

    // Evaluate HTTP/MCP request into plaintext scratch WS_SCRATCH_COW_OFF + 0x100000 (512 KiB at WS + 0x900000)!
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TCP_RX_OFF
    add  x0, x9, x10
    and  x14, x22, #15
    add  x0, x0, x14, lsl #16
    mov  x12, #ST_TCP_TABLE
    add  x13, x19, x12
    add  x13, x13, x14, lsl #6
    ldr  w1, [x13, #TCS_RX_LEN]
    str  wzr, [x13, #TCS_RX_LEN]

    movz x10, #0x0000
    movk x10, #0x0090, lsl #16  // WS + 0x900000 (512 KiB plaintext HTTP response scratch)
    add  x2, x9, x10
    mov  w3, #1                 // is_tls = 1 (sets HSTS header!)
    bl   beacon_handle_http
    mov  w27, w0                // total plaintext HTTP response bytes!

    // Encrypt HTTP response in <= 8192-byte TLS 1.3 ApplicationData records into wire buffer x25 (starting after any pending flight)
    ldr  w9, [sp, #72]
    add  x28, x25, w9, uxtw     // wire cursor
    mov  w24, #0                // plain offset

72: sub  w9, w27, w24
    mov  w10, #8192
    cmp  w9, w10
    csel w3, w9, w10, ls        // chunk_len = min(rem, 8192)
    ldr  x9, [x19, #ST_WS_BASE]
    movz x10, #0x0000
    movk x10, #0x0090, lsl #16
    add  x2, x9, x10
    add  x2, x2, w24, uxtw
    mov  x0, x26
    mov  x1, x28
    mov  w4, #23                // inner_type = ApplicationData
    str  w3, [sp, #80]
    bl   tls13_append_encrypted_record
    mov  x28, x0
    ldr  w3, [sp, #80]
    add  w24, w24, w3
    cmp  w24, w27
    b.lo 72b

    // Append RFC 8446 encrypted close_notify alert ([0x01, 0x00], inner_type = 21) so OpenSSL 3.x sees clean EOF!
    mov  w9, #1
    strb w9, [sp, #80]
    strb wzr, [sp, #81]
    mov  x0, x26
    mov  x1, x28
    add  x2, sp, #80
    mov  w3, #2
    mov  w4, #21                // inner_type = Alert
    bl   tls13_append_encrypted_record
    mov  x28, x0

    mov  w9, #3
    str  w9, [x26, #TLSS_STATE]
    mov  w0, #2                 // SEND_TLS_HTTP_AND_CLOSE
    sub  x1, x28, x25
    b    99f

75: ldr  w1, [sp, #72]
    cbz  w1, 76f
    mov  w0, #1                 // SEND_TLS_HANDSHAKE_FLIGHT
    b    99f
76: mov  w0, #0                 // NEED_MORE_TCP_DATA
    mov  w1, #0
    b    99f

80: // Fatal TLS protocol / MAC / handshake alert (21 03 03 00 02 02 50)
    mov  w9, #21
    strb w9, [x25, #0]
    mov  w9, #3
    strb w9, [x25, #1]
    strb w9, [x25, #2]
    strb wzr, [x25, #3]
    mov  w9, #2
    strb w9, [x25, #4]
    strb w9, [x25, #5]
    mov  w9, #80                // internal_error / bad_record_mac
    strb w9, [x25, #6]
    mov  w9, #3
    str  w9, [x26, #TLSS_STATE]
    mov  w0, #3
    mov  w1, #7
    b    99f

85: mov  w9, #3
    str  w9, [x26, #TLSS_STATE]
    mov  w0, #3
    mov  w1, #0

99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    ret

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

// NIST P-256 (secp256r1) 4-Limb Little-Endian Constants & RFC 6979 A.2.5 Test Vector
.balign 8
tbl_p256_p:
    .quad 0xffffffffffffffff, 0x00000000ffffffff, 0x0000000000000000, 0xffffffff00000001
tbl_p256_p_minus_2:
    .quad 0xfffffffffffffffd, 0x00000000ffffffff, 0x0000000000000000, 0xffffffff00000001
tbl_p256_one_mont_p:
    .quad 0x0000000000000001, 0xffffffff00000000, 0xffffffffffffffff, 0x00000000fffffffe
tbl_p256_gx_mont:
    .quad 0x79e730d418a9143c, 0x75ba95fc5fedb601, 0x79fb732b77622510, 0x18905f76a53755c6
tbl_p256_gy_mont:
    .quad 0xddf25357ce95560a, 0x8b4ab8e4ba19e45c, 0xd2e88688dd21f325, 0x8571ff1825885d85
tbl_p256_n:
    .quad 0xf3b9cac2fc632551, 0xbce6faada7179e84, 0xffffffffffffffff, 0xffffffff00000000
tbl_p256_n_minus_2:
    .quad 0xf3b9cac2fc63254f, 0xbce6faada7179e84, 0xffffffffffffffff, 0xffffffff00000000
tbl_p256_r2_n:
    .quad 0x83244c95be79eea2, 0x4699799c49bd6fa6, 0x2845b2392b6bec59, 0x66e12d94f3d95620
tbl_p256_one_mont_n:
    .quad 0x0c46353d039cdaaf, 0x4319055258e8617b, 0x0000000000000000, 0x00000000ffffffff
tbl_p256_nhalf_p1:
    .quad 0x79dce5617e3192a9, 0xde737d56d38bcf42, 0x7fffffffffffffff, 0x7fffffff80000000
tbl_p256_n0_inv:
    .quad 0xccd1c8aaee00bc4f

tbl_post_p256_d:
    .byte 0xc9,0xaf,0xa9,0xd8,0x45,0xba,0x75,0x16,0x6b,0x5c,0x21,0x57,0x67,0xb1,0xd6,0x93
    .byte 0x4e,0x50,0xc3,0xdb,0x36,0xe8,0x9b,0x12,0x7b,0x8a,0x62,0x2b,0x12,0x0f,0x67,0x21
tbl_post_p256_qx:
    .byte 0x60,0xfe,0xd4,0xba,0x25,0x5a,0x9d,0x31,0xc9,0x61,0xeb,0x74,0xc6,0x35,0x6d,0x68
    .byte 0xc0,0x49,0xb8,0x92,0x3b,0x61,0xfa,0x6c,0xe6,0x69,0x62,0x2e,0x60,0xf2,0x9f,0xb6
tbl_post_p256_qy:
    .byte 0x79,0x03,0xfe,0x10,0x08,0xb8,0xbc,0x99,0xa4,0x1a,0xe9,0xe9,0x56,0x28,0xbc,0x64
    .byte 0xf2,0xf1,0xb2,0x0c,0x2d,0x7e,0x9f,0x51,0x77,0xa3,0xc2,0x94,0xd4,0x46,0x22,0x99

.balign 8
tbl_alpn_h1_str:
    .byte 0x68,0x74,0x74,0x70,0x2f,0x31,0x2e,0x31
tbl_tls13_ee_alpn_h1:
    .byte 0x08,0x00,0x00,0x11,0x00,0x0f,0x00,0x10,0x00,0x0b,0x00,0x09,0x08
    .byte 0x68,0x74,0x74,0x70,0x2f,0x31,0x2e,0x31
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

// Zero-key ASN.1 DER X.509v3 Ed25519 Certificate Template (289B; TBS=+4..214, Pub=+131..162, Sig=+225..288)
tbl_x509_ed25519_tmpl:
    .byte 0x30,0x82,0x01,0x1d,0x30,0x81,0xd0,0xa0,0x03,0x02,0x01,0x02,0x02,0x14,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x30,0x05,0x06,0x03,0x2b,0x65,0x70,0x30,0x15,0x31,0x13,0x30,0x11,0x06
    .byte 0x03,0x55,0x04,0x03,0x0c,0x0a,0x61,0x64,0x61,0x6d,0x61,0x6e,0x74,0x2e,0x6f,0x73
    .byte 0x30,0x1e,0x17,0x0d,0x32,0x36,0x30,0x31,0x30,0x31,0x30,0x30,0x30,0x30,0x30,0x30
    .byte 0x5a,0x17,0x0d,0x33,0x36,0x31,0x32,0x33,0x31,0x32,0x33,0x35,0x39,0x35,0x39,0x5a
    .byte 0x30,0x15,0x31,0x13,0x30,0x11,0x06,0x03,0x55,0x04,0x03,0x0c,0x0a,0x61,0x64,0x61
    .byte 0x6d,0x61,0x6e,0x74,0x2e,0x6f,0x73,0x30,0x2a,0x30,0x05,0x06,0x03,0x2b,0x65,0x70
    .byte 0x03,0x21,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0xa3,0x32,0x30,0x30,0x30,0x1d,0x06,0x03,0x55,0x1d,0x0e,0x04,0x16
    .byte 0x04,0x14,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x30,0x0f,0x06,0x03,0x55,0x1d,0x13,0x01,0x01,0xff
    .byte 0x04,0x05,0x30,0x03,0x01,0x01,0xff,0x30,0x05,0x06,0x03,0x2b,0x65,0x70,0x03,0x41
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    .byte 0x00

str_tls_derived:    .asciz "derived"
str_tls_c_hs:       .asciz "c hs traffic"
str_tls_s_hs:       .asciz "s hs traffic"
str_tls_c_ap:       .asciz "c ap traffic"
str_tls_s_ap:       .asciz "s ap traffic"
str_tls_key:        .asciz "key"
str_tls_iv:         .asciz "iv"
str_tls_finished:   .asciz "finished"
str_tls_cv_ctx:     .asciz "TLS 1.3, server CertificateVerify"

.section .text.boot,"ax"
