// ============================================================================
// 4B. NIST P-256 (secp256r1) 4-Limb CIOS Montgomery & ECDSA-SHA256 (0x0403)
//     Everything that touches a private key or a nonce runs the same instructions and reads the same addresses for
//     every value; tests/security/test_crypto.py compares traces.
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
// Input: x0=out_mont, x1=a_mont, x2=exp_limbs, x3=mod, x4=m0_inv, x5=one_mont. The branches follow the public exponent.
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

// --- Point arithmetic: the complete projective formulas of Renes, Costello and Batina (2016) for a = -3 ---
// They hold for every pair of points, the identity (0 : 1 : 0) and equal or opposite inputs included, so there is no
// exceptional case to test for. Each formula is a public list of field operations run over a frame of 32-byte values.
.equ P256_FRAME,            480
.equ P_X1, 0
.equ P_Y1, 1
.equ P_Z1, 2
.equ P_X2, 3
.equ P_Y2, 4
.equ P_Z2, 5
.equ P_X3, 6
.equ P_Y3, 7
.equ P_Z3, 8
.equ P_T0, 9
.equ P_T1, 10
.equ P_T2, 11
.equ P_T3, 12
.equ P_T4, 13
.equ P_B,  14
.equ P_MUL, 1
.equ P_ADD, 2
.equ P_SUB, 3
.macro fe dst, a, op, b
    .byte P_\op, P_\dst, P_\a, P_\b
.endm

// x0 = formula, x1 = frame. Runs it, then moves (X3 : Y3 : Z3) to (X1 : Y1 : Z1).
p256_run:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  x23, x1
1:  ldr  w9, [x22], #4
    cbz  w9, 4f
    ubfx w10, w9, #8, #8
    add  x0, x23, x10, lsl #5
    ubfx w10, w9, #16, #8
    add  x1, x23, x10, lsl #5
    lsr  w10, w9, #24
    add  x2, x23, x10, lsl #5
    and  w9, w9, #255
    cmp  w9, #P_ADD
    b.eq 2f
    b.hi 3f
    bl   p256_mul_p
    b    1b
2:  bl   p256_add_p
    b    1b
3:  bl   p256_sub_p
    b    1b
4:  mov  x0, x23
    add  x1, x23, #(P_X3 * 32)
    mov  x2, #96
    bl   mem_copy_bytes
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// (X2 : Y2 : Z2) of the frame at x0 = comb entry w1 (0..15; 0 is the identity). Reads the whole table every time.
p256_comb_select:
    addr x9, tbl_p256_comb
    mov  x2, xzr
    mov  x3, xzr
    mov  x4, xzr
    mov  x5, xzr
    mov  x6, xzr
    mov  x7, xzr
    mov  x8, xzr
    mov  x10, xzr
    mov  w11, #1
1:  cmp  w11, w1
    csetm x12, eq
    ldp  x13, x14, [x9], #16
    and  x13, x13, x12
    and  x14, x14, x12
    orr  x2, x2, x13
    orr  x3, x3, x14
    ldp  x13, x14, [x9], #16
    and  x13, x13, x12
    and  x14, x14, x12
    orr  x4, x4, x13
    orr  x5, x5, x14
    ldp  x13, x14, [x9], #16
    and  x13, x13, x12
    and  x14, x14, x12
    orr  x6, x6, x13
    orr  x7, x7, x14
    ldp  x13, x14, [x9], #16
    and  x13, x13, x12
    and  x14, x14, x12
    orr  x8, x8, x13
    orr  x10, x10, x14
    add  w11, w11, #1
    cmp  w11, #16
    b.lo 1b
    stp  x2, x3, [x0, #(P_X2 * 32)]
    stp  x4, x5, [x0, #(P_X2 * 32 + 16)]
    // Digit 0: Y = 1, Z = 0. Any other digit: Z = 1.
    cmp  w1, #0
    csetm x12, eq
    addr x9, tbl_p256_one_mont_p
    ldp  x13, x14, [x9, #0]
    ldp  x15, x16, [x9, #16]
    and  x2, x13, x12
    and  x3, x14, x12
    and  x4, x15, x12
    and  x5, x16, x12
    orr  x6, x6, x2
    orr  x7, x7, x3
    orr  x8, x8, x4
    orr  x10, x10, x5
    stp  x6, x7, [x0, #(P_Y2 * 32)]
    stp  x8, x10, [x0, #(P_Y2 * 32 + 16)]
    bic  x13, x13, x12
    bic  x14, x14, x12
    bic  x15, x15, x12
    bic  x16, x16, x12
    stp  x13, x14, [x0, #(P_Z2 * 32)]
    stp  x15, x16, [x0, #(P_Z2 * 32 + 16)]
    ret

// Affine (x, y) of [k]G, constant time in k: x0 = x limbs out, x1 = y limbs out, x2 = k limbs (any 256-bit value).
// Returns w0 = 1, or 0 when the result is the identity (k = 0 mod n).
// Comb of 4 teeth by 64 columns. The accumulator starts at (0 : r : 0) with r random, which blinds every coordinate.
p256_scalar_base:
    sub  sp, sp, #(64 + P256_FRAME)
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2

    add  x0, sp, #64
    mov  x1, #P256_FRAME
    bl   mem_zero_bytes
    add  x0, sp, #(64 + P_Y1 * 32)
    mov  x1, #32
    bl   crypto_random
    add  x0, sp, #(64 + P_Y1 * 32)
    mov  x1, x0
    addr x2, tbl_p256_p
    mov  w3, #0
    bl   p256_sub_cond
    add  x0, sp, #(64 + P_B * 32)
    addr x1, tbl_p256_b_mont
    bl   p256_copy32

    mov  w25, #63
1:  addr x0, prog_p256_double
    add  x1, sp, #64
    bl   p256_run
    ldp  x9, x10, [x24, #0]
    ldp  x11, x12, [x24, #16]
    lsr  x9, x9, x25
    lsr  x10, x10, x25
    lsr  x11, x11, x25
    lsr  x12, x12, x25
    and  w1, w9, #1
    bfi  w1, w10, #1, #1
    bfi  w1, w11, #2, #1
    bfi  w1, w12, #3, #1
    add  x0, sp, #64
    bl   p256_comb_select
    addr x0, prog_p256_add
    add  x1, sp, #64
    bl   p256_run
    subs w25, w25, #1
    b.pl 1b

    // x = X/Z, y = Y/Z, out of Montgomery form. Z = 0 inverts to 0.
    add  x0, sp, #(64 + P_T0 * 32)
    add  x1, sp, #(64 + P_Z1 * 32)
    addr x2, tbl_p256_p_minus_2
    addr x3, tbl_p256_p
    mov  x4, #1
    addr x5, tbl_p256_one_mont_p
    bl   p256_mod_inv
    mov  x9, #1
    stp  x9,  xzr, [sp, #(64 + P_T1 * 32)]
    stp  xzr, xzr, [sp, #(64 + P_T1 * 32 + 16)]
    add  x0, sp, #(64 + P_X1 * 32)
    add  x1, sp, #(64 + P_X1 * 32)
    add  x2, sp, #(64 + P_T0 * 32)
    bl   p256_mul_p
    add  x0, sp, #(64 + P_Y1 * 32)
    add  x1, sp, #(64 + P_Y1 * 32)
    add  x2, sp, #(64 + P_T0 * 32)
    bl   p256_mul_p
    mov  x0, x22
    add  x1, sp, #(64 + P_X1 * 32)
    add  x2, sp, #(64 + P_T1 * 32)
    bl   p256_mul_p
    mov  x0, x23
    add  x1, sp, #(64 + P_Y1 * 32)
    add  x2, sp, #(64 + P_T1 * 32)
    bl   p256_mul_p

    add  x0, sp, #(64 + P_Z1 * 32)
    bl   p256_is_zero
    eor  w22, w0, #1
    add  x0, sp, #64
    mov  x1, #P256_FRAME
    bl   mem_zero_bytes
    mov  w0, w22
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #(64 + P256_FRAME)
    ret

// w0 = 1 when the limbs at x0 are a valid scalar, 1 <= k < n. Constant time.
p256_scalar_valid:
    ldp  x9,  x10, [x0, #0]
    ldp  x11, x12, [x0, #16]
    addr x1, tbl_p256_n
    ldp  x13, x14, [x1, #0]
    ldp  x15, x16, [x1, #16]
    subs xzr, x9,  x13
    sbcs xzr, x10, x14
    sbcs xzr, x11, x15
    sbcs xzr, x12, x16
    cset w1, cc
    orr  x9,  x9,  x10
    orr  x11, x11, x12
    orr  x9,  x9,  x11
    cmp  x9,  #0
    csel w0, wzr, w1, eq
    ret

// Uncompressed 65-byte public key (04 || x || y): x0 = priv_be32, x1 = pub65 out.
// Returns w0 = 1, or 0 when the private key is not in 1..n-1.
crypto_p256_pubkey:
    sub  sp, sp, #128
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x22, x1
    // k_limbs at [sp+32..63], qx_limbs at [sp+64..95], qy_limbs at [sp+96..127]
    mov  x1, x0
    add  x0, sp, #32
    bl   p256_be32_to_limbs
    add  x0, sp, #32
    bl   p256_scalar_valid
    cbz  w0, 9f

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
    ldr  w0, [sp, #24]

9:  stp  xzr, xzr, [sp, #32]
    stp  xzr, xzr, [sp, #48]
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #128
    b    crypto_scrub_stack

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

// ECDSA P-256 with SHA-256, DER output, low S. The nonce is RFC 6979's HMAC-DRBG with the additional data of its
// Section 3.6 (none gives the published deterministic signatures).
// x0 = priv_be32, x1 = msg, x2 = msg_len, x3 = DER out (at most 72 bytes), x4 = additional data, x5 = its length (<= 32)
// Returns w0 = signature length, or 0 when the private key is not in 1..n-1.
ecdsa_p256_sign:
    sub  sp, sp, #544
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    // [sp +  64] z    [sp +  96] d     [sp + 128] k      [sp + 160] r       [sp + 192] s, R.y
    // [sp + 224] k^-1 (Montgomery)     [sp + 256] [sp + 288] scratch        [sp + 320] HMAC key K
    // [sp + 352] V || tag || int2octets(d) || bits2octets(hash) || additional data (32 + 1 + 32 + 32 + 32)
    mov  x22, x0
    mov  x25, x3
    mov  x26, x4
    mov  x24, x5
    addr x9, tbl_p256_n0_inv
    ldr  x27, [x9, #0]

    // z = SHA256(msg) mod n
    mov  x0, x1
    mov  x1, x2
    add  x2, sp, #256
    bl   crypto_sha256
    add  x0, sp, #64
    add  x1, sp, #256
    bl   p256_be32_to_limbs
    add  x0, sp, #64
    add  x1, sp, #64
    addr x2, tbl_p256_n
    mov  w3, #0
    bl   p256_sub_cond

    add  x0, sp, #96
    mov  x1, x22
    bl   p256_be32_to_limbs
    add  x0, sp, #96
    bl   p256_scalar_valid
    cbz  w0, 9f

    // K = 0..0, V = 1..1; K = HMAC(K, V || t || d || z || extra), V = HMAC(K, V) for t = 0, 1
    stp  xzr, xzr, [sp, #320]
    stp  xzr, xzr, [sp, #336]
    mov  x9, #0x0101010101010101
    stp  x9,  x9,  [sp, #352]
    stp  x9,  x9,  [sp, #368]
    add  x0, sp, #(352 + 33)
    mov  x1, x22
    mov  x2, #32
    bl   mem_copy_bytes
    add  x0, sp, #(352 + 65)
    add  x1, sp, #64
    bl   p256_limbs_to_be32
    add  x0, sp, #(352 + 97)
    mov  x1, x26
    mov  x2, x24
    bl   mem_copy_bytes
    mov  w26, #0
1:  strb w26, [sp, #(352 + 32)]
    add  x3, x24, #97
    bl   ecdsa_drbg_step
    add  w26, w26, #1
    cmp  w26, #2
    b.lo 1b

2:  // Next candidate: k = V = HMAC(K, V)
    bl   ecdsa_drbg_v
    add  x0, sp, #128
    add  x1, sp, #352
    bl   p256_be32_to_limbs
    add  x0, sp, #128
    bl   p256_scalar_valid
    cbz  w0, 7f

    // r = ([k]G).x mod n
    add  x0, sp, #160
    add  x1, sp, #192
    add  x2, sp, #128
    bl   p256_scalar_base
    cbz  w0, 7f
    add  x0, sp, #160
    add  x1, sp, #160
    addr x2, tbl_p256_n
    mov  w3, #0
    bl   p256_sub_cond
    add  x0, sp, #160
    bl   p256_is_zero
    cbnz w0, 7f

    // s = k^-1 (z + r d) mod n
    add  x0, sp, #224
    add  x1, sp, #128
    bl   p256_to_mont_n
    add  x0, sp, #224
    add  x1, sp, #224
    addr x2, tbl_p256_n_minus_2
    addr x3, tbl_p256_n
    mov  x4, x27
    addr x5, tbl_p256_one_mont_n
    bl   p256_mod_inv
    add  x0, sp, #256
    add  x1, sp, #160
    bl   p256_to_mont_n
    add  x0, sp, #288
    add  x1, sp, #96
    bl   p256_to_mont_n
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #288
    bl   p256_mul_n
    add  x0, sp, #288
    add  x1, sp, #64
    bl   p256_to_mont_n
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #288
    addr x3, tbl_p256_n
    bl   p256_mod_add
    add  x0, sp, #256
    add  x1, sp, #256
    add  x2, sp, #224
    bl   p256_mul_n
    mov  x9, #1
    stp  x9,  xzr, [sp, #288]
    stp  xzr, xzr, [sp, #304]
    add  x0, sp, #192
    add  x1, sp, #256
    add  x2, sp, #288
    bl   p256_mul_n
    add  x0, sp, #192
    bl   p256_is_zero
    cbnz w0, 7f

    // s = min(s, n - s), without a branch on which one it was
    ldp  x9,  x10, [sp, #192]
    ldp  x11, x12, [sp, #208]
    addr x0, tbl_p256_n
    ldp  x14, x15, [x0, #0]
    ldp  x16, x17, [x0, #16]
    subs x1, x14, x9
    sbcs x2, x15, x10
    sbcs x3, x16, x11
    sbc  x4, x17, x12
    addr x0, tbl_p256_nhalf_p1
    ldp  x14, x15, [x0, #0]
    ldp  x16, x17, [x0, #16]
    subs xzr, x9,  x14
    sbcs xzr, x10, x15
    sbcs xzr, x11, x16
    sbcs xzr, x12, x17
    csel x9,  x1, x9,  cs
    csel x10, x2, x10, cs
    csel x11, x3, x11, cs
    csel x12, x4, x12, cs
    stp  x9,  x10, [sp, #192]
    stp  x11, x12, [sp, #208]

    // SEQUENCE { INTEGER r, INTEGER s }
    add  x0, sp, #256
    add  x1, sp, #160
    bl   p256_limbs_to_be32
    add  x0, sp, #288
    add  x1, sp, #192
    bl   p256_limbs_to_be32
    add  x0, x25, #2
    add  x1, sp, #256
    bl   asn1_put_u256_int
    add  x1, sp, #288
    bl   asn1_put_u256_int
    sub  w10, w0, w25
    sub  w10, w10, #2           // body length
    mov  w11, #0x30
    strb w11, [x25, #0]
    strb w10, [x25, #1]
    add  w0, w10, #2

9:  mov  w22, w0
    add  x0, sp, #64
    mov  x1, #480
    bl   mem_zero_bytes
    mov  w0, w22
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #544
    b    crypto_scrub_stack

7:  // Rejected candidate: K = HMAC(K, V || 0), V = HMAC(K, V), then try the next V
    strb wzr, [sp, #(352 + 32)]
    mov  x3, #33
    bl   ecdsa_drbg_step
    b    2b

// The next two work on their caller's frame, K at [sp + 320] and V at [sp + 352].
ecdsa_drbg_step:                // K = HMAC(K, V || x3 - 32 more bytes), V = HMAC(K, V)
    stp  x29, x30, [sp, #-16]!
    add  x0, sp, #(16 + 320)
    mov  x1, #32
    add  x2, sp, #(16 + 352)
    add  x4, sp, #(16 + 320)
    bl   crypto_hmac_sha256
    ldp  x29, x30, [sp], #16
    // fall through
ecdsa_drbg_v:                   // V = HMAC(K, V)
    add  x0, sp, #320
    mov  x1, #32
    add  x2, sp, #352
    mov  x3, #32
    add  x4, sp, #352
    b    crypto_hmac_sha256

p256_to_mont_n:                 // out (x0) = a (x1) * 2^256 mod n
    addr x2, tbl_p256_r2_n
p256_mul_n:                     // out (x0) = a (x1) * b (x2) * 2^-256 mod n
    addr x3, tbl_p256_n
    addr x4, tbl_p256_n0_inv
    ldr  x4, [x4]
    b    p256_mont_mul

// The signature every key of this machine uses: a nonce hedged with 32 fresh random bytes, so neither a repeated
// message nor a weak generator alone exposes the key.
// x0 = priv_be32, x1 = msg, x2 = msg_len, x3 = DER out. Returns w0 = length (0 = invalid private key).
crypto_p256_sign_der:
    sub  sp, sp, #80
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  x24, x2
    mov  x25, x3
    add  x0, sp, #48
    mov  x1, #32
    bl   crypto_random
    mov  x0, x22
    mov  x1, x23
    mov  x2, x24
    mov  x3, x25
    add  x4, sp, #48
    mov  x5, #32
    bl   ecdsa_p256_sign
    stp  xzr, xzr, [sp, #48]
    stp  xzr, xzr, [sp, #64]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #80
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

.section .rodata.boot,"a"
// NIST P-256 (secp256r1) 4-Limb Little-Endian Constants & RFC 6979 A.2.5 Test Vector
.balign 8
tbl_p256_p:
    .quad 0xffffffffffffffff, 0x00000000ffffffff, 0x0000000000000000, 0xffffffff00000001
tbl_p256_p_minus_2:
    .quad 0xfffffffffffffffd, 0x00000000ffffffff, 0x0000000000000000, 0xffffffff00000001
tbl_p256_one_mont_p:
    .quad 0x0000000000000001, 0xffffffff00000000, 0xffffffffffffffff, 0x00000000fffffffe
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
// RFC 6979 A.2.5, SHA-256, message "test"; its s is already the low one
tbl_post_p256_sig:
    .byte 0x30,0x45,0x02,0x21,0x00
    .byte 0xf1,0xab,0xb0,0x23,0x51,0x83,0x51,0xcd,0x71,0xd8,0x81,0x56,0x7b,0x1e,0xa6,0x63
    .byte 0xed,0x3e,0xfc,0xf6,0xc5,0x13,0x2b,0x35,0x4f,0x28,0xd3,0xb0,0xb7,0xd3,0x83,0x67
    .byte 0x02,0x20
    .byte 0x01,0x9f,0x41,0x13,0x74,0x2a,0x2b,0x14,0xbd,0x25,0x92,0x6b,0x49,0xc6,0x49,0x15
    .byte 0x5f,0x26,0x7e,0x60,0xd3,0x81,0x4b,0x4c,0x0c,0xc8,0x42,0x50,0xe4,0x6f,0x00,0x83
tbl_post_p256_sig_end:
.balign 8
// Fixed-base comb: entry d-1 = sum of 2^(64 t) G over the bits t of d, affine, Montgomery form
tbl_p256_comb:
    .quad 0x79e730d418a9143c, 0x75ba95fc5fedb601, 0x79fb732b77622510, 0x18905f76a53755c6
    .quad 0xddf25357ce95560a, 0x8b4ab8e4ba19e45c, 0xd2e88688dd21f325, 0x8571ff1825885d85
    .quad 0x4f922fc516a0d2bb, 0x0d5cc16c1a623499, 0x9241cf3a57c62c8b, 0x2f5e6961fd1b667f
    .quad 0x5c15c70bf5a01797, 0x3d20b44d60956192, 0x04911b37071fdb52, 0xf648f9168d6f0f7b
    .quad 0x9e566847e137bbbc, 0xe434469e8a6a0bec, 0xb1c4276179d73463, 0x5abe0285133d0015
    .quad 0x92aa837cc04c7dab, 0x573d9f4c43260c07, 0x0c93156278e6cc37, 0x94bb725b6b6f7383
    .quad 0x62a8c244bfe20925, 0x91c19ac38fdce867, 0x5a96a5d5dd387063, 0x61d587d421d324f6
    .quad 0xe87673a2a37173ea, 0x2384800853778b65, 0x10f8441e05bab43e, 0xfa11fe124621efbe
    .quad 0x1c891f2b2cb19ffd, 0x01ba8d5bb1923c23, 0xb6d03d678ac5ca8e, 0x586eb04c1f13bedc
    .quad 0x0c35c6e527e8ed09, 0x1e81a33c1819ede2, 0x278fd6c056c652fa, 0x19d5ac0870864f11
    .quad 0x62577734d2b533d5, 0x673b8af6a1bdddc0, 0x577e7c9aa79ec293, 0xbb6de651c3b266b1
    .quad 0xe7e9303ab65259b3, 0xd6a0afd3d03a7480, 0xc5ac83d19b3cfc27, 0x60b4619a5d18b99b
    .quad 0xbd6a38e11ae5aa1c, 0xb8b7652b49e73658, 0x0b130014ee5f87ed, 0x9d0f27b2aeebffcd
    .quad 0xca9246317a730a55, 0x9c955b2fddbbc83a, 0x07c1dfe0ac019a71, 0x244a566d356ec48d
    .quad 0x56f8410ef4f8b16a, 0x97241afec47b266a, 0x0a406b8e6d9c87c1, 0x803f3e02cd42ab1b
    .quad 0x7f0309a804dbec69, 0xa83b85f73bbad05f, 0xc6097273ad8e197f, 0xc097440e5067adc1
    .quad 0x846a56f2c379ab34, 0xa8ee068b841df8d1, 0x20314459176c68ef, 0xf1af32d5915f1f30
    .quad 0x99c375315d75bd50, 0x837cffbaf72f67bc, 0x0613a41848d7723f, 0x23d0f130e2d41c8b
    .quad 0xed93e225d5be5a2b, 0x6fe799835934f3c6, 0x4314092622626ffc, 0x50bbb4d97990216a
    .quad 0x378191c6e57ec63e, 0x65422c40181dcdb2, 0x41a8099b0236e0f6, 0x2b10011801fe49c3
    .quad 0xfc68b5c59b391593, 0xc385f5a2598270fc, 0x7144f3aad19adcbb, 0xdd55899983fbae0c
    .quad 0x93b88b8e74b82ff4, 0xd2e03c4071e734c9, 0x9a7a9eaf43c0322a, 0xe6e4c551149d6041
    .quad 0x5fe14bfe80ec21fe, 0xf6ce116ac255be82, 0x98bc5a072f4a5d67, 0xfad27148db7e63af
    .quad 0x90c0b6ac29ab05b3, 0x37a9a83c4e251ae6, 0x0a7dc875c2aade7d, 0x77387de39f0e1a84
    .quad 0x1e9ecc49a56c0dd7, 0xa5cffcd846086c74, 0x8f7a1408f505aece, 0xb37b85c0bef0c47e
    .quad 0x3596b6e4cc0e6a8f, 0xfd6d4bbf6b388f23, 0xaba453fac39cef4e, 0x9c135ac8f9f628d5
    .quad 0x0a1c729495c8f8be, 0x2961c4803bf362bf, 0x9e418403df63d4ac, 0xc109f9cb91ece900
    .quad 0xc2d095d058945705, 0xb9083d96ddeb85c0, 0x84692b8d7a40449b, 0x9bc3344f2eee1ee1
    .quad 0x0d5ae35642913074, 0x55491b2748a542b1, 0x469ca665b310732a, 0x29591d525f1a4cc1
    .quad 0xe76f5b6bb84f983f, 0xbe7eef419f5f84e1, 0x1200d49680baa189, 0x6376551f18ef332c
tbl_p256_b_mont:
    .quad 0xd89cdf6229c4bddf, 0xacf005cd78843090, 0xe5a220abf7212ed6, 0xdc30061d04874834
// Complete addition and doubling for a = -3 (Renes, Costello, Batina 2016, Algorithms 4 and 6)
prog_p256_add:
    fe T0, X1, MUL, X2
    fe T1, Y1, MUL, Y2
    fe T2, Z1, MUL, Z2
    fe T3, X1, ADD, Y1
    fe T4, X2, ADD, Y2
    fe T3, T3, MUL, T4
    fe T4, T0, ADD, T1
    fe T3, T3, SUB, T4
    fe T4, Y1, ADD, Z1
    fe X3, Y2, ADD, Z2
    fe T4, T4, MUL, X3
    fe X3, T1, ADD, T2
    fe T4, T4, SUB, X3
    fe X3, X1, ADD, Z1
    fe Y3, X2, ADD, Z2
    fe X3, X3, MUL, Y3
    fe Y3, T0, ADD, T2
    fe Y3, X3, SUB, Y3
    fe Z3, B, MUL, T2
    fe X3, Y3, SUB, Z3
    fe Z3, X3, ADD, X3
    fe X3, X3, ADD, Z3
    fe Z3, T1, SUB, X3
    fe X3, T1, ADD, X3
    fe Y3, B, MUL, Y3
    fe T1, T2, ADD, T2
    fe T2, T1, ADD, T2
    fe Y3, Y3, SUB, T2
    fe Y3, Y3, SUB, T0
    fe T1, Y3, ADD, Y3
    fe Y3, T1, ADD, Y3
    fe T1, T0, ADD, T0
    fe T0, T1, ADD, T0
    fe T0, T0, SUB, T2
    fe T1, T4, MUL, Y3
    fe T2, T0, MUL, Y3
    fe Y3, X3, MUL, Z3
    fe Y3, Y3, ADD, T2
    fe X3, T3, MUL, X3
    fe X3, X3, SUB, T1
    fe Z3, T4, MUL, Z3
    fe T1, T3, MUL, T0
    fe Z3, Z3, ADD, T1
    .byte 0, 0, 0, 0
prog_p256_double:
    fe T0, X1, MUL, X1
    fe T1, Y1, MUL, Y1
    fe T2, Z1, MUL, Z1
    fe T3, X1, MUL, Y1
    fe T3, T3, ADD, T3
    fe Z3, X1, MUL, Z1
    fe Z3, Z3, ADD, Z3
    fe Y3, B, MUL, T2
    fe Y3, Y3, SUB, Z3
    fe X3, Y3, ADD, Y3
    fe Y3, X3, ADD, Y3
    fe X3, T1, SUB, Y3
    fe Y3, T1, ADD, Y3
    fe Y3, X3, MUL, Y3
    fe X3, X3, MUL, T3
    fe T3, T2, ADD, T2
    fe T2, T2, ADD, T3
    fe Z3, B, MUL, Z3
    fe Z3, Z3, SUB, T2
    fe Z3, Z3, SUB, T0
    fe T3, Z3, ADD, Z3
    fe Z3, Z3, ADD, T3
    fe T3, T0, ADD, T0
    fe T0, T3, ADD, T0
    fe T0, T0, SUB, T2
    fe T0, T0, MUL, Z3
    fe Y3, Y3, ADD, T0
    fe T0, Y1, MUL, Z1
    fe T0, T0, ADD, T0
    fe Z3, T0, MUL, Z3
    fe X3, X3, SUB, Z3
    fe Z3, T0, MUL, T1
    fe Z3, Z3, ADD, Z3
    fe Z3, Z3, ADD, Z3
    .byte 0, 0, 0, 0
.section .text.boot,"ax"
