// Entropy: collection before ExitBootServices, and the generator every key, nonce and token comes from.

.equ ENT_EFI_BYTES,         128             // two GetRNG calls of 64 bytes
.equ ENT_CPU_BYTES,         64              // RNDRRS, or RNDR
.equ ENT_TRIES,             8               // GetRNG attempts
.equ ENT_RNDR_TRIES,        1024            // attempts per RNDR word

// Seeds the generator from EFI_RNG_PROTOCOL and/or the CPU's random-number instructions. Returns x0 = 1, or 0 with a
// message on the console when neither gave usable output: no key may exist then. Clocks and addresses never count.
// Before ExitBootServices: x22 = ImageHandle, x23 = SystemTable, x24 = BootServices, x19 = STATE, x20 = 0.
uefi_collect_entropy:
    sub  sp, sp, #288
    stp  x29, x30, [sp, #0]
    stp  x25, x26, [sp, #16]
    // [sp + 32] interface pointer, [sp + 40] sources, [sp + 48 .. 63] context,
    // [sp + 64 .. 191] firmware bytes, [sp + 192 .. 255] CPU bytes, [sp + 256 .. 287] seed
    add  x0, sp, #32
    mov  x1, #256
    bl   mem_zero_bytes
    mov  w25, #0                // source mask
    str  wzr, [x19, #ST_DRBG_READY]

    // 1. Firmware: LocateProtocol(guid, NULL, &rng), then rng->GetRNG(rng, NULL = default algorithm, 64, buf) twice
    ldr  x9, [x24, #0x140]
    cbz  x9, 3f
    addr x0, guid_rng
    mov  x1, #0
    add  x2, sp, #32
    blr  x9
    cbnz x0, 3f
    ldr  x9, [sp, #32]
    cbz  x9, 3f
    mov  w26, #ENT_TRIES
1:  bl   ent_efi_draw           // x0 = 0 when both halves were filled
    cbz  x0, 2f
    subs w26, w26, #1
    b.ne 1b
    b    3f
2:  add  x0, sp, #64
    mov  x1, #ENT_EFI_BYTES
    bl   ent_plausible
    cbz  w0, 3f
    orr  w25, w25, #1

3:  // 2. CPU: RNDRRS reseeds the instruction's own generator first
    add  x0, sp, #192
    mov  x1, #ENT_CPU_BYTES
    bl   ent_rndr
    cbz  w0, 4f
    add  x0, sp, #192
    mov  x1, #ENT_CPU_BYTES
    bl   ent_plausible
    cbz  w0, 4f
    orr  w25, w25, #2

4:  cbz  w25, 8f
    // 3. key = HKDF-Extract(salt, context || firmware || CPU). A source that failed is hashed too but does not count.
    str  x25, [sp, #48]
    mrs  x9, cntvct_el0
    str  x9, [sp, #56]
    addr x0, str_ent_salt
    add  x1, sp, #48
    mov  x2, #(16 + ENT_EFI_BYTES + ENT_CPU_BYTES)
    mov  x3, #ST_DRBG_KEY
    add  x3, x19, x3
    bl   crypto_hkdf_extract
    str  w25, [x19, #ST_ENTROPY_SRC]
    mov  w9, #1
    str  w9, [x19, #ST_DRBG_READY]
    b    9f

8:  addr x0, u16_ent_missing
    bl   uefi_puts
9:  add  x0, sp, #32
    mov  x1, #256
    bl   mem_zero_bytes
    mov  x0, #ST_ENTROPY_POOL
    add  x0, x19, x0
    mov  x1, #64
    bl   mem_zero_bytes
    cmp  w25, #0
    cset x0, ne
    ldp  x25, x26, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #288
    b    crypto_scrub_stack

ent_efi_draw:                   // on the caller's frame: interface at [sp + 32], output at [sp + 64 .. 191]
    stp  x29, x30, [sp, #-16]!
    ldr  x0, [sp, #(16 + 32)]
    ldr  x9, [x0, #8]
    mov  x1, #0
    mov  x2, #64
    add  x3, sp, #(16 + 64)
    blr  x9
    cbnz x0, 1f
    ldr  x0, [sp, #(16 + 32)]
    ldr  x9, [x0, #8]
    mov  x1, #0
    mov  x2, #64
    add  x3, sp, #(16 + 128)
    blr  x9
1:  ldp  x29, x30, [sp], #16
    ret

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

// w0 = 1 when the 64-bit words of x0[0..x1) are all different and none is 0 or all ones. Working hardware fails this
// with probability below 2^-56; stuck, repeating and unwritten output always fails it.
ent_plausible:
    lsr  x1, x1, #3
    mov  x9, #0
1:  ldr  x10, [x0, x9, lsl #3]
    cbz  x10, 8f
    cmn  x10, #1
    b.eq 8f
    add  x11, x9, #1
2:  cmp  x11, x1
    b.hs 3f
    ldr  x12, [x0, x11, lsl #3]
    cmp  x10, x12
    b.eq 8f
    add  x11, x11, #1
    b    2b
3:  add  x9, x9, #1
    cmp  x9, x1
    b.lo 1b
    mov  w0, #1
    ret
8:  mov  w0, #0
    ret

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
1:  wfe
    b    1b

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

.section .rodata.boot,"a"
.balign 8
guid_rng:                       // 3152bca5-eade-433d-862e-c01cdc291f44
    .quad 0x433deade3152bca5
    .quad 0x441f29dc1cc02e86
str_ent_salt:                   // 32 bytes
    .ascii "ADAMANT-ENTROPY-EXTRACT-v1\0\0\0\0\0\0"
str_ent_halt:
    .asciz "[ENTROPY] generator used before it was seeded: halted\r\n"
.balign 2
u16_ent_missing:
    .short '[','E','N','T','R','O','P','Y',']',' ','N','o',' ','E','F','I','_','R','N','G',' ','a','n','d',' ','n','o'
    .short ' ','R','N','D','R',':',' ','r','e','f','u','s','i','n','g',' ','t','o',' ','b','o','o','t',13,10,0
.section .text.boot,"ax"
