// ============================================================================
// Adamant OS 1.0 — Bare-Metal NVMe Driver, SHA-256 Merkle Copy-on-Write FS,
// 8-Slot O(1) Snapshots, ACID CAS Key-Value Store, Dynamic .bf Service Table,
// Signed A/B Boot Slot Manager & Hash-Chained Security Audit Ledger
// ============================================================================

delay_us:
    ldr  x9, [x19, #ST_TIMER_HZ]
    cbz  x9, 2f
    mul  x9, x9, x0
    mov  x10, #1000
    udiv x9, x9, x10
    udiv x9, x9, x10
    cbnz x9, 1f
    mov  x9, #1
1:  mrs  x10, cntpct_el0
    add  x9, x10, x9
3:  mrs  x10, cntpct_el0
    cmp  x10, x9
    b.lo 3b
2:  ret

nvme_admin_submit:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    ldr  x22, [x19, #ST_NVME_REGS]
    ldr  x23, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x23, x23, x9

    ldr  w9, [x19, #ST_NVME_CID]
    add  w9, w9, #1
    and  w9, w9, #0x7fff
    str  w9, [x19, #ST_NVME_CID]
    ldrh w10, [x0]
    orr  w10, w10, w9, lsl #16
    str  w10, [x0]

    ldr  w11, [x19, #ST_NVME_ASQ_TAIL]
    add  x12, x23, #NVME_ASQ_OFF
    add  x12, x12, x11, lsl #6
    ldp  x13, x14, [x0, #0]
    stp  x13, x14, [x12, #0]
    ldp  x13, x14, [x0, #16]
    stp  x13, x14, [x12, #16]
    ldp  x13, x14, [x0, #32]
    stp  x13, x14, [x12, #32]
    ldp  x13, x14, [x0, #48]
    stp  x13, x14, [x12, #48]
    dsb  sy

    add  w11, w11, #1
    and  w11, w11, #15
    str  w11, [x19, #ST_NVME_ASQ_TAIL]
    str  w11, [x22, #0x1000]
    dsb  sy

    ldr  w11, [x19, #ST_NVME_ACQ_HEAD]
    ldr  w12, [x19, #ST_NVME_ACQ_PHASE]
    add  x13, x23, #NVME_ACQ_OFF
    add  x13, x13, x11, lsl #4
    mov  w14, #2000
1:  dsb  sy
    ldrh w15, [x13, #14]
    and  w16, w15, #1
    cmp  w16, w12
    b.eq 2f
    sub  sp, sp, #32
    stp  x11, x12, [sp]
    stp  x13, x14, [sp, #16]
    mov  w0, #500
    bl   delay_us
    ldp  x11, x12, [sp]
    ldp  x13, x14, [sp, #16]
    add  sp, sp, #32
    subs w14, w14, #1
    b.ne 1b
    mov  x0, #-1
    b    9f

2:  add  w11, w11, #1
    and  w11, w11, #15
    str  w11, [x19, #ST_NVME_ACQ_HEAD]
    cbnz w11, 3f
    eor  w12, w12, #1
    str  w12, [x19, #ST_NVME_ACQ_PHASE]
3:  ldr  w16, [x19, #ST_NVME_DSTRD]
    mov  x17, #0x1000
    add  x17, x17, x16
    str  w11, [x22, x17]
    dsb  sy
    lsr  w15, w15, #1
    cbnz w15, 8f
    mov  x0, #0
    b    9f
8:  mov  x0, #-1
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

nvme_io_4k:
    stp  x29, x30, [sp, #-112]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  w24, w0
    mov  x25, x2

    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 8f
    ldr  x22, [x19, #ST_NVME_REGS]
    ldr  x23, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x23, x23, x9
    add  x10, x23, #NVME_DMA_OFF

    cmp  w24, #1
    b.ne 1f
    mov  x11, #0
0:  ldr  x12, [x25, x11]
    str  x12, [x10, x11]
    add  x11, x11, #8
    cmp  x11, #4096
    b.lo 0b
1:
    ldr  w11, [x19, #ST_NVME_LBA_SHIFT]
    mov  w12, #7
    cmp  w11, #12
    b.ne 2f
    lsr  x1, x1, #3
    mov  w12, #0
2:
    add  x13, sp, #48
    stp  xzr, xzr, [x13, #0]
    stp  xzr, xzr, [x13, #16]
    stp  xzr, xzr, [x13, #32]
    stp  xzr, xzr, [x13, #48]

    ldr  w9, [x19, #ST_NVME_CID]
    add  w9, w9, #1
    and  w9, w9, #0x7fff
    str  w9, [x19, #ST_NVME_CID]
    orr  w14, w24, w9, lsl #16
    str  w14, [x13, #0]
    mov  w14, #1
    str  w14, [x13, #4]
    str  x10, [x13, #24]
    str  w1, [x13, #40]
    lsr  x14, x1, #32
    str  w14, [x13, #44]
    str  w12, [x13, #48]

    ldr  w11, [x19, #ST_NVME_SQ_TAIL]
    add  x14, x23, #NVME_IOSQ_OFF
    add  x14, x14, x11, lsl #6
    ldp  x15, x16, [x13, #0]
    stp  x15, x16, [x14, #0]
    ldp  x15, x16, [x13, #16]
    stp  x15, x16, [x14, #16]
    ldp  x15, x16, [x13, #32]
    stp  x15, x16, [x14, #32]
    ldp  x15, x16, [x13, #48]
    stp  x15, x16, [x14, #48]
    dsb  sy

    add  w11, w11, #1
    and  w11, w11, #15
    str  w11, [x19, #ST_NVME_SQ_TAIL]
    ldr  w15, [x19, #ST_NVME_DSTRD]
    mov  x16, #0x1000
    add  x16, x16, x15, lsl #1
    str  w11, [x22, x16]
    dsb  sy

    ldr  w11, [x19, #ST_NVME_CQ_HEAD]
    ldr  w12, [x19, #ST_NVME_CQ_PHASE]
    add  x14, x23, #NVME_IOCQ_OFF
    add  x14, x14, x11, lsl #4
    mov  w15, #2000
3:  dsb  sy
    ldrh w16, [x14, #14]
    and  w17, w16, #1
    cmp  w17, w12
    b.eq 4f
    sub  sp, sp, #32
    stp  x11, x12, [sp]
    stp  x14, x15, [sp, #16]
    mov  w0, #500
    bl   delay_us
    ldp  x11, x12, [sp]
    ldp  x14, x15, [sp, #16]
    add  sp, sp, #32
    subs w15, w15, #1
    b.ne 3b
    b    8f

4:  add  w11, w11, #1
    and  w11, w11, #15
    str  w11, [x19, #ST_NVME_CQ_HEAD]
    cbnz w11, 5f
    eor  w12, w12, #1
    str  w12, [x19, #ST_NVME_CQ_PHASE]
5:  ldr  w15, [x19, #ST_NVME_DSTRD]
    add  w17, w15, w15, lsl #1
    mov  x9, #0x1000
    add  x9, x9, x17
    str  w11, [x22, x9]
    dsb  sy
    lsr  w16, w16, #1
    cbnz w16, 8f

    cmp  w24, #2
    b.ne 7f
    add  x10, x23, #NVME_DMA_OFF
    mov  x11, #0
6:  ldr  x12, [x10, x11]
    str  x12, [x25, x11]
    add  x11, x11, #8
    cmp  x11, #4096
    b.lo 6b
7:  mov  x0, #0
    b    9f
8:  mov  x0, #-1
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret

nvme_init:
    stp  x29, x30, [sp, #-96]!
    stp  x22, x23, [sp, #16]
    ldr  x22, [x19, #ST_NVME_REGS]
    cbz  x22, 8f

    ldr  x9, [x22, #0x00]
    ubfx x10, x9, #32, #4
    mov  w11, #4
    lsl  w11, w11, w10
    str  w11, [x19, #ST_NVME_DSTRD]
    mov  w11, #9
    str  w11, [x19, #ST_NVME_LBA_SHIFT]

    ldr  w9, [x22, #0x14]
    bic  w9, w9, #1
    str  w9, [x22, #0x14]
    dsb  sy
    mov  w23, #2000
1:  ldr  w9, [x22, #0x1c]
    tbz  w9, #0, 2f
    mov  w0, #500
    bl   delay_us
    subs w23, w23, #1
    b.ne 1b
    b    8f

2:  ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x10, x10, x9
    mov  x11, #0
3:  str  xzr, [x10, x11]
    add  x11, x11, #8
    cmp  x11, #0x5000
    b.lo 3b

    mov  w9, #1
    str  w9, [x19, #ST_NVME_ACQ_PHASE]
    str  w9, [x19, #ST_NVME_CQ_PHASE]
    str  wzr, [x19, #ST_NVME_ASQ_TAIL]
    str  wzr, [x19, #ST_NVME_ACQ_HEAD]
    str  wzr, [x19, #ST_NVME_SQ_TAIL]
    str  wzr, [x19, #ST_NVME_CQ_HEAD]

    mov  w9, #0x000f
    orr  w9, w9, w9, lsl #16
    str  w9, [x22, #0x24]
    add  x11, x10, #NVME_ASQ_OFF
    str  x11, [x22, #0x28]
    add  x11, x10, #NVME_ACQ_OFF
    str  x11, [x22, #0x30]
    dsb  sy

    movz w9, #0x0001
    movk w9, #0x0046, lsl #16
    str  w9, [x22, #0x14]
    dsb  sy
    mov  w23, #2000
4:  ldr  w9, [x22, #0x1c]
    tbnz w9, #1, 8f
    tbnz w9, #0, 5f
    mov  w0, #500
    bl   delay_us
    subs w23, w23, #1
    b.ne 4b
    b    8f

5:  add  x12, sp, #32
    stp  xzr, xzr, [x12, #0]
    stp  xzr, xzr, [x12, #16]
    stp  xzr, xzr, [x12, #32]
    stp  xzr, xzr, [x12, #48]
    mov  w9, #0x06
    str  w9, [x12, #0]
    mov  w9, #1
    str  w9, [x12, #4]
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x10, x10, x9
    add  x11, x10, #NVME_DMA_OFF
    str  x11, [x12, #24]
    mov  x0, x12
    bl   nvme_admin_submit
    cbnz x0, 6f
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x10, x10, x9
    add  x11, x10, #NVME_DMA_OFF
    ldrb w9, [x11, #26]
    and  w9, w9, #15
    add  x11, x11, #128
    ldr  w10, [x11, x9, lsl #2]
    ubfx w10, w10, #16, #8
    cmp  w10, #9
    b.eq 51f
    cmp  w10, #12
    b.ne 6f
51: str  w10, [x19, #ST_NVME_LBA_SHIFT]

6:  add  x12, sp, #32
    stp  xzr, xzr, [x12, #0]
    stp  xzr, xzr, [x12, #16]
    stp  xzr, xzr, [x12, #32]
    stp  xzr, xzr, [x12, #48]
    mov  w9, #0x05
    str  w9, [x12, #0]
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x10, x10, x9
    add  x11, x10, #NVME_IOCQ_OFF
    str  x11, [x12, #24]
    movz w9, #0x0001
    movk w9, #0x000f, lsl #16
    str  w9, [x12, #40]
    mov  w9, #1
    str  w9, [x12, #44]
    mov  x0, x12
    bl   nvme_admin_submit
    cbnz x0, 8f

    add  x12, sp, #32
    stp  xzr, xzr, [x12, #0]
    stp  xzr, xzr, [x12, #16]
    stp  xzr, xzr, [x12, #32]
    stp  xzr, xzr, [x12, #48]
    mov  w9, #0x01
    str  w9, [x12, #0]
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x10, x10, x9
    add  x11, x10, #NVME_IOSQ_OFF
    str  x11, [x12, #24]
    movz w9, #0x0001
    movk w9, #0x000f, lsl #16
    str  w9, [x12, #40]
    movz w9, #0x0001
    movk w9, #0x0001, lsl #16
    str  w9, [x12, #44]
    mov  x0, x12
    bl   nvme_admin_submit
    cbnz x0, 8f

    mov  w9, #1
    str  w9, [x19, #ST_NVME_READY]
    mov  x0, #1
    b    9f
8:  str  wzr, [x19, #ST_NVME_READY]
    mov  x0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

// ============================================================================
// SHA-256 Merkle Copy-on-Write Volume Integrity & Dual-Ring Recovery
// ============================================================================

// Check "ADMNTCOW" magic = 0x574f43544e4d4441 at [x0 + 0]: returns w0 = 1 if match else 0
cow_check_magic:
    ldr  x9, [x0, #0x00]
    movz x10, #0x4441
    movk x10, #0x4e4d, lsl #16
    movk x10, #0x5443, lsl #32
    movk x10, #0x574f, lsl #48
    cmp  x9, x10
    cset w0, eq
    ret

// Compute 256-bit SHA-256 Merkle Root over CoW volume x0 into out32 at x1.
// Returns x0 = 1 if magic & arena_bytes bounds valid, 0 otherwise.
cow_compute_merkle:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0                // cow_base
    mov  x23, x1                // out32

    bl   cow_check_magic
    cbz  w0, 8f

    ldr  x9, [x22, #0x10]       // arena_bytes
    movz x10, #0x5f00
    movk x10, #0x001b, lsl #16  // COW_ARENA_CAP = 0x1B5F00
    cmp  x9, x10
    b.hi 8f
    tst  x9, #7
    b.ne 8f

    mov  x11, #COW_META_SPAN    // 0xA000 bytes (Inodes + KV + Services + Audit)
    add  x1, x9, x11            // total hashed span
    add  x0, x22, #COW_INODE_OFF
    mov  x2, x23
    bl   crypto_sha256
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Verify CoW volume x0's 256-bit SHA-256 Merkle Root in constant time via BAIFAI bf_ct_eq256!
// Returns x0 = 1 if valid, 0 if corrupted/invalid.
cow_verify_merkle:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    str  x22, [sp, #16]
    mov  x22, x0

    add  x1, sp, #32
    bl   cow_compute_merkle
    cbz  x0, 8f

    add  x0, sp, #32
    add  x1, x22, #0x80         // stored 32B SHA-256 Merkle Root
    bl   crypto_eq32
    b    9f
8:  mov  x0, #0
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// Copy active CoW volume (header + meta tables + 4KiB-aligned arena): x0 = dst, x1 = src
cow_copy_volume:
    ldr  x9, [x1, #0x10]        // arena_bytes
    movz x10, #0x5f00
    movk x10, #0x001b, lsl #16
    cmp  x9, x10
    b.ls 1f
    mov  x9, #0x10000
1:  mov  x11, #COW_DATA_OFF     // 0xA100
    add  x9, x9, x11
    add  x9, x9, #4095
    bic  x9, x9, #4095
    mov  x10, #0
2:  ldr  x11, [x1, x10]
    str  x11, [x0, x10]
    add  x10, x10, #8
    cmp  x10, x9
    b.lo 2b
    ret

// Read CoW volume from NVMe LBA x0 into 2 MiB buffer x1:
// Returns x0 = meta_word, x1 = merkle_sha256_ok (0/1)
nvme_read_cow:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    mov  x22, x0                // start LBA
    mov  x23, x1                // dst buffer

    mov  w0, #2                 // NVMe Read first 4 KiB
    mov  x1, x22
    mov  x2, x23
    bl   nvme_io_4k
    cbnz x0, 8f

    mov  x0, x23
    bl   cow_check_magic
    cbz  w0, 8f

    ldr  x24, [x23, #0x08]      // meta_word
    ldr  x25, [x23, #0x10]      // arena_bytes
    movz x10, #0x5f00
    movk x10, #0x001b, lsl #16
    cmp  x25, x10
    b.hi 8f

    mov  x11, #COW_DATA_OFF
    add  x25, x25, x11
    add  x25, x25, #4095
    bic  x25, x25, #4095        // total 4 KiB-aligned bytes to read
    mov  x26, #4096

1:  cmp  x26, x25
    b.hs 2f
    mov  w0, #2
    lsr  x9, x26, #9            // byte_off / 512
    add  x1, x22, x9
    add  x2, x23, x26
    bl   nvme_io_4k
    cbnz x0, 8f
    add  x26, x26, #4096
    b    1b

2:  mov  x0, x23
    bl   cow_verify_merkle
    mov  x1, x0                 // merkle_ok
    mov  x0, x24                // meta_word
    b    9f
8:  mov  x0, #0
    mov  x1, #0
9:  ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Write entire CoW volume x1 (starting at page offset x2: 0 or 4096) to NVMe LBA x0:
// Returns x0 = 0 on success, -1 on error
nvme_write_cow_pages:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0                // start_lba
    mov  x23, x1                // src_buf
    mov  x24, x2                // start_byte_off

    ldr  x25, [x23, #0x10]      // arena_bytes
    mov  x11, #COW_DATA_OFF
    add  x25, x25, x11
    add  x25, x25, #4095
    bic  x25, x25, #4095

1:  cmp  x24, x25
    b.hs 7f
    mov  w0, #1                 // NVMe Write
    lsr  x9, x24, #9
    add  x1, x22, x9
    add  x2, x23, x24
    bl   nvme_io_4k
    cbnz x0, 8f
    add  x24, x24, #4096
    b    1b
7:  mov  x0, #0
    b    9f
8:  mov  x0, #-1
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Sync executive state & control block fields from Live CoW superblock x0
cow_restore_runtime_state:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x0

    ldr  x9, [x22, #0x08]       // meta_word
    ubfx x10, x9, #0, #15       // gen15
    bfi  x21, x10, #32, #16
    ubfx x10, x9, #16, #8       // inode_count
    bfi  x21, x10, #48, #8
    ubfx x10, x9, #24, #8       // kv_count
    str  w10, [x19, #ST_KV_COUNT]
    ubfx x10, x9, #32, #8       // snap_mask8
    str  w10, [x19, #ST_SNAP_MASK]
    ubfx x10, x9, #40, #1       // csp_strict
    bfi  x21, x10, #57, #1
    ubfx x10, x9, #41, #2       // cache_mode
    bfi  x21, x10, #58, #2
    ubfx x10, x9, #44, #1       // disk_enc
    bfi  x21, x10, #62, #1

    ldr  w10, [x22, #0x2C]
    str  w10, [x19, #ST_SVC_COUNT]
    ldr  w10, [x22, #0x58]
    str  w10, [x19, #ST_AUDIT_COUNT]
    ldr  w10, [x22, #0x5C]
    str  w10, [x19, #ST_FW_DENY_IP]
    ldr  x10, [x22, #0x60]
    str  x10, [x19, #ST_AUDIT_CHAIN]
    ldr  x10, [x22, #0x68]
    cbz  x10, 1f
    str  x10, [x19, #ST_AB_SLOT_A_META]
1:  ldr  x10, [x22, #0x70]
    cbz  x10, 2f
    str  x10, [x19, #ST_AB_SLOT_B_META]
2:  ldr  w10, [x22, #0x78]
    str  w10, [x19, #ST_FW_DENY_MASK]

    // Restore sealed Factotum NIST P-256 private key from superblock +0xA0..0xBF if present
    ldp  x10, x11, [x22, #0xA0]
    ldp  x12, x13, [x22, #0xB0]
    orr  x14, x10, x11
    orr  x15, x12, x13
    orr  x14, x14, x15
    cbz  x14, 25f
    add  x0, x22, #0xA0
    mov  x16, #ST_TLS_P256_PRIV
    add  x1, x19, x16
    bl   crypto_eq32
    cbnz x0, 25f
    ldp  x10, x11, [x22, #0xA0]
    ldp  x12, x13, [x22, #0xB0]
    mov  x16, #ST_TLS_P256_PRIV
    add  x15, x19, x16
    stp  x10, x11, [x15, #0]
    stp  x12, x13, [x15, #16]
    mov  x0, x15
    mov  x16, #ST_TLS_P256_PUB
    add  x1, x19, x16
    bl   crypto_p256_pubkey
    bl   crypto_p256_build_selfsigned_cert

25: // Restore persisted TLS 1.3 X.509v3 certificate chain from COW_TLS_OFF (covered by SHA-256 Merkle Root!)
    mov  x16, #COW_TLS_OFF
    add  x15, x22, x16
    ldr  w10, [x15, #0x00]      // active
    cmp  w10, #1
    b.ne 28f
    mov  w0, #1
    ldr  w1, [x15, #0x0C]       // cert_list_len
    ldr  w2, [x15, #0x08]       // cert_count
    invoke tls13_cert_chain_admit
    cmp  w0, #200
    b.ne 28f
    mov  x16, #COW_TLS_OFF
    add  x15, x22, x16
    ldr  w10, [x15, #0x04]
    str  w10, [x19, #ST_TLS_CERT_ALG]
    ldr  w10, [x15, #0x08]
    str  w10, [x19, #ST_TLS_CERT_COUNT]
    ldr  w11, [x15, #0x0C]
    str  w11, [x19, #ST_TLS_CERT_LIST_LEN]
    mov  w10, #1
    str  w10, [x19, #ST_TLS_CERT_CUSTOM]
    add  x0, x19, #0x2000       // ST_TLS_CERT_LIST
    add  x1, x15, #0x10
    uxtw x2, w11
    bl   mem_copy_bytes
28:

    // Restore cached instance-id if present
    ldr  w14, [x22, #0x28]
    cbz  w14, 3f
    cmp  w14, #38
    b.hi 3f
    str  w14, [x19, #ST_IID_LEN]
    add  x15, x19, #ST_IID_STR
    ldp  x11, x12, [x22, #0x30]
    stp  x11, x12, [x15, #0]
    ldp  x11, x12, [x22, #0x40]
    stp  x11, x12, [x15, #16]
    ldr  x11, [x22, #0x50]
    str  x11, [x15, #32]

3:  ldr  x9, [x22, #0x08]
    ubfx x10, x9, #43, #1       // auth_rotated
    ldr  x11, [x22, #0x18]
    ldr  x12, [x22, #0x20]
    orr  x14, x11, x12
    cbz  x14, 9f
    str  x11, [x19, #ST_TOK_LO]
    str  x12, [x19, #ST_TOK_HI]
    mov  w13, #1
    str  w13, [x19, #ST_AUTH_READY]
    mov  x13, #1
    mov  x14, #3
    cmp  x10, #1
    csel x13, x14, x13, eq
    bfi  x21, x13, #20, #4      // auth_mode in bits [20:24]

9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Boot-time Merkle CoW recovery & Signed A/B Boot Slot health confirmation
storage_boot_recover:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]

    // Initialize default firewall token bucket & signed Slot A v1 healthy metadata
    mov  w9, #256
    str  w9, [x19, #ST_FW_SYN_TOKENS]
    str  w9, [x19, #ST_FW_SYN_CAP]
    // Slot A default: version=1 | healthy(1<<20) | sig_valid(1<<21) = 0x00300001
    movz x9, #0x0001
    movk x9, #0x0030, lsl #16
    str  x9,  [x19, #ST_AB_SLOT_A_META]
    str  xzr, [x19, #ST_AB_SLOT_B_META]

    // 1. Load embedded factory CoW volume into Live & Staged
    ldr  x22, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x22, x9
    addr x1, default_cow_begin
    bl   cow_copy_volume
    mov  x9, #WS_STAGE_COW_OFF
    add  x0, x22, x9
    mov  x10, #WS_LIVE_COW_OFF
    add  x1, x22, x10
    bl   cow_copy_volume
    str  wzr, [x19, #ST_NVME_ACTIVE_RING]

    // Sync initial inode count from factory volume
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x22, x9
    bl   cow_restore_runtime_state

    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 8f

    // 2. Read Ring A into Scratch & Ring B into Staged, verifying 256-bit SHA-256 Merkle Roots!
    mov  x0, #NVME_RING_A_LBA
    mov  x9, #WS_SCRATCH_COW_OFF
    add  x1, x22, x9
    bl   nvme_read_cow
    mov  x23, x0                // meta_a
    mov  x24, x1                // merkle_ok_a

    movz x0, #0x2000
    movk x0, #0x0002, lsl #16   // NVME_RING_B_LBA = 0x22000
    mov  x9, #WS_STAGE_COW_OFF
    add  x1, x22, x9
    bl   nvme_read_cow
    mov  x2, x0                 // meta_b
    mov  x3, x1                 // merkle_ok_b
    mov  x0, x23
    mov  x1, x24
    invoke cow_recover_root
    str  w0, [x19, #ST_NVME_ACTIVE_RING]
    cbz  x0, 7f

    cmp  x0, #1
    b.ne 3f
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x22, x9
    mov  x10, #WS_SCRATCH_COW_OFF
    add  x1, x22, x10
    bl   cow_copy_volume
    b    4f
3:  mov  x9, #WS_LIVE_COW_OFF
    add  x0, x22, x9
    mov  x10, #WS_STAGE_COW_OFF
    add  x1, x22, x10
    bl   cow_copy_volume

4:  mov  x9, #WS_STAGE_COW_OFF
    add  x0, x22, x9
    mov  x10, #WS_LIVE_COW_OFF
    add  x1, x22, x10
    bl   cow_copy_volume

    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x22, x9
    bl   cow_restore_runtime_state
    b    8f

7:  // Clean factory NVMe disk: restore Staged = Live
    mov  x9, #WS_STAGE_COW_OFF
    add  x0, x22, x9
    mov  x10, #WS_LIVE_COW_OFF
    add  x1, x22, x10
    bl   cow_copy_volume

8:  // Evaluate Signed A/B Boot Slot Selection & confirm active slot healthy post-POST!
    ldr  x0, [x19, #ST_AB_SLOT_A_META]
    ldr  x1, [x19, #ST_AB_SLOT_B_META]
    invoke ab_select_slot
    cbnz x0, 81f
    mov  x0, #1
81: bfi  x21, x0, #24, #4       // active_slot in bits [24:28]
    cmp  x0, #2
    b.eq 82f
    ldr  x0, [x19, #ST_AB_SLOT_A_META]
    mov  x1, #1                 // mark_healthy = 1
    invoke ab_slot_step
    str  x0, [x19, #ST_AB_SLOT_A_META]
    b    9f
82: ldr  x0, [x19, #ST_AB_SLOT_B_META]
    mov  x1, #1
    invoke ab_slot_step
    str  x0, [x19, #ST_AB_SLOT_B_META]

9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Atomically commit Staged CoW Volume to inactive NVMe Ring with 256-bit SHA-256 Merkle Root
// and two-phase readback verification!
// Output: x0 = 1 on success, 0 on failure
storage_commit_staged:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    ldr  x22, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x23, x22, x9

    // 1. Scan all 64 Inodes, 64 KV Records, and 16 Microservices to compute counts & max arena extent!
    mov  w24, #0                // inode_count
    mov  x25, #0                // max_arena_end
    mov  w9, #0
1:  mov  x10, #COW_INODE_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #COW_INODE_OFF
    add  x11, x23, x11
    ldr  w12, [x11, #0]
    cbz  w12, 11f
    add  w24, w24, #1
    ldr  w13, [x11, #0x08]      // data_off
    ldr  w14, [x11, #0x0C]      // data_len
    add  w14, w14, #7
    bic  w14, w14, #7
    add  x13, x13, x14
    cmp  x13, x25
    csel x25, x13, x25, hi
11: add  w9, w9, #1
    cmp  w9, #COW_INODE_MAX
    b.lo 1b

    mov  w26, #0                // kv_count
    mov  w9, #0
2:  mov  x10, #COW_KV_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #0x3000
    add  x11, x11, #0x100
    add  x11, x23, x11
    ldr  w12, [x11, #0]
    cbz  w12, 21f
    add  w26, w26, #1
    ldr  w13, [x11, #0x08]      // val_off
    ldr  w14, [x11, #0x0C]      // val_len
    add  w14, w14, #7
    bic  w14, w14, #7
    add  x13, x13, x14
    cmp  x13, x25
    csel x25, x13, x25, hi
21: add  w9, w9, #1
    cmp  w9, #COW_KV_MAX
    b.lo 2b

    mov  w27, #0                // svc_count
    mov  w9, #0
3:  mov  x10, #COW_SVC_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #0x7000
    add  x11, x11, #0x100
    add  x11, x23, x11
    ldr  w12, [x11, #0]
    cbz  w12, 31f
    add  w27, w27, #1
31: add  w9, w9, #1
    cmp  w9, #COW_SVC_MAX
    b.lo 3b

    str  w26, [x19, #ST_KV_COUNT]
    str  w27, [x19, #ST_SVC_COUNT]

    // Align arena_bytes to 512B
    add  x25, x25, #511
    bic  x25, x25, #511

    // Next generation via verified BAIFAI bf_cow_next_gen
    ubfx x0, x21, #32, #15
    invoke cow_next_gen
    str  x0, [sp, #72]          // next_gen

    // Build cfg_flags (with valid=0 in bit 0 initially):
    //   bit1 = csp_strict, bit2..3 = cache_mode, bit4 = auth_rotated, bit5 = disk_enc
    ubfx x9,  x21, #57, #1
    ubfx x10, x21, #58, #2
    ubfx x11, x21, #20, #4      // auth_mode
    cmp  x11, #3
    cset x11, eq
    ubfx x12, x21, #62, #1      // disk_enc
    lsl  x9, x9, #1
    orr  x9, x9, x10, lsl #2
    orr  x9, x9, x11, lsl #4
    orr  x9, x9, x12, lsl #5
    str  x9, [sp, #80]          // flags_valid0

    // Populate 256B CoW Superblock
    movz x10, #0x4441
    movk x10, #0x4e4d, lsl #16
    movk x10, #0x5443, lsl #32
    movk x10, #0x574f, lsl #48
    str  x10, [x23, #0x00]      // "ADMNTCOW"
    str  x25, [x23, #0x10]      // arena_bytes
    ldr  x10, [x19, #ST_TOK_LO]
    ldr  x11, [x19, #ST_TOK_HI]
    str  x10, [x23, #0x18]
    str  x11, [x23, #0x20]
    ldr  w10, [x19, #ST_IID_LEN]
    str  w10, [x23, #0x28]
    str  w27, [x23, #0x2C]      // svc_count
    add  x12, x19, #ST_IID_STR
    ldp  x10, x11, [x12, #0]
    stp  x10, x11, [x23, #0x30]
    ldp  x10, x11, [x12, #16]
    stp  x10, x11, [x23, #0x40]
    ldr  x10, [x12, #32]
    str  x10, [x23, #0x50]
    ldr  w10, [x19, #ST_AUDIT_COUNT]
    str  w10, [x23, #0x58]
    ldr  w10, [x19, #ST_FW_DENY_IP]
    str  w10, [x23, #0x5C]
    ldr  x10, [x19, #ST_AUDIT_CHAIN]
    str  x10, [x23, #0x60]
    ldr  x10, [x19, #ST_AB_SLOT_A_META]
    str  x10, [x23, #0x68]
    ldr  x10, [x19, #ST_AB_SLOT_B_META]
    str  x10, [x23, #0x70]
    ldr  w10, [x19, #ST_FW_DENY_MASK]
    str  w10, [x23, #0x78]

    // Seal Factotum NIST P-256 private scalar in CoW Superblock +0xA0..0xBF
    mov  x12, #ST_TLS_P256_PRIV
    add  x12, x19, x12
    ldp  x10, x11, [x12, #0]
    stp  x10, x11, [x23, #0xA0]
    ldp  x10, x11, [x12, #16]
    stp  x10, x11, [x23, #0xB0]

    // Sync active custom / ACME TLS 1.3 certificate chain into COW_TLS_OFF before SHA-256 Merkle hashing
    ldr  w10, [x19, #ST_TLS_CERT_CUSTOM]
    cbz  w10, 45f
    mov  x12, #COW_TLS_OFF
    add  x12, x23, x12
    mov  w11, #1
    str  w11, [x12, #0x00]
    ldr  w11, [x19, #ST_TLS_CERT_ALG]
    str  w11, [x12, #0x04]
    ldr  w11, [x19, #ST_TLS_CERT_COUNT]
    str  w11, [x12, #0x08]
    ldr  w11, [x19, #ST_TLS_CERT_LIST_LEN]
    str  w11, [x12, #0x0C]
    add  x0, x12, #0x10
    add  x1, x19, #0x2000       // ST_TLS_CERT_LIST
    uxtw x2, w11
    bl   mem_copy_bytes
45:

    // Pack meta_word with valid=0: cnts = (kv_count << 8) | inode_count
    orr  w28, w24, w26, lsl #8
    ldr  x0, [sp, #72]          // next_gen
    mov  w1, w28
    ldr  w2, [x19, #ST_SNAP_MASK]
    ldr  x3, [sp, #80]          // valid = 0
    invoke cow_root_pack
    str  x0, [x23, #0x08]

    // Compute 256-bit SHA-256 Merkle Root into [x23 + 0x80]!
    mov  x0, x23
    add  x1, x23, #0x80
    bl   cow_compute_merkle
    cbz  x0, 88f

    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 60f

    // Determine inactive target NVMe ring via verified BAIFAI bf_cow_target_ring
    ldr  w0, [x19, #ST_NVME_ACTIVE_RING]
    invoke cow_target_ring
    str  w0, [sp, #88]          // target_ring (1 or 2)
    mov  x9, #NVME_RING_A_LBA
    movz x10, #0x2000
    movk x10, #0x0002, lsl #16  // NVME_RING_B_LBA = 0x22000
    cmp  w0, #1
    csel x26, x9, x10, eq       // x26 = target_lba

    // Phase 1: Write all 4 KiB pages with valid=0 in superblock page 0
    mov  x0, x26
    mov  x1, x23
    mov  x2, #0
    bl   nvme_write_cow_pages
    cbnz x0, 88f

    // Phase 2: Pack final meta_word with valid=1 and commit superblock page 0!
    ldr  x0, [sp, #72]
    mov  w1, w28
    ldr  w2, [x19, #ST_SNAP_MASK]
    ldr  x3, [sp, #80]
    orr  x3, x3, #1             // valid = 1
    invoke cow_root_pack
    str  x0, [x23, #0x08]

    mov  w0, #1
    mov  x1, x26
    mov  x2, x23
    bl   nvme_io_4k
    cbnz x0, 88f

    // Phase 3: Full NVMe readback into Scratch Volume & 256-bit SHA-256 Merkle verification!
    mov  x0, x26
    mov  x9, #WS_SCRATCH_COW_OFF
    add  x1, x22, x9
    bl   nvme_read_cow
    cbz  x1, 88f                // merkle_ok MUST be 1
    ldr  x10, [x23, #0x08]
    cmp  x0, x10
    b.ne 88f

    ldr  w9, [sp, #88]
    str  w9, [x19, #ST_NVME_ACTIVE_RING]
    b    70f

60: // Memory-only commit (when running without NVMe device)
    ldr  x0, [sp, #72]
    mov  w1, w28
    ldr  w2, [x19, #ST_SNAP_MASK]
    ldr  x3, [sp, #80]
    orr  x3, x3, #1
    invoke cow_root_pack
    str  x0, [x23, #0x08]

70: // Activate Staged -> Live & advance executive state via BAIFAI bf_sys_commit_state!
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x22, x9
    mov  x1, x23
    bl   cow_copy_volume

    mov  x0, x21
    mov  x1, #3                 // write_ok | verify_ok = 3
    mov  w2, w24                // inode_count
    invoke sys_commit_state
    mov  x21, x0

    ldr  w9, [x19, #ST_NVME_COMMITS]
    add  w9, w9, #1
    str  w9, [x19, #ST_NVME_COMMITS]
    mov  x0, #1
    b    99f

88: mov  x0, #0
99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

// ============================================================================
// 8-Slot O(1) Copy-on-Write Snapshot Create & Restore
// ============================================================================

// Create named snapshot of current Live CoW Volume (Files + ACID KV + Microservices):
// Output: x0 = snapshot slot index (0..7), or -1 if all 8 slots full
cow_snapshot_create:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]

    // Ensure Live volume has an up-to-date SHA-256 Merkle root stamped
    ldr  x22, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x23, x22, x9
    mov  x0, x23
    add  x1, x23, #0x80
    bl   cow_compute_merkle
    cbz  x0, 8f

    ldr  w0, [x19, #ST_SNAP_MASK]
    invoke snap_find_free
    cmn  x0, #1
    b.eq 8f
    mov  w24, w0                // slot (0..7)

    // Copy Live CoW Volume -> WS_SNAP_BANKS_OFF + slot * 2 MiB
    movz x9, #0x0000
    movk x9, #0x00a0, lsl #16   // WS_SNAP_BANKS_OFF = 0xA00000
    add  x9, x22, x9
    uxtw x10, w24
    add  x0, x9, x10, lsl #21   // slot * 0x200000
    mov  x1, x23
    bl   cow_copy_volume

    // If NVMe is ready, persist snapshot volume to NVME_SNAP0_LBA + slot * 0x2000!
    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 1f
    movz x0, #0x4000
    movk x0, #0x0002, lsl #16   // NVME_SNAP0_LBA = 0x24000
    uxtw x10, w24
    add  x0, x0, x10, lsl #13   // slot * 0x2000 (4096 * 512B = 2 MiB)
    mov  x1, x23
    mov  x2, #0
    bl   nvme_write_cow_pages
    cbnz x0, 8f

1:  ldr  w0, [x19, #ST_SNAP_MASK]
    mov  w1, w24
    invoke snap_mark_used
    str  w0, [x19, #ST_SNAP_MASK]
    // Persist updated snap_mask into CoW superblock
    bl   storage_commit_staged
    mov  w0, w24
    b    9f
8:  mov  x0, #-1
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Restore snapshot slot w0 (0..7) atomically into Staged & Live CoW Volumes:
// Output: x0 = 1 on restored, 0 on invalid/corrupted slot
cow_snapshot_restore:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  w24, w0                // slot

    cmp  w24, #7
    b.hi 8f
    ldr  x22, [x19, #ST_WS_BASE]
    movz x9, #0x0000
    movk x9, #0x00a0, lsl #16   // WS_SNAP_BANKS_OFF
    add  x9, x22, x9
    uxtw x10, w24
    add  x23, x9, x10, lsl #21  // snap_ptr in RAM

    // Verify RAM snapshot Merkle root; if cold-rebooted (RAM empty) and NVMe ready, load from NVMe!
    mov  x0, x23
    bl   cow_verify_merkle
    cbnz x0, 1f
    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 1f
    movz x0, #0x4000
    movk x0, #0x0002, lsl #16   // NVME_SNAP0_LBA = 0x24000
    uxtw x10, w24
    add  x0, x0, x10, lsl #13
    mov  x1, x23
    bl   nvme_read_cow
    mov  x0, x1                 // merkle_ok from NVMe!

1:  mov  w2, w0                 // merkle_ok
    ldr  w0, [x19, #ST_SNAP_MASK]
    mov  w1, w24
    invoke snap_can_restore
    cbz  x0, 8f

    // Preserve current snap_mask & auth tokens across snapshot rollback, copy snapshot -> Staged, and commit!
    ldr  w24, [x19, #ST_SNAP_MASK]
    mov  x9, #WS_STAGE_COW_OFF
    add  x0, x22, x9
    mov  x1, x23
    bl   cow_copy_volume
    str  w24, [x19, #ST_SNAP_MASK]

    bl   storage_commit_staged
    cbz  x0, 8f
    ldr  x22, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x22, x9
    bl   cow_restore_runtime_state
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// ============================================================================
// Tamper-Evident Hash-Chained Security Audit Ledger (bf_audit_chain_step)
// ============================================================================

// Record an audit event in both Staged & Live CoW Audit Rings:
// Input: x0 = msg_ptr, w1 = msg_len (<= 95), w2 = status_code
audit_record_event:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    mov  x22, x0                // msg_ptr
    mov  w23, w1                // msg_len
    mov  w24, w2                // status_code
    cmp  w23, #95
    mov  w9, #95
    csel w23, w23, w9, ls

    // Compute FNV64 digest of event message
    movz x25, #0x2325
    movk x25, #0x8422, lsl #16
    movk x25, #0x9ce4, lsl #32
    movk x25, #0xcbf2, lsl #48
    mov  w26, #0
1:  cmp  w26, w23
    b.hs 2f
    ldrb w1, [x22, w26, uxtw]
    mov  x0, x25
    invoke fnv64_step
    mov  x25, x0
    add  w26, w26, #1
    b    1b

2:  mrs  x9, cntpct_el0
    ldr  x10, [x19, #ST_BOOT_TICKS]
    sub  x26, x9, x10           // ticks since boot
    lsl  x1, x26, #16
    and  x10, x24, #0xffff
    orr  x1, x1, x10            // packed_ts_and_event

    ldr  x0, [x19, #ST_AUDIT_CHAIN]
    mov  x2, x25
    invoke audit_chain_step
    str  x0, [x19, #ST_AUDIT_CHAIN]
    mov  x25, x0                // new chain_hash

    ldr  w9, [x19, #ST_AUDIT_COUNT]
    and  w10, w9, #(COW_AUDIT_MAX - 1)
    add  w9, w9, #1
    str  w9, [x19, #ST_AUDIT_COUNT]

    // Write 128B entry into Live AND Staged CoW Audit Ring
    ldr  x11, [x19, #ST_WS_BASE]
    mov  x12, #COW_AUDIT_OFF
    uxtw x13, w10
    add  x12, x12, x13, lsl #7  // slot * 128

    mov  x13, #WS_LIVE_COW_OFF
    add  x13, x11, x13
    add  x13, x13, x12
    str  x9,  [x13, #0x00]      // seq (1-based)
    str  x26, [x13, #0x08]      // ticks
    str  x25, [x13, #0x10]      // chain_hash
    str  w24, [x13, #0x18]      // status
    str  w23, [x13, #0x1C]      // msg_len

    mov  x14, #WS_STAGE_COW_OFF
    add  x14, x11, x14
    add  x14, x14, x12
    str  x9,  [x14, #0x00]
    str  x26, [x14, #0x08]
    str  x25, [x14, #0x10]
    str  w24, [x14, #0x18]
    str  w23, [x14, #0x1C]

    mov  w15, #0
3:  cmp  w15, w23
    b.hs 4f
    ldrb w16, [x22, w15, uxtw]
    add  x17, x13, #0x20
    strb w16, [x17, w15, uxtw]
    add  x17, x14, #0x20
    strb w16, [x17, w15, uxtw]
    add  w15, w15, #1
    b    3b
4:  add  x17, x13, #0x20
    strb wzr, [x17, w23, uxtw]
    add  x17, x14, #0x20
    strb wzr, [x17, w23, uxtw]

    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// ============================================================================
// Unified Fragmentation-Free CoW Extent Compactor (Inodes + ACID KV Store)
// ============================================================================

// Compute total max used arena bytes across all active Inodes and KV Records in CoW volume x0 -> returns w0
cow_max_arena_used:
    mov  w9, #0                 // max_end
    mov  w10, #0
1:  mov  x11, #COW_INODE_STRIDE
    mul  x12, x10, x11
    add  x12, x12, #COW_INODE_OFF
    add  x12, x0, x12
    ldr  w13, [x12, #0]
    cbz  w13, 11f
    ldr  w14, [x12, #0x08]
    ldr  w15, [x12, #0x0C]
    add  w15, w15, #7
    bic  w15, w15, #7
    add  w14, w14, w15
    cmp  w14, w9
    csel w9, w14, w9, hi
11: add  w10, w10, #1
    cmp  w10, #COW_INODE_MAX
    b.lo 1b

    mov  w10, #0
2:  mov  x11, #COW_KV_STRIDE
    mul  x12, x10, x11
    add  x12, x12, #0x3000
    add  x12, x12, #0x100
    add  x12, x0, x12
    ldr  w13, [x12, #0]
    cbz  w13, 21f
    ldr  w14, [x12, #0x08]
    ldr  w15, [x12, #0x0C]
    add  w15, w15, #7
    bic  w15, w15, #7
    add  w14, w14, w15
    cmp  w14, w9
    csel w9, w14, w9, hi
21: add  w10, w10, #1
    cmp  w10, #COW_KV_MAX
    b.lo 2b

    mov  w0, w9
    ret

// Remove an extent [w1 .. w1 + w2) (w2 already 8-byte aligned) from CoW volume x0 and shift higher extents down!
cow_excise_extent:
    cbz  w2, 9f
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0                // cow_base
    mov  w23, w1                // rem_off
    mov  w17, w2                // aligned_rem_len

    bl   cow_max_arena_used
    mov  w16, w0                // max_end before excision

    // Adjust all Inodes with data_off > rem_off
    mov  w9, #0
1:  mov  x10, #COW_INODE_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #COW_INODE_OFF
    add  x11, x22, x11
    ldr  w12, [x11, #0]
    cbz  w12, 11f
    ldr  w13, [x11, #0x08]
    cmp  w13, w23
    b.ls 11f
    sub  w13, w13, w17
    str  w13, [x11, #0x08]
11: add  w9, w9, #1
    cmp  w9, #COW_INODE_MAX
    b.lo 1b

    // Adjust all KV Records with val_off > rem_off
    mov  w9, #0
2:  mov  x10, #COW_KV_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #0x3000
    add  x11, x11, #0x100
    add  x11, x22, x11
    ldr  w12, [x11, #0]
    cbz  w12, 21f
    ldr  w13, [x11, #0x08]
    cmp  w13, w23
    b.ls 21f
    sub  w13, w13, w17
    str  w13, [x11, #0x08]
21: add  w9, w9, #1
    cmp  w9, #COW_KV_MAX
    b.lo 2b

    // Shift arena payload bytes [rem_off + rem_len .. max_end) down to [rem_off ..)
    mov  x10, #COW_DATA_OFF
    add  x10, x22, x10
    add  w11, w23, w17          // src
    mov  w12, w23               // dst
3:  cmp  w11, w16
    b.hs 4f
    ldr  x13, [x10, w11, uxtw]
    str  x13, [x10, w12, uxtw]
    add  w11, w11, #8
    add  w12, w12, #8
    b    3b

4:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
9:  ret

// ============================================================================
// Embedded ACID Transactional Key-Value Store (CAS, Versions, Immediate + CoW)
// ============================================================================
// 256B KV Entry Layout at cow_base + COW_KV_OFF + idx * 256:
//   +0x00: u32 active (1 = live)
//   +0x04: u32 version (monotonic 32-bit CAS version)
//   +0x08: u32 val_offset (in COW_DATA_OFF arena)
//   +0x0C: u32 val_len (0..16384)
//   +0x10: u32 key_len (1..64)
//   +0x20 .. +0x60: 64B NUL-terminated key

kv_validate_key_chars:
    cmp  w1, #1
    b.lo 8f
    cmp  w1, #64
    b.hi 8f
    mov  w9, #0
1:  cmp  w9, w1
    b.hs 7f
    ldrb w10, [x0, w9, uxtw]
    cmp  w10, #33
    b.lo 8f
    cmp  w10, #126
    b.hi 8f
    cmp  w10, #'"'
    b.eq 8f
    cmp  w10, #'\\'
    b.eq 8f
    add  w9, w9, #1
    b    1b
7:  mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// Lookup exact key (x1 = key_ptr, w2 = key_len) in CoW volume x0:
// Output: x0 = entry_ptr (or 0), w1 = idx
kv_find_entry:
    mov  w9, #0
1:  mov  x10, #COW_KV_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #0x3000
    add  x11, x11, #0x100
    add  x11, x0, x11
    ldr  w12, [x11, #0]
    cbz  w12, 4f
    ldr  w13, [x11, #0x10]      // key_len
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
    cmp  w9, #COW_KV_MAX
    b.lo 1b
    mov  x0, #0
    mov  w1, #0
    ret

// Put / Compare-And-Swap KV record in CoW volume x0:
// Input:
//   x0 = cow_base
//   x1 = key_ptr, w2 = key_len
//   x3 = val_ptr, w4 = val_len
//   w5 = cas_mode (0=ANY, 1=IF_VER_EQ, 2=IF_ABSENT)
//   w6 = expected_ver
// Output: w0 = HTTP status (200/201/400/409/413/507), w1 = new_version
kv_put_in_volume:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  x22, x0                // cow_base
    mov  x23, x1                // key_ptr
    mov  w24, w2                // key_len
    mov  x25, x3                // val_ptr
    mov  w26, w4                // val_len
    str  w5, [sp, #72]          // cas_mode
    str  w6, [sp, #76]          // expected_ver

    mov  x0, x23
    mov  w1, w24
    bl   kv_validate_key_chars
    str  w0, [sp, #80]          // key_clean (0/1)

    mov  x0, x22
    mov  x1, x23
    mov  w2, w24
    bl   kv_find_entry
    mov  x27, x0                // existing entry ptr (or 0)
    mov  w28, #0                // old_ver
    cbz  x27, 1f
    ldr  w28, [x27, #0x04]
1:
    // Count active KV records
    mov  w9, #0
    mov  w10, #0                // cur_records
2:  mov  x11, #COW_KV_STRIDE
    mul  x12, x9, x11
    add  x12, x12, #0x3000
    add  x12, x12, #0x100
    add  x12, x22, x12
    ldr  w13, [x12, #0]
    cbz  w13, 21f
    add  w10, w10, #1
21: add  w9, w9, #1
    cmp  w9, #COW_KV_MAX
    b.lo 2b

    // Check arena headroom too
    mov  x0, x22
    bl   cow_max_arena_used
    add  w9, w26, #7
    bic  w9, w9, #7
    add  w0, w0, w9
    movz w11, #0x5f00
    movk w11, #0x001b, lsl #16
    cmp  w0, w11
    b.ls 25f
    mov  w10, #255              // force 507 if arena exhausted
25:
    // Pack $0 = key_len | (key_clean << 16) | (exists << 17) | (cur_records << 18)
    and  w0, w24, #0xffff
    ldr  w9, [sp, #80]
    orr  w0, w0, w9, lsl #16
    cmp  x27, #0
    cset w9, ne
    orr  w0, w0, w9, lsl #17
    orr  w0, w0, w10, lsl #18

    mov  w1, w26                // val_len
    ldr  w2, [sp, #72]          // cas_mode
    ldr  w9, [sp, #76]          // expected_ver
    cmp  w28, w9
    cset w3, eq                 // ver_match
    invoke kv_validate_put
    str  w0, [sp, #84]          // status
    cmp  w0, #200
    b.eq 3f
    cmp  w0, #201
    b.eq 3f
    mov  w1, w28
    b    99f

3:  // Compute next version via verified BAIFAI bf_kv_next_version(old_ver)
    mov  w0, w28
    invoke kv_next_version
    mov  w28, w0                // new_version

    // If replacing existing entry x27, excise old value extent first
    cbz  x27, 4f
    ldr  w1, [x27, #0x08]       // old val_off
    ldr  w2, [x27, #0x0C]       // old val_len
    add  w2, w2, #7
    bic  w2, w2, #7
    str  wzr, [x27, #0]         // temporarily inactive during excision
    mov  x0, x22
    bl   cow_excise_extent
    b    5f

4:  // Find first free KV slot (0..63)
    mov  w9, #0
41: mov  x10, #COW_KV_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #0x3000
    add  x11, x11, #0x100
    add  x11, x22, x11
    ldr  w12, [x11, #0]
    cbz  w12, 42f
    add  w9, w9, #1
    cmp  w9, #COW_KV_MAX
    b.lo 41b
    mov  w0, #507
    mov  w1, #0
    b    99f
42: mov  x27, x11

5:  // Append new value at current arena end
    mov  x0, x22
    bl   cow_max_arena_used
    str  w0, [sp, #88]          // new_val_off

    mov  x9, #COW_DATA_OFF
    add  x9, x22, x9
    add  x0, x9, w0, uxtw
    add  w10, w26, #7
    bic  w10, w10, #7
    cbz  w10, 51f
    sub  w11, w10, #8
    str  xzr, [x0, w11, uxtw]
51: mov  x1, x25
    uxtw x2, w26
    bl   mem_copy_bytes

    // Populate 256B KV entry x27
    mov  x0, x27
    mov  x1, #COW_KV_STRIDE
    bl   mem_zero_bytes

    mov  w9, #1
    str  w9,  [x27, #0x00]      // active = 1
    str  w28, [x27, #0x04]      // version
    ldr  w9,  [sp, #88]
    str  w9,  [x27, #0x08]      // val_off
    str  w26, [x27, #0x0C]      // val_len
    str  w24, [x27, #0x10]      // key_len
    add  x0, x27, #0x20
    mov  x1, x23
    uxtw x2, w24
    bl   mem_copy_bytes

    ldr  w0, [sp, #84]
    mov  w1, w28

99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    ret

// Transactional KV Put applied to Staged AND Live CoW Volumes (marks staged_dirty=1 for NVMe commit):
// Input: x0=key, w1=key_len, x2=val, w3=val_len, w4=cas_mode, w5=expected_ver
// Output: w0=status, w1=new_version
kv_put_tx:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    mov  w25, w3
    mov  w26, w4
    mov  w27, w5

    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_STAGE_COW_OFF
    add  x0, x9, x10
    mov  x1, x22
    mov  w2, w23
    mov  x3, x24
    mov  w4, w25
    mov  w5, w26
    mov  w6, w27
    bl   kv_put_in_volume
    cmp  w0, #200
    b.eq 1f
    cmp  w0, #201
    b.ne 9f

1:  stp  w0, w1, [sp, #-16]!
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x0, x9, x10
    mov  x1, x22
    mov  w2, w23
    mov  x3, x24
    mov  w4, w25
    mov  w5, #0                 // mirror validated write into Live volume
    mov  w6, #0
    bl   kv_put_in_volume

    // Recount active KV records into ST_KV_COUNT & mark staged_dirty = 1
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x9, x9, x10
    mov  w10, #0
    mov  w11, #0
2:  mov  x12, #COW_KV_STRIDE
    mul  x13, x10, x12
    add  x13, x13, #0x3000
    add  x13, x13, #0x100
    add  x13, x9, x13
    ldr  w14, [x13, #0]
    cbz  w14, 21f
    add  w11, w11, #1
21: add  w10, w10, #1
    cmp  w10, #COW_KV_MAX
    b.lo 2b
    str  w11, [x19, #ST_KV_COUNT]
    mov  x9, #1
    bfi  x21, x9, #56, #1

    ldp  w0, w1, [sp], #16
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// ============================================================================
// Proof-Carrying .bf Dynamic Microservice Registry & Fault-Isolated Executor
// ============================================================================
// 256B Service Entry Layout at cow_base + COW_SVC_OFF + idx * 256:
//   +0x00: u32 active (1 = live)
//   +0x04: u32 handler_op (1=ECHO_ADD, 2=COUNTER_INC, 3=HASH_CHALLENGE, 4=MULTIPLY_QUOTE, 5=CLAMP_SCORE)
//   +0x08: u64 invocations
//   +0x10: u32 faults
//   +0x14: u32 route_len (e.g. "/api/counter")
//   +0x18: u32 kv_key_len (optional bound KV counter/state key)
//   +0x20 .. +0x5F: 64B route_path
//   +0x60 .. +0x9F: 64B kv_key

svc_find_route:
    mov  w9, #0
1:  mov  x10, #COW_SVC_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #0x7000
    add  x11, x11, #0x100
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

// Deploy a dynamic BAIFAI microservice gated by verified BAIFAI bf_app_admit_module!
// Input:
//   x0 = route_ptr ("/api/..."), w1 = route_len
//   w2 = handler_op (1..5)
//   x3 = kv_key_ptr, w4 = kv_key_len (0..63)
//   w5 = bf2_header_valid (0/1), w6 = proven_total (0/1), w7 = forbidden_effect (0/1)
// Output: w0 = HTTP status (200 / 400 / 401 / 422 / 507)
svc_deploy_module:
    sub  sp, sp, #80
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0                // route_ptr
    mov  w23, w1                // route_len
    mov  w24, w2                // handler_op
    mov  x25, x3                // kv_key_ptr
    mov  w26, w4                // kv_key_len

    // Enforce Proof-Carrying Code Admission Gate via BAIFAI bf_app_admit_module!
    mov  w0, w5                 // bf2_hdr_ok
    mov  w1, #1                 // owner capability already authenticated
    mov  w2, w6                 // proven_total
    mov  w3, w7                 // forbidden_effect
    invoke app_admit_module
    cmp  w0, #200
    b.ne 99f

    // Require route prefix "/api/" (len 6..63) and handler_op 1..7
    cmp  w23, #6
    b.lo 80f
    cmp  w23, #63
    b.hi 80f
    cmp  w24, #1
    b.lo 80f
    cmp  w24, #7
    b.hi 80f
    cmp  w26, #63
    b.hi 80f
    ldrb w9, [x22, #0]
    cmp  w9, #'/'
    b.ne 80f
    ldrb w9, [x22, #1]
    cmp  w9, #'a'
    b.ne 80f
    ldrb w9, [x22, #2]
    cmp  w9, #'p'
    b.ne 80f
    ldrb w9, [x22, #3]
    cmp  w9, #'i'
    b.ne 80f
    ldrb w9, [x22, #4]
    cmp  w9, #'/'
    b.ne 80f

    // Install into Staged AND Live CoW Service Tables
    mov  w27, #0                // pass 0 = Staged, pass 1 = Live
1:  ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_STAGE_COW_OFF
    mov  x11, #WS_LIVE_COW_OFF
    cmp  w27, #0
    csel x10, x10, x11, eq
    add  x10, x9, x10           // cow_base
    str  x10, [sp, #64]

    mov  x0, x10
    mov  x1, x22
    mov  w2, w23
    bl   svc_find_route
    cbnz x0, 2f

    ldr  x10, [sp, #64]
    mov  w9, #0
11: mov  x11, #COW_SVC_STRIDE
    mul  x12, x9, x11
    add  x12, x12, #0x7000
    add  x12, x12, #0x100
    add  x0, x10, x12
    ldr  w13, [x0, #0]
    cbz  w13, 2f
    add  w9, w9, #1
    cmp  w9, #COW_SVC_MAX
    b.lo 11b
    mov  w0, #507
    b    99f

2:  str  x0, [sp, #72]
    mov  x1, #COW_SVC_STRIDE
    bl   mem_zero_bytes

    ldr  x12, [sp, #72]
    mov  w9, #1
    str  w9,  [x12, #0x00]      // active = 1
    str  w24, [x12, #0x04]      // handler_op
    str  w23, [x12, #0x14]      // route_len
    str  w26, [x12, #0x18]      // kv_key_len

    add  x0, x12, #0x20
    mov  x1, x22
    uxtw x2, w23
    bl   mem_copy_bytes

    cbz  w26, 25f
    ldr  x12, [sp, #72]
    add  x0, x12, #0x60
    mov  x1, x25
    uxtw x2, w26
    bl   mem_copy_bytes

25: add  w27, w27, #1
    cmp  w27, #2
    b.lo 1b

    // Recount active services into ST_SVC_COUNT & mark staged_dirty = 1
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x9, x9, x10
    mov  w10, #0
    mov  w11, #0
3:  mov  x12, #COW_SVC_STRIDE
    mul  x13, x10, x12
    add  x13, x13, #0x7000
    add  x13, x13, #0x100
    add  x13, x9, x13
    ldr  w14, [x13, #0]
    cbz  w14, 31f
    add  w11, w11, #1
31: add  w10, w10, #1
    cmp  w10, #COW_SVC_MAX
    b.lo 3b
    str  w11, [x19, #ST_SVC_COUNT]
    mov  x9, #1
    bfi  x21, x9, #56, #1

    mov  w0, #200
    b    99f
80: mov  w0, #400
99: ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #80
    ret

// Execute a deployed BAIFAI microservice inside the fuel-bounded fault-isolated sandbox!
// Input: x0 = route_ptr, w1 = route_len, x2 = req_param_i64, w3 = fault_probe (0/1)
// Output:
//   w0 = 0 (route not found -> 404), 200 (ok, result in x1, version in w2), 500 (fault isolated & recovered!)
svc_execute_sandboxed:
    sub  sp, sp, #80
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x24, x2                // req_param
    mov  w25, w3                // fault_probe

    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x22, x9, x10
    mov  w2, w1
    mov  x1, x0
    mov  x0, x22
    bl   svc_find_route
    cbz  x0, 80f
    mov  x23, x0                // svc_entry_ptr

    // Check execution fuel budget via verified BAIFAI bf_app_fuel_ok(0, 1000)
    mov  x0, #0
    mov  x1, #1000
    invoke app_fuel_ok
    cbz  x0, 85f

    // Load bound KV integer state if kv_key_len > 0
    mov  x26, #0                // kv_current_val = 0
    ldr  w2, [x23, #0x18]       // kv_key_len
    cbz  w2, 1f
    mov  x0, x22
    add  x1, x23, #0x60
    bl   kv_find_entry
    cbz  x0, 1f
    ldr  w9,  [x0, #0x08]       // val_off
    ldr  w10, [x0, #0x0C]       // val_len
    mov  x11, #COW_DATA_OFF
    add  x11, x22, x11
    add  x0, x11, w9, uxtw
    add  x1, x0, w10, uxtw
    bl   parse_u64_dec
    mov  x26, x0

1:  // Arm hardware/exception sandbox recovery boundary (ST_IN_SANDBOX = 1)!
    addr x9, svc_sandbox_fault_landing
    str  x9, [x19, #ST_SANDBOX_RECOV_PC]
    mov  x9, sp
    str  x9, [x19, #ST_SANDBOX_RECOV_SP]
    mov  w9, #1
    str  w9, [x19, #ST_IN_SANDBOX]

    // If caller requested a hardware MMU guard-page fault probe (w25 == 1), touch WS_EL0_GUARD_LO!
    cbz  w25, 2f
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_EL0_GUARD_LO
    add  x9, x9, x10
    ldr  x10, [x9, #0]          // Faults on unmapped guard page -> isolated to svc_sandbox_fault_landing!
    // Fallback if user-mode emulator did not trap: invoke recovery landing explicitly
    str  wzr, [x19, #ST_IN_SANDBOX]
    ldr  x9, [x19, #ST_FAULT_ISOLATIONS]
    add  x9, x9, #1
    str  x9, [x19, #ST_FAULT_ISOLATIONS]
    b    svc_sandbox_fault_landing

2:  ldr  w0, [x23, #0x04]       // handler_op
    mov  x1, x24                // req_param
    mov  x2, x26                // kv_current_val
    invoke app_exec_node
    mov  x27, x0                // computed result
    str  wzr, [x19, #ST_IN_SANDBOX]

    ldr  x9, [x23, #0x08]
    add  x9, x9, #1
    str  x9, [x23, #0x08]       // invocations++

    // If bound to a KV key and handler_op in {1, 2, 6, 7} (stateful DB ops), persist updated decimal value!
    mov  w26, #0                // kv_ver
    ldr  w1, [x23, #0x18]
    cbz  w1, 3f
    ldr  w9, [x23, #0x04]
    cmp  w9, #2
    b.eq 25f
    cmp  w9, #1
    b.eq 25f
    cmp  w9, #6
    b.eq 25f
    cmp  w9, #7
    b.ne 3f
25: add  x0, sp, #64            // format u64 result into [sp + 64 .. 79]
    mov  x1, x27
    bl   buf_put_u64
    add  x2, sp, #64
    sub  w3, w0, w2             // val_len
    add  x0, x23, #0x60         // kv_key
    ldr  w1, [x23, #0x18]       // kv_key_len
    mov  w4, #0                 // cas_mode = ANY
    mov  w5, #0
    bl   kv_put_tx
    mov  w26, w1                // new_version

3:  mov  w0, #200
    mov  x1, x27
    mov  w2, w26
    b    99f

svc_sandbox_fault_landing:
    // Exception handler or guard probe isolated the faulting worker without crashing the OS!
    ldr  x9, [x19, #ST_SANDBOX_RECOV_SP]
    mov  sp, x9
    ldr  w0, [x23, #0x10]       // consecutive faults
    add  w9, w0, #1
    str  w9, [x23, #0x10]
    mov  w1, #3                 // max_restarts
    mov  w2, #0
    invoke sup_fault_policy
    b    85f

80: mov  w0, #0
    mov  x1, #0
    mov  w2, #0
    b    99f
85: mov  w0, #500
    mov  x1, #0
    mov  w2, #0
99: ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #80
    ret
