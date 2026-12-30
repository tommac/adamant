// ============================================================================
// Adamant OS — NVMe driver, authenticated copy-on-write volumes (format 2), snapshots,
// KV store and audit chain. Decisions are in fs/*.bfc and db/kv_store.bfc.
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
1:  mrs  x10, cntvct_el0
    add  x9, x10, x9
3:  mrs  x10, cntvct_el0
    cmp  x10, x9
    b.lo 3b
2:  ret

// ============================================================================
// NVMe: one command outstanding at a time, every answer checked against it
// ============================================================================

// Send the 64-byte command at x0 (its CID is filled in) on queue w1 (0 admin, 1 I/O) and wait.
// x0 = 0 done, 1 = the controller answered with an error status,
//     -1 = no answer that can be trusted: the controller was stopped, so it no longer writes to our memory.
nvme_cmd:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  w24, w1
    staddr x28, ST_NVME_PRIV
    ldr  w9, [x28, #(ST_NVME_STATE - ST_NVME_PRIV)]
    cmp  w9, #3
    b.eq 8f
    ldr  x22, [x19, #ST_NVME_REGS]

    ldr  w9, [x19, #ST_NVME_CID]        // 1..0xFFFE, so a late answer to an older command never matches
    add  w25, w9, #1
    mov  w10, #0xFFFE
    cmp  w25, w10
    csinc w25, w25, wzr, ls
    str  w25, [x19, #ST_NVME_CID]
    strh w25, [x0, #2]

    mov  w9, #12
    umaddl x26, w24, w9, x19
    add  x26, x26, #ST_NVME_ASQ_TAIL    // {tail, head, phase} of this queue pair
    ldr  x27, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x27, x27, x9
    add  x27, x27, x24, lsl #13         // its submission queue; the completion queue is one page further
    ldr  w11, [x26]
    add  x12, x27, x11, lsl #6
    mov  x13, #0
1:  ldr  x14, [x0, x13]
    str  x14, [x12, x13]
    add  x13, x13, #8
    cmp  x13, #64
    b.lo 1b
    dsb  sy
    add  w11, w11, #1
    ldr  w9, [x28, #(ST_NVME_DEPTH - ST_NVME_PRIV)]
    cmp  w11, w9
    csel w11, w11, wzr, lo
    str  w11, [x26]
    ldr  w9, [x19, #ST_NVME_DSTRD]      // stride in bytes
    lsl  w10, w24, #1
    mul  w10, w10, w9
    add  x10, x10, #0x1000
    str  w11, [x22, x10]
    dsb  sy

    ldr  x9, [x19, #ST_TIMER_HZ]
    mov  x10, #NVME_CMD_MS
    mul  x9, x9, x10
    mov  x10, #1000
    udiv x9, x9, x10
    mrs  x10, cntvct_el0
    add  x23, x10, x9                   // deadline
    ldr  w11, [x26, #4]
    add  x27, x27, #0x1000
    add  x27, x27, x11, lsl #4
    ldr  w12, [x26, #8]
2:  ldr  x9, [x27, #8]                  // SQHD, SQID, CID, phase and status in one access
    ubfx x10, x9, #48, #1
    cmp  w10, w12
    b.eq 3f
    yield
    mrs  x10, cntvct_el0
    cmp  x10, x23
    b.lo 2b
    b    7f
3:  dsb  sy
    mov  x23, x9
    mov  x0, x9
    mov  w1, w24
    mov  w2, w25
    ldr  w3, [x28, #(ST_NVME_DEPTH - ST_NVME_PRIV)]
    invoke nvme_cqe_ok
    cbz  x0, 7f

    ldr  w11, [x26, #4]
    add  w11, w11, #1
    ldr  w9, [x28, #(ST_NVME_DEPTH - ST_NVME_PRIV)]
    cmp  w11, w9
    b.lo 4f
    mov  w11, #0
    ldr  w12, [x26, #8]
    eor  w12, w12, #1
    str  w12, [x26, #8]
4:  str  w11, [x26, #4]
    ldr  w9, [x19, #ST_NVME_DSTRD]
    lsl  w10, w24, #1
    add  w10, w10, #1
    mul  w10, w10, w9
    add  x10, x10, #0x1000
    str  w11, [x22, x10]
    dsb  sy
    lsr  x9, x23, #49
    cmp  x9, #0
    cset x0, ne
    b    9f

7:  bl   nvme_quiesce
8:  mov  x0, #-1
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// Disable the controller and wait until it says it has stopped: only then are the queues and the DMA page ours.
// If it never does, ST_NVME_STATE = 3 and nothing touches them again. Uses x9-x12 only.
nvme_quiesce:
    str  wzr, [x19, #ST_NVME_READY]
    ldr  x11, [x19, #ST_NVME_REGS]
    staddr x12, ST_NVME_PRIV
    ldr  w9, [x11, #0x14]
    bic  w9, w9, #1
    str  w9, [x11, #0x14]
    dsb  sy
    mrs  x9, cntvct_el0
    ldr  x10, [x12, #(ST_NVME_TICKS - ST_NVME_PRIV)]
    add  x10, x9, x10
1:  ldr  w9, [x11, #0x1c]               // CSTS; all ones when the device is gone, so RDY stays set
    tbz  w9, #0, 2f
    mrs  x9, cntvct_el0
    cmp  x9, x10
    b.lo 1b
    mov  w9, #3
    str  w9, [x12, #(ST_NVME_STATE - ST_NVME_PRIV)]
    ret
2:  dsb  sy
    mov  w9, #1
    str  w9, [x12, #(ST_NVME_STATE - ST_NVME_PRIV)]
    ret

// Boot: x0 = 1 when the controller works.
nvme_init:
    ldr  x9, [x19, #ST_NVME_REGS]
    cbnz x9, nvme_bringup
    mov  x0, #0                         // no device: ST_NVME_STATE stays 0
    ret

// (Re)start the controller: queues, namespace, one I/O queue pair. x0 = 1 and ST_NVME_READY = 1, or 0.
// Refuses register offsets outside the BAR, a page size other than 4 KiB, and a namespace that changed.
nvme_bringup:
    stp  x29, x30, [sp, #-96]!
    stp  x22, x23, [sp, #16]
    // [sp + 32 .. 95]: one command
    str  wzr, [x19, #ST_NVME_READY]
    staddr x23, ST_NVME_PRIV
    ldr  x22, [x19, #ST_NVME_REGS]
    ldr  w9, [x23, #(ST_NVME_STATE - ST_NVME_PRIV)]
    cmp  w9, #3
    b.eq 8f
    mov  w9, #1
    str  w9, [x23, #(ST_NVME_STATE - ST_NVME_PRIV)]

    mov  x10, #ST_NVME_BAR_LEN
    ldr  x1, [x19, x10]
    cmp  x1, #0x1000                    // 0 = the firmware did not say
    b.ls 8f
    ldr  x9, [x22, #0x00]               // CAP
    cmn  x9, #1
    b.eq 8f
    ubfx x0, x9, #32, #4                // DSTRD
    mov  w10, #4
    lsl  w10, w10, w0
    str  w10, [x19, #ST_NVME_DSTRD]
    ubfx x10, x9, #24, #8               // TO, units of 500 ms; at least one second
    mov  w11, #2
    cmp  w10, w11
    csel w10, w10, w11, hi
    ldr  x11, [x19, #ST_TIMER_HZ]
    lsr  x11, x11, #1
    mul  x11, x11, x10
    str  x11, [x23, #(ST_NVME_TICKS - ST_NVME_PRIV)]
    str  x9, [sp, #32]
    mov  x2, #NVME_MMIO_BYTES
    invoke nvme_bar_ok
    cbz  x0, 8f
    ldr  x0, [sp, #32]
    invoke nvme_queue_depth
    cbz  x0, 8f
    str  w0, [x23, #(ST_NVME_DEPTH - ST_NVME_PRIV)]

    bl   nvme_quiesce
    ldr  w9, [x23, #(ST_NVME_STATE - ST_NVME_PRIV)]
    cmp  w9, #3
    b.eq 8f

    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_NVME_OFF
    add  x10, x10, x9
    mov  x11, #0
1:  str  xzr, [x10, x11]
    add  x11, x11, #8
    cmp  x11, #0x5000
    b.lo 1b
    mov  w9, #1
    str  w9, [x19, #ST_NVME_ACQ_PHASE]
    str  w9, [x19, #ST_NVME_CQ_PHASE]
    str  wzr, [x19, #ST_NVME_ASQ_TAIL]
    str  wzr, [x19, #ST_NVME_ACQ_HEAD]
    str  wzr, [x19, #ST_NVME_SQ_TAIL]
    str  wzr, [x19, #ST_NVME_CQ_HEAD]

    ldr  w9, [x23, #(ST_NVME_DEPTH - ST_NVME_PRIV)]
    sub  w9, w9, #1
    orr  w9, w9, w9, lsl #16
    str  w9, [x22, #0x24]               // AQA
    add  x11, x10, #NVME_ASQ_OFF
    str  x11, [x22, #0x28]
    add  x11, x10, #NVME_ACQ_OFF
    str  x11, [x22, #0x30]
    dsb  sy
    movz w9, #0x0001                    // CC: enable, 4 KiB pages, 64-byte commands, 16-byte completions
    movk w9, #0x0046, lsl #16
    str  w9, [x22, #0x14]
    dsb  sy
    mrs  x9, cntvct_el0
    ldr  x10, [x23, #(ST_NVME_TICKS - ST_NVME_PRIV)]
    add  x10, x9, x10
2:  ldr  w9, [x22, #0x1c]
    tbnz w9, #1, 7f                     // fatal status
    tbnz w9, #0, 3f
    mrs  x9, cntvct_el0
    cmp  x9, x10
    b.lo 2b
    b    7f

3:  // Identify namespace 1
    bl   nvme_clear_frame_cmd
    mov  w9, #0x06
    str  w9, [sp, #32]
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_DMA_OFF)
    add  x10, x10, x9
    str  x10, [sp, #56]
    add  x0, sp, #32
    mov  w1, #0
    bl   nvme_cmd
    cbnz x0, 7f
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_DMA_OFF)
    add  x10, x10, x9
    ldr  x11, [x10]                     // NSZE
    ldrb w9, [x10, #26]
    and  w9, w9, #15
    add  x12, x10, #128
    ldr  w12, [x12, x9, lsl #2]         // LBA format in use: metadata bytes, then log2 of the block size
    ubfx w9, w12, #16, #8
    tst  w12, #0xffff
    csel w9, w9, wzr, eq                // blocks with metadata are nothing we can address
    ldr  x12, [x23, #(ST_NVME_NSZE - ST_NVME_PRIV)]
    cbz  x12, 4f
    cmp  x11, x12                       // after a restart it must be the namespace that was checked at boot
    b.ne 7f
    ldr  w12, [x19, #ST_NVME_LBA_SHIFT]
    cmp  w9, w12
    b.ne 7f
4:  str  x11, [x23, #(ST_NVME_NSZE - ST_NVME_PRIV)]
    str  w9, [x19, #ST_NVME_LBA_SHIFT]

    // Create the I/O completion queue, then the submission queue
    bl   nvme_clear_frame_cmd
    mov  w9, #0x05
    str  w9, [sp, #32]
    str  wzr, [sp, #36]
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_IOCQ_OFF)
    add  x10, x10, x9
    str  x10, [sp, #56]
    ldr  w9, [x23, #(ST_NVME_DEPTH - ST_NVME_PRIV)]
    sub  w9, w9, #1
    lsl  w9, w9, #16
    orr  w9, w9, #1
    str  w9, [sp, #72]
    mov  w9, #1
    str  w9, [sp, #76]
    add  x0, sp, #32
    mov  w1, #0
    bl   nvme_cmd
    cbnz x0, 7f

    bl   nvme_clear_frame_cmd
    mov  w9, #0x01
    str  w9, [sp, #32]
    str  wzr, [sp, #36]
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_IOSQ_OFF)
    add  x10, x10, x9
    str  x10, [sp, #56]
    ldr  w9, [x23, #(ST_NVME_DEPTH - ST_NVME_PRIV)]
    sub  w9, w9, #1
    lsl  w9, w9, #16
    orr  w9, w9, #1
    str  w9, [sp, #72]
    movz w9, #0x0001
    movk w9, #0x0001, lsl #16
    str  w9, [sp, #76]
    add  x0, sp, #32
    mov  w1, #0
    bl   nvme_cmd
    cbnz x0, 7f

    mov  w9, #2
    str  w9, [x23, #(ST_NVME_STATE - ST_NVME_PRIV)]
    mov  w9, #1
    str  w9, [x19, #ST_NVME_READY]
    mov  x0, #1
    b    9f
7:  bl   nvme_quiesce
8:  mov  x0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

// Clear the caller's 64-byte command at [sp + 32] and address it to namespace 1.
nvme_clear_frame_cmd:
    stp  xzr, xzr, [sp, #32]
    stp  xzr, xzr, [sp, #48]
    stp  xzr, xzr, [sp, #64]
    stp  xzr, xzr, [sp, #80]
    mov  w9, #1
    str  w9, [sp, #36]
    ret

// One I/O command on the DMA page: w0 = 0 flush, 1 write, 2 read; x1 = LBA (512-byte blocks), 8 blocks.
// x0 = 0 done, 1 = refused (by us or by the controller), -1 = the controller had to be stopped.
// After a -1 the controller is restarted for later commands; the one that failed is not repeated.
nvme_page_io:
    stp  x29, x30, [sp, #-96]!
    str  x22, [sp, #16]
    // [sp + 32 .. 95]: the command
    mov  w22, w0
    str  x1, [sp, #24]
    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 8f
    cbz  w22, 2f
    staddr x9, ST_NVME_NSZE
    ldr  x9, [x9]
    cmp  x9, #8
    b.lo 7f
    sub  x9, x9, #8
    cmp  x1, x9
    b.hi 7f
    cmp  w22, #1
    b.ne 2f
    mov  x0, x1
    staddr x9, ST_NVME_LAYOUT
    ldr  w1, [x9]
    invoke nvme_write_ok                // only inside our own partition, and only once it was recognised
    cbz  x0, 7f
2:  bl   nvme_clear_frame_cmd
    str  w22, [sp, #32]
    cbz  w22, 3f
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_DMA_OFF)
    add  x10, x10, x9
    str  x10, [sp, #56]
    ldr  x9, [sp, #24]
    str  x9, [sp, #72]
    mov  w9, #7
    str  w9, [sp, #80]
3:  add  x0, sp, #32
    mov  w1, #1
    bl   nvme_cmd
    cmn  x0, #1
    b.ne 9f
    bl   nvme_bringup
8:  mov  x0, #-1
    b    9f
7:  mov  x0, #1
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

// Read (w0 = 2) or write (w0 = 1) the 4 KiB at x2 from or to LBA x1. x0 = 0, or -1 on any failure.
nvme_io_4k:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  w22, w0
    mov  x23, x2
    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 8f                         // stopped or missing: its DMA page is not touched either
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_DMA_OFF)
    add  x10, x10, x9
    cmp  w22, #1
    b.ne 2f
    mov  x11, #0
1:  ldp  x12, x13, [x23]
    add  x23, x23, #16
    add  x14, x10, x11
    stp  x12, x13, [x14]
    add  x11, x11, #16
    cmp  x11, #4096
    b.lo 1b
2:  bl   nvme_page_io
    cbnz x0, 8f
    cmp  w22, #2
    b.ne 9f
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_DMA_OFF)
    add  x10, x10, x9
    mov  x11, #0
3:  add  x14, x10, x11
    ldp  x12, x13, [x14]
    stp  x12, x13, [x23], #16
    add  x11, x11, #16
    cmp  x11, #4096
    b.lo 3b
    b    9f
8:  mov  x0, #-1
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Everything written so far survives a power cut. x0 = 0, or not. Sent whether or not the controller reports a
// volatile write cache: with none it completes at once.
nvme_flush:
    mov  w0, #0
    mov  x1, #0
    b    nvme_page_io

// x0 = 1 when the page at LBA x0 holds the 4 KiB at x1, 0 when it differs, -1 when it cannot be read
nvme_page_is:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x1
    mov  x1, x0
    mov  w0, #2
    bl   nvme_page_io
    cbnz x0, 8f
    ldr  x10, [x19, #ST_WS_BASE]
    mov32 x9, (WS_NVME_OFF + NVME_DMA_OFF)
    add  x10, x10, x9
    mov  x11, #0
    mov  x14, #0
1:  ldr  x12, [x10, x11]
    ldr  x13, [x22, x11]
    eor  x12, x12, x13
    orr  x14, x14, x12
    add  x11, x11, #8
    cmp  x11, #4096
    b.lo 1b
    cmp  x14, #0
    cset x0, eq
    b    9f
8:  mov  x0, #-1
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// CRC-32 (IEEE) of x1 bytes at x0 -> w0
crc32_ieee:
    mov  w9, #-1
    movz w10, #0x8320
    movk w10, #0xedb8, lsl #16
    add  x1, x0, x1
1:  cmp  x0, x1
    b.hs 3f
    ldrb w11, [x0], #1
    eor  w9, w9, w11
    mov  w12, #8
2:  tst  w9, #1
    lsr  w9, w9, #1
    eor  w11, w9, w10
    csel w9, w11, w9, ne
    subs w12, w12, #1
    b.ne 2b
    b    1b
3:  mvn  w0, w9
    ret

// Is this disk ours? Primary GPT with both checksums right, exactly one partition with our type and identity that
// holds every block we use, and no other partition touching them. Until then nothing is written (ST_NVME_LAYOUT).
// x0 = STR_NONE, STR_BAD_LAYOUT or STR_IO_ERROR. Uses the Stage bank as a buffer.
storage_check_layout:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    ldr  w9, [x19, #ST_NVME_LBA_SHIFT]
    cmp  w9, #9
    b.ne 8f
    staddr x9, ST_NVME_NSZE
    ldr  x26, [x9]
    mov  x9, #NVME_COW_END_LBA
    cmp  x26, x9
    b.lo 8f
    ldr  x22, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x22, x22, x9
    mov  x23, #0
1:  mov  w0, #2                         // LBA 0..39: header at 1, 128 entries at 2..33
    mov  x1, x23
    add  x2, x22, x23, lsl #9
    bl   nvme_io_4k
    cbnz x0, 7f
    add  x23, x23, #8
    cmp  x23, #40
    b.lo 1b

    add  x23, x22, #0x200
    ldr  x9, [x23]
    movz x10, #0x4645                   // "EFI PART"
    movk x10, #0x2049, lsl #16
    movk x10, #0x4150, lsl #32
    movk x10, #0x5452, lsl #48
    cmp  x9, x10
    b.ne 8f
    ldr  x0, [x23, #8]
    ldr  x1, [x23, #24]
    ldr  x2, [x23, #72]
    ldr  x3, [x23, #80]
    invoke gpt_header_ok
    cbz  x0, 8f
    ldr  x9, [x23, #32]                 // backup header
    cmp  x9, x26
    b.hs 8f
    ldr  w24, [x23, #16]
    str  wzr, [x23, #16]
    mov  x0, x23
    ldr  w1, [x23, #12]
    bl   crc32_ieee
    cmp  w0, w24
    b.ne 8f
    add  x0, x22, #0x400
    mov  x1, #16384
    bl   crc32_ieee
    ldr  w9, [x23, #88]
    cmp  w0, w9
    b.ne 8f

    add  x23, x22, #0x400
    mov  w24, #0                        // entry
    mov  w25, #0                        // ours
2:  ldp  x9, x10, [x23]
    orr  x11, x9, x10
    cbz  x11, 5f
    addr x12, cow_part_guids
    ldp  x13, x14, [x12]
    cmp  x9, x13
    ccmp x10, x14, #0, eq
    b.ne 3f
    ldp  x9, x10, [x23, #16]
    ldp  x13, x14, [x12, #16]
    cmp  x9, x13
    ccmp x10, x14, #0, eq
    b.ne 3f
    add  w25, w25, #1
    ldp  x0, x1, [x23, #32]
    mov  x2, x26
    invoke gpt_part_ok
    b    4f
3:  ldp  x0, x1, [x23, #32]
    invoke gpt_part_apart
4:  cbz  x0, 8f
5:  add  x23, x23, #128
    add  w24, w24, #1
    cmp  w24, #128
    b.lo 2b
    cmp  w25, #1
    b.ne 8f
    staddr x9, ST_NVME_LAYOUT
    str  w25, [x9]
    mov  x0, #STR_NONE
    b    9f
7:  mov  x0, #STR_IO_ERROR
    b    9f
8:  mov  x0, #STR_BAD_LAYOUT
9:  ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

.pushsection .rodata.boot,"a"
.balign 8
cow_part_guids:                 // type 0fc63daf-8483-4772-8e79-3d69d8477de4, partition ad4a0002-2027-4a49-8002-000000000002
    .byte 0xaf,0x3d,0xc6,0x0f, 0x83,0x84, 0x72,0x47, 0x8e,0x79, 0x3d,0x69,0xd8,0x47,0x7d,0xe4
    .byte 0x02,0x00,0x4a,0xad, 0x27,0x20, 0x49,0x4a, 0x80,0x02, 0x00,0x00,0x00,0x00,0x00,0x02
.popsection
.balign 4

#ifndef ADAMANT_PROGRAM
// ============================================================================
// Volumes: superblock, digest, structure
// ============================================================================

// Address of the Live, Stage or Scratch bank (two adds: the offsets do not fit one immediate)
.macro cow_bank reg, off
    ldr  \reg, [x19, #ST_WS_BASE]
    add  \reg, \reg, #((\off) / 2)
    add  \reg, \reg, #((\off) / 2)
.endm
.macro live_bank reg
    cow_bank \reg, WS_LIVE_COW_OFF
.endm
.macro stage_bank reg
    cow_bank \reg, WS_STAGE_COW_OFF
.endm

// w0 = 1 when the volume at x0 starts with "ADMNTCOW"
cow_check_magic:
    ldr  x9, [x0]
    addr x10, cow_magic
    ldr  x10, [x10]
    cmp  x9, x10
    cset w0, eq
    ret

// HMAC-SHA-256 over the first 224 bytes of superblock x0 -> 32 bytes at x1
cow_superblock_mac:
    mov  x4, x1
    mov  x2, x0
    mov  x3, #COWH_MAC
    staddr x0, ST_SEAL_KMAC
    mov  x1, #32
    b    crypto_hmac_sha256

// x0 = 1 when the superblock at x0 was written by this instance for bank w1. Nothing in it is used before.
cow_superblock_ok:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    bl   cow_check_magic
    cbz  w0, 9f
    mov  x0, x22
    add  x1, sp, #32
    bl   cow_superblock_mac
    add  x0, sp, #32
    add  x1, x22, #COWH_MAC
    bl   crypto_eq32
    cbz  x0, 9f
    ldr  w9, [x22, #COWH_SCHEMA]
    ldr  w10, [x22, #COWH_BANK]
    cmp  w9, #COW_SCHEMA
    ccmp w10, w23, #0, eq
    cset x0, eq
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// SHA-256 of every byte of volume x0 after its superblock -> 32 bytes at x1
cow_payload_digest:
    mov  x2, x1
    ldr  x9, [x0, #COWH_ARENA]
    mov  x10, #COW_META_SPAN
    add  x1, x9, x10
    add  x0, x0, #COW_HDR_BYTES
    b    crypto_sha256

// Copy volume x1 to x0: superblock, tables, and every extent in use (rounded up to a page)
cow_copy_volume:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  x23, x1
    mov  x0, x1
    bl   cow_max_arena_used     // from the tables: a KV write reaches Live before any superblock says so
    ldr  x9, [x23, #COWH_ARENA]
    cmp  x0, x9
    csel x9, x0, x9, hi
    mov  x10, #COW_ARENA_CAP
    cmp  x9, x10
    csel x9, x9, x10, ls
    mov  x11, #COW_DATA_OFF
    add  x9, x9, x11
    add  x9, x9, #4095
    bic  x9, x9, #4095
    mov  x10, #0
1:  add  x13, x23, x10
    ldp  x11, x12, [x13]
    add  x13, x22, x10
    stp  x11, x12, [x13]
    add  x10, x10, #16
    cmp  x10, x9
    b.lo 1b
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// The one structural check for every volume that is read from disk, and for every volume before it is signed, so
// this instance never signs what its next boot would refuse. x0 = volume, w1 = 1 for a snapshot. x0 = 1 or 0.
// The arena size was checked by cow_header_ok; everything below is relative to it.
cow_check_structure:
    stp  x29, x30, [sp, #-112]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    str  w1, [sp, #80]          // snapshot?
    sub  sp, sp, #1536          // extents {u32 offset, u32 length}: 128 files + 64 values
    mov  x22, x0
    ldr  x24, [x22, #COWH_ARENA]
    mov  w27, #0                // extents

    ldr  x0, [x22, #COWH_META]
    mov  w1, #1
    invoke cow_root_valid
    cbz  x0, 80f
    ldr  x9, [x22, #COWH_META]
    ldr  x10, [x22, #COWH_GEN]
    eor  x10, x9, x10
    tst  x10, #0x7fff
    b.ne 80f
    ubfx x9, x9, #44, #4        // configuration bits that mean nothing
    cbnz x9, 80f
    ldr  w9, [x22, #COWH_FWCAP] // a limit fw_rule_admit would refuse is not taken from the disk either
    cbz  w9, 1f
    sub  w9, w9, #16
    mov  w10, #(65535 - 16)
    cmp  w9, w10
    b.hi 80f
1:

    // --- files
    mov  w25, #0
    mov  w28, #0
    add  x26, x22, #COW_INODE_OFF
1:  ldr  w9, [x26]
    cbz  w9, 14f
    add  w28, w28, #1
    ldr  w10, [x26, #0x18]
    cmp  w10, #124
    b.hi 80f
    add  x11, x26, #0x20
    ldrb w12, [x11]
    cmp  w12, #'/'
    b.ne 80f
    ldrb w12, [x11, x10]
    cbnz w12, 80f
    mov  w12, #0
11: cmp  w12, w10
    b.hs 12f
    ldrb w13, [x11, w12, uxtw]
    cmp  w13, #32
    b.lo 80f
    add  w12, w12, #1
    b    11b
12: ldr  w0, [x26]
    ldr  w1, [x26, #4]
    mov  w2, w10
    mov  w3, #1
    invoke cow_inode_ok
    cbz  x0, 80f
    ldr  w0, [x26, #8]
    ldr  w1, [x26, #0xC]
    add  x9, sp, x27, lsl #3
    stp  w0, w1, [x9]
    add  w27, w27, #1
    mov  x2, #COW_FILE_MAX
    mov  x3, x24
    invoke cow_extent_ok
    cbz  x0, 80f
14: add  x26, x26, #COW_INODE_STRIDE
    add  w25, w25, #1
    cmp  w25, #COW_INODE_MAX
    b.lo 1b
    ldrb w9, [x22, #(COWH_META + 2)]
    cmp  w9, w28
    b.ne 80f

    // --- KV records
    mov  w25, #0
    mov  w28, #0
    add  x26, x22, #COW_KV_OFF & 0xFFF
    add  x26, x26, #COW_KV_OFF & 0xF000
2:  ldr  w9, [x26]
    cbz  w9, 24f
    add  w28, w28, #1
    ldr  w1, [x26, #0x10]
    add  x0, x26, #0x20
    bl   kv_validate_key_chars  // also 1..64 bytes
    cbz  w0, 80f
    ldr  w1, [x26, #0x10]
    orr  w1, w1, #0x10000
    ldr  w0, [x26]
    ldr  w2, [x26, #4]
    ldr  x3, [x22, #COWH_KVRES]
    invoke cow_kv_ok
    cbz  x0, 80f
    ldr  w0, [x26, #8]
    ldr  w1, [x26, #0xC]
    add  x9, sp, x27, lsl #3
    stp  w0, w1, [x9]
    add  w27, w27, #1
    mov  x2, #COW_KV_VAL_MAX
    mov  x3, x24
    invoke cow_extent_ok
    cbz  x0, 80f
24: add  x26, x26, #COW_KV_STRIDE
    add  w25, w25, #1
    cmp  w25, #COW_KV_MAX
    b.lo 2b
    ldrb w9, [x22, #(COWH_META + 3)]
    cmp  w9, w28
    b.ne 80f

    // --- services
    mov  w25, #0
    mov  w28, #0
    add  x26, x22, #COW_SVC_OFF & 0xFFF
    add  x26, x26, #COW_SVC_OFF & 0xF000
3:  ldr  w9, [x26]
    cbz  w9, 34f
    add  w28, w28, #1
    ldr  w2, [x26, #0x14]       // route length
    ldr  w3, [x26, #0x18]       // key length
    orr  w9, w2, w3
    cmp  w9, #63                // both below 64
    b.hi 80f
    add  x10, x26, #0x20
    ldrb w11, [x10, x2]
    add  x12, x26, #0x60
    ldrb w12, [x12, x3]
    orr  w11, w11, w12
    cmp  w11, #0
    cset w13, eq
    lsl  w13, w13, #17
    ldr  w11, [x10]
    movz w12, #0x612f           // "/api"
    movk w12, #0x6970, lsl #16
    ldrb w14, [x10, #4]
    cmp  w11, w12
    mov  w12, #'/'
    ccmp w14, w12, #0, eq
    cset w11, eq
    orr  w2, w2, w11, lsl #16
    orr  w2, w2, w13
    ldr  w9, [x26, #SVC_FLAGS]
    orr  x3, x3, x9, lsl #32
    ldr  w0, [x26]
    ldr  w1, [x26, #4]
    invoke cow_svc_ok
    cbz  x0, 80f
34: add  x26, x26, #COW_SVC_STRIDE
    add  w25, w25, #1
    cmp  w25, #COW_SVC_MAX
    b.lo 3b
    ldr  w9, [x22, #COWH_SVC]
    cmp  w9, w28
    b.ne 80f

    // --- no two extents share a byte
    mov  w25, #0
4:  cmp  w25, w27
    b.hs 5f
    add  w28, w25, #1
41: cmp  w28, w27
    b.hs 42f
    add  x9, sp, x25, lsl #3
    ldp  w0, w1, [x9]
    add  x9, sp, x28, lsl #3
    ldp  w2, w3, [x9]
    invoke cow_extents_apart
    cbz  x0, 80f
    add  w28, w28, #1
    b    41b
42: add  w25, w25, #1
    b    4b

5:  ldr  w9, [sp, #(1536 + 80)]
    cbz  w9, 6f
    // --- a snapshot carries no audit records, certificates, registry or credentials
    add  x9, x22, #COW_AUDIT_OFF & 0xFFF
    add  x9, x9, #COW_AUDIT_OFF & 0xF000
    mov  x10, #0
    mov  x11, #0
51: ldr  x12, [x9, x10]
    orr  x11, x11, x12
    add  x10, x10, #8
    cmp  x10, #(COW_DATA_OFF - COW_AUDIT_OFF)
    b.lo 51b
    cbnz x11, 80f
    ldr  w9, [x22, #COWH_AUDCNT]
    cbnz w9, 80f
    b    70f

6:  // --- audit ring: every record where its number belongs, and the chain ends at the head
    mov  x0, x22
    ldr  w1, [x22, #COWH_AUDCNT]
    add  x2, x22, #COWH_AUDHEAD
    bl   audit_chain_ok
    cbz  x0, 80f

    // --- certificate list
    add  x26, x22, #COW_TLS_OFF & 0xFFF
    add  x26, x26, #COW_TLS_OFF & 0xF000
    ldr  w9, [x26]
    cbz  w9, 64f
    cmp  w9, #1
    b.ne 80f
    ldr  w9, [x26, #4]
    cmp  w9, #1
    b.hi 80f
    mov  w0, #1
    ldr  w1, [x26, #0xC]
    ldr  w2, [x26, #8]
    invoke tls13_cert_chain_admit
    cmp  w0, #200
    b.ne 80f
    ldr  w10, [x26, #0xC]
    ldr  w11, [x26, #8]
    add  x12, x26, #0x10
    mov  w13, #0                // position
61: add  w14, w13, #5           // u24 length, certificate, u16 extensions
    cmp  w14, w10
    b.hi 80f
    add  x15, x12, x13
    ldrb w16, [x15]
    ldrb w17, [x15, #1]
    orr  w16, w17, w16, lsl #8
    ldrb w17, [x15, #2]
    orr  w16, w17, w16, lsl #8
    add  w13, w14, w16
    subs w11, w11, #1
    b.eq 62f
    cmp  w13, w10
    b.ls 61b
    b    80f
62: cmp  w13, w10
    b.ne 80f

64: // --- sealed credentials are present (cow_unseal opens them)
    add  x26, x22, #COW_SEAL_OFF & 0xFFF
    add  x26, x26, #COW_SEAL_OFF & 0xF000
    ldp  w9, w10, [x26]
    cmp  w9, #1
    mov  w11, #COW_SEAL_PLAIN
    ccmp w10, w11, #0, eq
    b.ne 80f
70: mov  x0, #1
    b    90f
80: mov  x0, #0
90: add  sp, sp, #1536
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret

// Read bank w2 at LBA x0 into x1 and decide whether it can be used: authentic superblock for this bank, payload
// matching its digest, sound structure. The caller checks freshness (the rollback floor, or the registry).
// x0 = STR_NONE, a STR_* reason, or 7 = holds no volume of its own (blank, or the factory volume, byte for byte)
// x1 = 1 when the superblock was authentic
cow_read_bank:
    stp  x29, x30, [sp, #-112]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    // [sp + 64 .. 95]: computed digest
    mov  x22, x0
    mov  x23, x1
    mov  w24, w2
    mov  w25, #0                // authentic
    mov  w0, #2
    mov  x1, x22
    mov  x2, x23
    bl   nvme_io_4k
    cbnz x0, 6f
    ldr  x9, [x23]
    cbz  x9, 7f
    mov  x0, x23
    bl   cow_check_magic
    cbz  w0, 1f
    ldr  w9, [x23, #COWH_SCHEMA]
    ldr  w10, [x23, #COWH_BANK]
    cmp  w9, #COW_SCHEMA
    ccmp w10, #COW_BANK_FACTORY, #0, eq
    b.eq 20f

    mov  x0, x23
    mov  w1, w24
    bl   cow_superblock_ok
    cbz  x0, 1f
    mov  w25, #1
    ldr  w0, [x23, #COWH_SCHEMA]
    ldr  w1, [x23, #COWH_BANK]
    mov  w2, w24
    ldr  x3, [x23, #COWH_ARENA]
    invoke cow_header_ok
    cbz  x0, 4f

    ldr  x26, [x23, #COWH_ARENA]
    mov32 x9, (COW_DATA_OFF + 4095)
    add  x26, x26, x9
    bic  x26, x26, #4095
    mov  x27, #4096
2:  cmp  x27, x26
    b.hs 3f
    mov  w0, #2
    add  x1, x22, x27, lsr #9
    add  x2, x23, x27
    bl   nvme_io_4k
    cbnz x0, 6f
    add  x27, x27, #4096
    b    2b
3:  mov  x0, x23
    add  x1, sp, #64
    bl   cow_payload_digest
    add  x0, sp, #64
    add  x1, x23, #COWH_DIGEST
    bl   crypto_eq32
    cbz  x0, 5f
    mov  x0, x23
    cmp  w24, #COW_BANK_SNAP0
    cset w1, hs
    bl   cow_check_structure
    cbz  x0, 4f
    mov  x0, #STR_NONE
    b    9f

20: // Bank 0 is not signed: it counts only as the very volume this image carries, and then says nothing new
    addr x26, default_cow_begin
    addr x27, default_cow_end
    sub  x27, x27, x26
    mov  x25, #0
21: add  x0, x22, x25, lsr #9
    add  x1, x26, x25
    bl   nvme_page_is
    cmn  x0, #1
    b.eq 22f
    cbz  x0, 23f
    add  x25, x25, #4096
    cmp  x25, x27
    b.lo 21b
    mov  w25, #0
    b    7f
22: mov  w25, #0
    b    6f
23: mov  w25, #0
1:  mov  x0, #STR_BAD_MAC
    b    9f
4:  mov  x0, #STR_BAD_STRUCTURE
    b    9f
5:  mov  x0, #STR_BAD_DIGEST
    b    9f
6:  mov  x0, #STR_IO_ERROR
    b    9f
7:  mov  x0, #7
9:  mov  w1, w25
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret

// Write volume x1 to the bank at LBA x0 so that a power cut at any point leaves either no volume there or all of
// it: the superblock goes last, after the payload is durable and has been read back. x0 = 0, or -1.
nvme_write_volume:
    stp  x29, x30, [sp, #-320]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // [sp + 64 .. 319]: the superblock while the bank must not have one
    mov  x22, x0
    mov  x23, x1
    mov  w26, #0                // 1 once a superblock may be on the disk
    ldr  w9, [x19, #ST_NVME_READY]
    cbnz w9, 0f
    bl   nvme_bringup           // stopped by an earlier failure: every volume write asks once whether it works again
0:
    ldr  x24, [x23, #COWH_ARENA]
    mov  x9, #COW_DATA_OFF
    add  x24, x24, x9
    add  x25, x24, #4095
    bic  x25, x25, #4095
    add  x0, x23, x24           // the rest of the last page is not part of the volume
    sub  x1, x25, x24
    bl   mem_zero_bytes
    add  x0, sp, #64
    mov  x1, x23
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes
    mov  x0, x23
    mov  x1, #COW_HDR_BYTES
    bl   mem_zero_bytes

    mov  x24, #0
1:  mov  w0, #1
    add  x1, x22, x24, lsr #9
    add  x2, x23, x24
    bl   nvme_io_4k
    cbnz x0, 7f
    add  x24, x24, #4096
    cmp  x24, x25
    b.lo 1b
    bl   nvme_flush
    cbnz x0, 7f
    mov  x24, #0
2:  add  x0, x22, x24, lsr #9
    add  x1, x23, x24
    bl   nvme_page_is
    cmp  x0, #1
    b.ne 7f
    add  x24, x24, #4096
    cmp  x24, x25
    b.lo 2b

    mov  x0, x23
    add  x1, sp, #64
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes
    mov  w26, #1
    mov  w0, #1
    mov  x1, x22
    mov  x2, x23
    bl   nvme_io_4k
    cbnz x0, 7f
    bl   nvme_flush
    cbnz x0, 7f
    mov  x0, x22
    mov  x1, x23
    bl   nvme_page_is
    cmp  x0, #1
    b.ne 7f
    mov  x0, #0
    b    9f

7:  cbz  w26, 8f                // failed after the superblock was sent: take it back if the device still can
    mov  x0, x23
    mov  x1, #COW_HDR_BYTES
    bl   mem_zero_bytes
    mov  w0, #1
    mov  x1, x22
    mov  x2, x23
    bl   nvme_io_4k
    bl   nvme_flush
8:  mov  x0, x23
    add  x1, sp, #64
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes
    mov  x0, #-1
9:  ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #320
    ret

// ============================================================================
// Sealed credentials: owner verifier and TLS key, only ever inside this block
// ============================================================================

// One-use key and associated data of the sealed block in volume x0 (its salt is in place).
// Writes the key to x1 (32 bytes) and {bank, schema, generation} to x2 (16 bytes); w3 = bank, x4 = generation.
cow_seal_params:
    stp  x29, x30, [sp, #-96]!
    str  x1, [sp, #16]
    mov  w9, #COW_SCHEMA
    stp  w3, w9, [x2]
    str  x4, [x2, #8]
    addr x9, seal_secrets_label
    ldp  x10, x11, [x9]
    stp  x10, x11, [sp, #32]
    add  x9, x0, #COW_SEAL_OFF & 0xFFF
    add  x9, x9, #COW_SEAL_OFF & 0xF000
    ldp  x10, x11, [x9, #0x10]
    stp  x10, x11, [sp, #48]
    ldp  x10, x11, [x9, #0x20]
    stp  x10, x11, [sp, #64]
    ldp  x10, x11, [x2]
    stp  x10, x11, [sp, #80]
    staddr x0, ST_SEAL_KENC
    mov  x1, #32
    add  x2, sp, #32
    mov  x3, #64
    ldr  x4, [sp, #16]
    bl   crypto_hmac_sha256
    ldp  x29, x30, [sp], #96
    ret

// Seal the current credentials into volume x0 for bank w1 and generation x2.
cow_seal:
    stp  x29, x30, [sp, #-256]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    // [sp + 48] aad, [sp + 64] key, [sp + 96] nonce, [sp + 112 .. 239] plaintext
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    add  x0, sp, #48
    mov  x1, #208
    bl   mem_zero_bytes
    mov  w9, #1
    str  w9, [sp, #112]
    staddr x10, ST_AUTH_MODE
    ldr  w9, [x10]
    cmp  w9, #3                 // a one-time bootstrap credential is not persisted
    b.ne 1f
    str  w9, [sp, #116]
    staddr x10, ST_ROOT_VERIFIER
    ldp  x11, x12, [x10]
    stp  x11, x12, [sp, #128]
    ldp  x11, x12, [x10, #16]
    stp  x11, x12, [sp, #144]
1:  staddr x10, ST_TLS_P256_PRIV
    ldp  x11, x12, [x10]
    stp  x11, x12, [sp, #160]
    ldp  x11, x12, [x10, #16]
    stp  x11, x12, [sp, #176]

2:  add  x9, x22, #COW_SEAL_OFF & 0xFFF
    add  x9, x9, #COW_SEAL_OFF & 0xF000
    mov  w10, #1
    mov  w11, #COW_SEAL_PLAIN
    stp  w10, w11, [x9]
    str  xzr, [x9, #8]
    add  x0, x9, #0x10
    mov  x1, #32
    bl   crypto_random
    mov  x0, x22
    add  x1, sp, #64
    add  x2, sp, #48
    mov  w3, w23
    mov  x4, x24
    bl   cow_seal_params
    add  x0, sp, #64
    add  x1, sp, #96            // zero nonce: the key is used once
    add  x2, sp, #48
    mov  x3, #16
    add  x4, sp, #112
    mov  x5, #COW_SEAL_PLAIN
    add  x6, x22, #COW_SEAL_OFF & 0xFFF
    add  x6, x6, #COW_SEAL_OFF & 0xF000
    add  x6, x6, #0x30
    bl   crypto_aead_seal
    mov  w23, #1
3:  add  x0, sp, #48
    mov  x1, #208
    bl   mem_zero_bytes
    mov  w0, w23
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #256
    ret

// Seal the credentials that the verified volume x0 already holds, not those in force, once more: for bank w1 and
// generation x2, before its superblock says so. x0 = 1, or 0 when they do not open. Shares the frame and the end of cow_seal.
cow_reseal:
    stp  x29, x30, [sp, #-256]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    add  x0, sp, #48
    mov  x1, #208
    bl   mem_zero_bytes
    mov  x0, x22
    add  x1, sp, #64
    add  x2, sp, #48
    ldr  w3, [x22, #COWH_BANK]
    ldr  x4, [x22, #COWH_GEN]
    bl   cow_seal_params
    add  x0, sp, #64
    add  x1, sp, #96
    add  x2, sp, #48
    mov  x3, #16
    add  x4, x22, #COW_SEAL_OFF & 0xFFF
    add  x4, x4, #COW_SEAL_OFF & 0xF000
    add  x4, x4, #0x30
    mov  x5, #(COW_SEAL_PLAIN + 16)
    add  x6, sp, #112
    bl   crypto_aead_open
    cbnz x0, 2b
    mov  w23, #0
    b    3b

// Open the sealed credentials of the verified volume x0 and put them in force. x0 = 1, or 0 and nothing changed.
cow_unseal:
    stp  x29, x30, [sp, #-256]!
    str  x22, [sp, #16]
    mov  x22, x0
    add  x0, sp, #48
    mov  x1, #208
    bl   mem_zero_bytes
    mov  x0, x22
    add  x1, sp, #64
    add  x2, sp, #48
    ldr  w3, [x22, #COWH_BANK]
    ldr  x4, [x22, #COWH_GEN]
    bl   cow_seal_params
    add  x0, sp, #64
    add  x1, sp, #96
    add  x2, sp, #48
    mov  x3, #16
    add  x4, x22, #COW_SEAL_OFF & 0xFFF
    add  x4, x4, #COW_SEAL_OFF & 0xF000
    add  x4, x4, #0x30
    mov  x5, #(COW_SEAL_PLAIN + 16)
    add  x6, sp, #112
    bl   crypto_aead_open
    cbz  x0, 8f
    ldr  w9, [sp, #112]
    cmp  w9, #1
    b.ne 8f
    ldp  x9, x10, [sp, #160]
    ldp  x11, x12, [sp, #176]
    orr  x13, x9, x10
    orr  x14, x11, x12
    orr  x13, x13, x14
    cbz  x13, 8f
    ldr  w13, [sp, #116]
    cbz  w13, 1f
    cmp  w13, #3
    b.ne 8f
1:  staddr x14, ST_AUTH_MODE
    str  w13, [x14]
    bfi  x21, x13, #20, #4
    staddr x14, ST_ROOT_VERIFIER
    ldp  x15, x16, [sp, #128]
    stp  x15, x16, [x14]
    ldp  x15, x16, [sp, #144]
    stp  x15, x16, [x14, #16]
    staddr x14, ST_TLS_P256_PRIV
    stp  x9, x10, [x14]
    stp  x11, x12, [x14, #16]
    mov  x0, x14
    staddr x1, ST_TLS_P256_PUB
    bl   crypto_p256_pubkey
    bl   crypto_p256_build_selfsigned_cert
    mov  x22, #1
    b    9f
8:  mov  x22, #0
9:  add  x0, sp, #48
    mov  x1, #208
    bl   mem_zero_bytes
    mov  x0, x22
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #256
    ret

// ============================================================================
// Boot
// ============================================================================

// Take over the state that the verified volume x0 (factory or ring) records in its superblock.
cow_restore_runtime_state:
    ldr  x9, [x0, #COWH_META]
    ubfx x10, x9, #0, #15
    bfi  x21, x10, #32, #16
    ubfx x10, x9, #16, #8       // files
    bfi  x21, x10, #48, #8
    ubfx x10, x9, #24, #8
    str  w10, [x19, #ST_KV_COUNT]
    ubfx x10, x9, #32, #8
    str  w10, [x19, #ST_SNAP_MASK]
    ubfx x10, x9, #40, #1       // csp_strict
    bfi  x21, x10, #57, #1
    ubfx x10, x9, #41, #2       // cache_mode
    bfi  x21, x10, #58, #2
    ubfx x10, x9, #43, #1       // firewall switched off
    eor  x10, x10, #1
    bfi  x21, x10, #60, #1
    ldr  w10, [x0, #COWH_FWCAP]
    mov  w11, #FW_SYN_CAP_DEFAULT
    cmp  w10, #0
    csel w10, w11, w10, eq
    str  w10, [x19, #ST_FW_SYN_CAP]
    str  w10, [x19, #ST_FW_SYN_TOKENS]
    ldr  w10, [x0, #COWH_SVC]
    str  w10, [x19, #ST_SVC_COUNT]
    ldr  w10, [x0, #COWH_AUDCNT]
    str  w10, [x19, #ST_AUDIT_COUNT]
    ldr  w10, [x0, #COWH_FWIP]
    str  w10, [x19, #ST_FW_DENY_IP]
    ldr  w10, [x0, #COWH_FWMASK]
    str  w10, [x19, #ST_FW_DENY_MASK]
    ldp  x10, x11, [x0, #COWH_SLOTA]
    cbz  x10, 1f
    str  x10, [x19, #ST_AB_SLOT_A_META]
1:  cbz  x11, 2f
    str  x11, [x19, #ST_AB_SLOT_B_META]
2:  staddr x12, ST_NVME_PRIV
    ldp  x10, x11, [x0, #COWH_AUDHEAD]
    stp  x10, x11, [x12, #(ST_AUDIT_HEAD - ST_NVME_PRIV)]
    str  x10, [x19, #ST_AUDIT_CHAIN]
    ldp  x10, x11, [x0, #(COWH_AUDHEAD + 16)]
    stp  x10, x11, [x12, #(ST_AUDIT_HEAD - ST_NVME_PRIV + 16)]
    ldr  x10, [x0, #COWH_KVRES]
    str  x10, [x12, #(ST_KV_FLOOR - ST_NVME_PRIV)]
    str  x10, [x12, #(ST_KV_RESERVED - ST_NVME_PRIV)]
    staddr x12, ST_COW_GEN64
    ldr  x10, [x0, #COWH_GEN]
    str  x10, [x12]
    ret

// Install the certificate list of the verified ring volume x0, if it has one (checked by cow_check_structure).
cow_restore_certificates:
    add  x15, x0, #COW_TLS_OFF & 0xFFF
    add  x15, x15, #COW_TLS_OFF & 0xF000
    ldr  w10, [x15]
    cbz  w10, 9f
    str  w10, [x19, #ST_TLS_CERT_CUSTOM]
    ldr  w10, [x15, #4]
    str  w10, [x19, #ST_TLS_CERT_ALG]
    ldr  w10, [x15, #8]
    str  w10, [x19, #ST_TLS_CERT_COUNT]
    ldr  w2, [x15, #0xC]
    str  w2, [x19, #ST_TLS_CERT_LIST_LEN]
    add  x0, x19, #ST_TLS_CERT_LIST
    add  x1, x15, #0x10
    b    mem_copy_bytes
9:  ret

// Volumes of format 1 hold the owner verifier, the instance id and the TLS key in the clear. A new instance has no
// use for them, so those bytes are cleared in all ten banks; the files and records stay where an operator can still
// recover them. x0 = 1, or 0 on an I/O error. Uses the Stage bank as a buffer.
storage_scrub_v1:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    stage_bank x22
    mov  w23, #0
    mov  w24, #0
1:  mov  w0, #2
    mov  x1, #NVME_RING_A_LBA
    cbz  w23, 2f
    mov  x1, #NVME_RING_B_LBA
    cmp  w23, #1
    b.eq 2f
    mov  x1, #NVME_SNAP0_LBA
    sub  w9, w23, #2
    add  x1, x1, x9, lsl #14
2:  str  x1, [sp, #40]
    mov  x2, x22
    bl   nvme_io_4k
    cbnz x0, 8f
    ldr  x9, [x22]
    addr x10, cow_magic
    ldp  x10, x11, [x10]        // "ADMNTCOW" (WebAssembly port), "ADMNCTOW" (this kernel's old spelling)
    cmp  x9, x11
    b.eq 3f
    cmp  x9, x10
    b.ne 4f
    ldr  w9, [x22, #COWH_SCHEMA]
    cmp  w9, #COW_SCHEMA
    b.eq 4f                     // format 2 has no secret outside the sealed block
3:  add  x0, x22, #0x18
    mov  x1, #0x40
    bl   mem_zero_bytes
    add  x0, x22, #0xA0
    mov  x1, #0x60
    bl   mem_zero_bytes
    mov  w0, #1
    ldr  x1, [sp, #40]
    mov  x2, x22
    bl   nvme_io_4k
    cbnz x0, 8f
    mov  w24, #1
4:  add  w23, w23, #1
    cmp  w23, #10
    b.lo 1b
    mov  x0, #1
    cbz  w24, 9f
    bl   nvme_flush
    cmp  x0, #0
    cset x0, eq
    b    9f
8:  mov  x0, #0
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Decide what this boot runs from, and restore it. Nothing from the disk is used before it has been authenticated,
// matched against its digest, checked structurally and found fresh. Sets ST_STORAGE_MODE and ST_STORAGE_REASON.
storage_boot_recover:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  wzr, [sp, #64]         // 1 = second look

    mov  w9, #FW_SYN_CAP_DEFAULT
    str  w9, [x19, #ST_FW_SYN_TOKENS]
    str  w9, [x19, #ST_FW_SYN_CAP]
    movz x9, #0x0001            // slot A: version 1, healthy, signed
    movk x9, #0x0030, lsl #16
    str  x9,  [x19, #ST_AB_SLOT_A_META]
    str  xzr, [x19, #ST_AB_SLOT_B_META]
    str  wzr, [x19, #ST_NVME_ACTIVE_RING]

    // The factory volume linked into the image is what runs unless a ring proves better.
    live_bank x22
    mov  x0, x22
    addr x1, default_cow_begin
    bl   cow_copy_volume
    mov  x0, x22
    bl   cow_restore_runtime_state

10: staddr x9, ST_NVME_STATE
    ldr  w1, [x9]
    cmp  w1, #2
    mov  w10, #1
    csel w10, w1, w10, ls       // 3 (did not stop) is as unusable as 1
    mov  w1, w10
    ldr  w0, [x19, #ST_SEAL_MODE]
    staddr x9, ST_SEAL_FLOOR
    ldr  x2, [x9]
    invoke cow_boot_plan
    cbz  x0, 60f                // memory only
    lsr  w27, w0, #8
    cbnz w27, 50f               // refused
    mov  w23, w0
    bl   storage_check_layout
    mov  w27, w0
    cbnz w27, 50f
    cmp  w23, #1
    b.eq 40f

    // --- both rings, each checked completely
    mov  x0, #NVME_RING_A_LBA
    cow_bank x1, WS_SCRATCH_COW_OFF
    mov  w2, #COW_BANK_RING_A
    bl   cow_read_bank
    mov  w23, w0
    mov  w24, w1
    mov  x0, #NVME_RING_B_LBA
    stage_bank x1
    mov  w2, #COW_BANK_RING_B
    bl   cow_read_bank
    mov  w25, w0
    orr  w24, w24, w1           // an authentic superblock was seen

    cbnz w23, 1f
    cow_bank x0, WS_SCRATCH_COW_OFF
    bl   storage_is_fresh
    cbnz x0, 1f
    mov  w23, #STR_ROLLBACK
1:  cbnz w25, 2f
    stage_bank x0
    bl   storage_is_fresh
    cbnz x0, 2f
    mov  w25, #STR_ROLLBACK
2:  cow_bank x10, WS_SCRATCH_COW_OFF
    ldr  x0, [x10, #COWH_GEN]
    stage_bank x10
    ldr  x2, [x10, #COWH_GEN]
    cmp  w23, #0
    cset w1, eq
    cmp  w25, #0
    cset w3, eq
    invoke cow_pick_ring
    cbz  x0, 30f
    mov  w26, w0
    ldr  x1, [x19, #ST_WS_BASE]
    mov  x9, #WS_SCRATCH_COW_OFF
    mov  x10, #WS_STAGE_COW_OFF
    cmp  w26, #1
    csel x9, x9, x10, eq
    add  x1, x1, x9
    mov  x0, x22
    bl   cow_copy_volume
    mov  x0, x22
    bl   cow_unseal
    mov  w27, #STR_BAD_MAC
    cbz  x0, 45f
    mov  x0, x22
    bl   cow_restore_runtime_state
    mov  x0, x22
    bl   cow_restore_certificates
    str  w26, [x19, #ST_NVME_ACTIVE_RING]
    mov  x0, x22
    bl   storage_raise_floor
    b    41f

30: // No usable ring. With a floor of 0 and no superblock of ours, this instance has not completed a commit yet.
    staddr x9, ST_SEAL_FLOOR
    ldr  x9, [x9]
    cbnz x9, 31f
    cbnz w24, 31f
    cmp  w23, #STR_IO_ERROR
    b.eq 31f
    cmp  w25, #STR_IO_ERROR
    b.ne 40f
31: mov  w0, w23
    mov  w1, w25
    invoke cow_reason_pick
    mov  w27, w0
    b    50f

40: // --- a new instance: whatever the rings hold is not ours
    bl   storage_scrub_v1
    mov  w27, #STR_IO_ERROR
    cbz  x0, 50f
41: mov  w9, #1
    str  w9, [x19, #ST_STORAGE_MODE]
    b    60f

45: mov  x0, x22                // Live already held the ring: back to the factory volume
    addr x1, default_cow_begin
    bl   cow_copy_volume
50: ldr  w9, [x19, #ST_NVME_READY]
    ldr  w10, [sp, #64]
    cmp  w27, #STR_IO_ERROR     // a command that failed says nothing about the volume: if the disk works, look once more
    ccmp w9, #1, #0, eq
    ccmp w10, #0, #0, eq
    b.ne 51f
    mov  w9, #1
    str  w9, [sp, #64]
    b    10b
51: mov  w9, #2
    str  w9, [x19, #ST_STORAGE_MODE]
    str  w27, [x19, #ST_STORAGE_REASON]

60: stage_bank x0
    mov  x1, x22
    bl   cow_copy_volume
    bl   drafts_init

    // Signed A/B slot choice, and confirmation of the slot that got this far
    ldr  x0, [x19, #ST_AB_SLOT_A_META]
    ldr  x1, [x19, #ST_AB_SLOT_B_META]
    invoke ab_select_slot
    cbnz x0, 81f
    mov  x0, #1
81: bfi  x21, x0, #24, #4       // active_slot in bits [24:28]
    cmp  x0, #2
    b.eq 82f
    ldr  x0, [x19, #ST_AB_SLOT_A_META]
    mov  x1, #1
    invoke ab_slot_step
    str  x0, [x19, #ST_AB_SLOT_A_META]
    b    9f
82: ldr  x0, [x19, #ST_AB_SLOT_B_META]
    mov  x1, #1
    invoke ab_slot_step
    str  x0, [x19, #ST_AB_SLOT_B_META]
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// ============================================================================
// Commit
// ============================================================================

// Write the superblock of volume x0: counts and arena size from its tables, everything else from the running
// state; digest and MAC last. w1 = bank, x2 = generation. A snapshot (bank 0x10..) records no audit state.
// Returns x0 = 1 when the volume is one this instance would accept again, 0 = do not write it.
cow_finish_volume:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2

    mov  w25, #0                // files
    add  x9, x22, #COW_INODE_OFF
    mov  w10, #COW_INODE_MAX
1:  ldr  w11, [x9], #COW_INODE_STRIDE
    cmp  w11, #0
    cinc w25, w25, ne
    subs w10, w10, #1
    b.ne 1b
    mov  w26, #0                // KV records
    mov  x9, #COW_KV_OFF
    add  x9, x22, x9
    mov  w10, #COW_KV_MAX
2:  ldr  w11, [x9]
    add  x9, x9, #COW_KV_STRIDE
    cmp  w11, #0
    cinc w26, w26, ne
    subs w10, w10, #1
    b.ne 2b
    mov  w27, #0                // services
    mov  x9, #COW_SVC_OFF
    add  x9, x22, x9
    mov  w10, #COW_SVC_MAX
3:  ldr  w11, [x9]
    add  x9, x9, #COW_SVC_STRIDE
    cmp  w11, #0
    cinc w27, w27, ne
    subs w10, w10, #1
    b.ne 3b

    mov  x0, x22
    mov  x1, #COW_HDR_BYTES
    bl   mem_zero_bytes
    mov  x0, x22
    bl   cow_max_arena_used
    add  x9, x0, #511
    bic  x9, x9, #511
    mov  x10, #COW_ARENA_CAP
    cmp  x9, x10
    b.hi 8f
    str  x9, [x22, #COWH_ARENA]
    sub  x1, x9, x0
    mov  x10, #COW_DATA_OFF
    add  x10, x22, x10
    add  x0, x10, x0
    bl   mem_zero_bytes         // the rounding is part of the signed payload

    addr x9, cow_magic
    ldr  x9, [x9]
    str  x9, [x22]
    str  x24, [x22, #COWH_GEN]
    mov  w9, #COW_SCHEMA
    stp  w9, w23, [x22, #COWH_SCHEMA]
    str  w27, [x22, #COWH_SVC]
    staddr x12, ST_NVME_PRIV
    ldr  x0, [x12, #(ST_KV_ISSUED - ST_NVME_PRIV)]
    ldr  x1, [x12, #(ST_KV_RESERVED - ST_NVME_PRIV)]
    invoke kv_reserve
    str  x0, [x22, #COWH_KVRES]
    staddr x12, ST_IMAGE_SHA256
    ldp  x10, x11, [x12]
    stp  x10, x11, [x22, #COWH_IMAGE]
    ldp  x10, x11, [x12, #16]
    stp  x10, x11, [x22, #(COWH_IMAGE + 16)]
    ldr  w10, [x19, #ST_FW_DENY_IP]
    str  w10, [x22, #COWH_FWIP]
    ldr  w10, [x19, #ST_FW_DENY_MASK]
    str  w10, [x22, #COWH_FWMASK]
    ldr  w10, [x19, #ST_FW_SYN_CAP]
    cmp  w10, #FW_SYN_CAP_DEFAULT
    csel w10, wzr, w10, eq
    str  w10, [x22, #COWH_FWCAP]
    ldr  x10, [x19, #ST_AB_SLOT_A_META]
    ldr  x11, [x19, #ST_AB_SLOT_B_META]
    stp  x10, x11, [x22, #COWH_SLOTA]
    cmp  w23, #COW_BANK_SNAP0
    b.hs 4f
    ldr  w10, [x19, #ST_AUDIT_COUNT]
    str  w10, [x22, #COWH_AUDCNT]
    staddr x12, ST_AUDIT_HEAD
    ldp  x10, x11, [x12]
    stp  x10, x11, [x22, #COWH_AUDHEAD]
    ldp  x10, x11, [x12, #16]
    stp  x10, x11, [x22, #(COWH_AUDHEAD + 16)]

4:  mov  x0, x24
    orr  w1, w25, w26, lsl #8
    ldr  w2, [x19, #ST_SNAP_MASK]
    ubfx x9, x21, #57, #1       // csp_strict
    ubfx x10, x21, #58, #2      // cache_mode
    ubfx x11, x21, #60, #1      // fw_enabled, stored as "switched off"
    eor  w11, w11, #1
    mov  w3, #1                 // valid
    orr  w3, w3, w9, lsl #1
    orr  w3, w3, w10, lsl #2
    orr  w3, w3, w11, lsl #4
    invoke cow_root_pack
    str  x0, [x22, #COWH_META]

    mov  x0, x22
    cmp  w23, #COW_BANK_SNAP0
    cset w1, hs
    bl   cow_check_structure
    cbz  x0, 9f
    mov  x0, x22
    add  x1, x22, #COWH_DIGEST
    bl   cow_payload_digest
    mov  x0, x22
    add  x1, x22, #COWH_MAC
    bl   cow_superblock_mac
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// Fill the instance area of volume x0 for bank w1 and generation x2: certificates in force, audit base and
// snapshot registry of the Live bank, and the sealed credentials.
cow_fill_instance:
    stp  x29, x30, [sp, #-336]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    // [sp + 48 .. 335]: audit base (32) and registry (256), which x0 may be the only copy of
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    live_bank x1
    mov  x9, #COW_AUDBASE_OFF
    add  x1, x1, x9
    add  x0, sp, #48
    mov  x2, #32
    bl   mem_copy_bytes
    live_bank x1
    mov  x9, #COW_SNAPREG_OFF
    add  x1, x1, x9
    add  x0, sp, #80
    mov  x2, #256
    bl   mem_copy_bytes

    mov  x9, #COW_TLS_OFF
    add  x0, x22, x9
    mov  x1, #(COW_DATA_OFF - COW_TLS_OFF)
    bl   mem_zero_bytes
    mov  x9, #COW_AUDBASE_OFF
    add  x0, x22, x9
    add  x1, sp, #48
    mov  x2, #32
    bl   mem_copy_bytes
    mov  x9, #COW_SNAPREG_OFF
    add  x0, x22, x9
    add  x1, sp, #80
    mov  x2, #256
    bl   mem_copy_bytes

    ldr  w9, [x19, #ST_TLS_CERT_CUSTOM]
    cbz  w9, 1f
    mov  x12, #COW_TLS_OFF
    add  x12, x22, x12
    mov  w9, #1
    ldr  w10, [x19, #ST_TLS_CERT_ALG]
    stp  w9, w10, [x12]
    ldr  w9, [x19, #ST_TLS_CERT_COUNT]
    ldr  w10, [x19, #ST_TLS_CERT_LIST_LEN]
    stp  w9, w10, [x12, #8]
    mov  w2, #COW_TLS_MAX_LIST
    cmp  w10, w2
    csel w2, w10, w2, lo
    add  x0, x12, #0x10
    add  x1, x19, #ST_TLS_CERT_LIST
    bl   mem_copy_bytes
1:  mov  x0, x22
    mov  w1, w23
    mov  x2, x24
    bl   cow_seal
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #336
    ret

// Commit the staged volume. x0 = 1: it is the running volume, and durable when ST_STORAGE_MODE is 1 (0 = this
// machine has nowhere to keep it). x0 = 0: the running volume, the disk's current volume and the counters are what
// they were; the staged changes are still staged.
storage_commit_staged:
    stage_bank x0

// The same for volume x0: Stage, or a snapshot prepared by cow_snapshot_restore. Never Live, which holds changes that
// nobody has committed.
storage_commit_bank:
    stp  x29, x30, [sp, #-352]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    // [sp + 80 .. 335]: the volume's superblock, put back when nothing was committed
    mov  x22, x0
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cmp  w9, #2
    b.eq 88f
    staddr x9, ST_COW_GEN64
    ldr  x0, [x9]
    invoke cow_gen_next
    cbz  x0, 88f
    mov  x24, x0
    add  x0, sp, #80
    mov  x1, x22
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes

    ldr  w0, [x19, #ST_NVME_ACTIVE_RING]
    invoke cow_target_ring
    mov  w23, w0                // bank 1 or 2
    mov  x9, #NVME_RING_A_LBA
    mov  x10, #NVME_RING_B_LBA
    cmp  w23, #COW_BANK_RING_A
    csel x26, x9, x10, eq
    mov  x0, x22
    mov  w1, w23
    mov  x2, x24
    bl   cow_fill_instance
    mov  x0, x22
    mov  w1, w23
    mov  x2, x24
    bl   cow_finish_volume
    cbz  x0, 87f
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cbz  w9, 1f
    mov  x0, x26
    mov  x1, x22
    bl   nvme_write_volume
    cbnz x0, 87f
    str  w23, [x19, #ST_NVME_ACTIVE_RING]
    mov  x0, x22
    bl   storage_raise_floor

1:  // --- it happened: publish
    live_bank x27
    stage_bank x28
    mov  x0, x27
    mov  x1, x22
    bl   cow_copy_volume
    cmp  x22, x28
    b.eq 3f
    mov  x0, x28
    mov  x1, x22
    bl   cow_copy_volume
3:  ldr  x9, [x27, #COWH_KVRES]
    staddr x12, ST_NVME_PRIV
    str  x9, [x12, #(ST_KV_RESERVED - ST_NVME_PRIV)]
    staddr x12, ST_COW_GEN64
    str  x24, [x12]
    ldrb w9, [x27, #(COWH_META + 3)]
    str  w9, [x19, #ST_KV_COUNT]
    ldr  w9, [x27, #COWH_SVC]
    str  w9, [x19, #ST_SVC_COUNT]
    mov  x0, x21
    mov  x1, #3
    ldrb w2, [x27, #(COWH_META + 2)]
    invoke sys_commit_state
    mov  x21, x0
    and  x9, x24, #0x7fff
    bfi  x21, x9, #32, #16      // the executive word shows the low 15 bits of the generation
    ldr  w9, [x19, #ST_NVME_COMMITS]
    add  w9, w9, #1
    str  w9, [x19, #ST_NVME_COMMITS]
    mov  x0, #1
    b    99f

87: mov  x0, x22
    add  x1, sp, #80
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes
88: mov  x0, #0
99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #352
    ret

// The versions that the last volume reserved are used up: reserve more, and make nothing else durable. What goes to the
// other ring is the last committed volume as it is on the disk, with a new bank, generation, reservation and encryption of
// its credentials. Whatever nobody has committed yet stays uncommitted. x0 = 1, or 0 and nothing changed.
storage_reserve_versions:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    ldr  w25, [x19, #ST_NVME_ACTIVE_RING]
    cbz  w25, 8f                // nothing has been committed yet
    mov  x9, #NVME_RING_A_LBA
    mov  x10, #NVME_RING_B_LBA
    cmp  w25, #COW_BANK_RING_A
    csel x0, x9, x10, eq
    csel x9, x10, x9, eq
    str  x9, [sp, #48]          // where the new one goes
    cow_bank x22, WS_SCRATCH_COW_OFF
    mov  x1, x22
    mov  w2, w25
    bl   cow_read_bank
    cbnz x0, 8f
    live_bank x1                // Live keeps the superblock of the last commit: this very volume, not an older one put there
    add  x1, x1, #COWH_MAC
    add  x0, x22, #COWH_MAC
    bl   crypto_eq32
    cbz  x0, 8f

    staddr x9, ST_COW_GEN64
    ldr  x0, [x9]
    invoke cow_gen_next
    cbz  x0, 8f
    mov  x24, x0
    mov  w0, w25
    invoke cow_target_ring
    mov  w23, w0
    mov  x0, x22
    mov  w1, w23
    mov  x2, x24
    bl   cow_reseal
    cbz  x0, 8f
    str  w23, [x22, #COWH_BANK]
    str  x24, [x22, #COWH_GEN]
    staddr x12, ST_NVME_PRIV
    ldr  x0, [x12, #(ST_KV_ISSUED - ST_NVME_PRIV)]
    ldr  x1, [x12, #(ST_KV_RESERVED - ST_NVME_PRIV)]
    invoke kv_reserve
    str  x0, [x22, #COWH_KVRES]
    ldr  x9, [x22, #COWH_META]
    mov  x0, x24
    ubfx x1, x9, #16, #16       // counts
    ubfx x2, x9, #32, #8        // snapshots
    ubfx x3, x9, #40, #8        // configuration
    lsl  x3, x3, #1
    orr  x3, x3, #1
    invoke cow_root_pack
    str  x0, [x22, #COWH_META]
    mov  x0, x22
    add  x1, x22, #COWH_DIGEST
    bl   cow_payload_digest
    mov  x0, x22
    add  x1, x22, #COWH_MAC
    bl   cow_superblock_mac
    ldr  x0, [sp, #48]
    mov  x1, x22
    bl   nvme_write_volume
    cbnz x0, 8f

    str  w23, [x19, #ST_NVME_ACTIVE_RING]
    ldr  x9, [x22, #COWH_KVRES]
    staddr x12, ST_KV_RESERVED
    str  x9, [x12]
    staddr x12, ST_COW_GEN64
    str  x24, [x12]
    and  x9, x24, #0x7fff
    bfi  x21, x9, #32, #16
    live_bank x0
    mov  x1, x22
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes
    mov  x0, x22
    bl   storage_raise_floor
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// After a restore: versions issued so far are not issued again.
kv_raise_floor:
    staddr x12, ST_NVME_PRIV
    ldr  x9, [x12, #(ST_KV_ISSUED - ST_NVME_PRIV)]
    ldr  x10, [x12, #(ST_KV_FLOOR - ST_NVME_PRIV)]
    cmp  x9, x10
    csel x9, x9, x10, hi
    str  x9, [x12, #(ST_KV_FLOOR - ST_NVME_PRIV)]
    ret

// ============================================================================
// Snapshots: files, records and services, and nothing else. A slot is in use exactly when the running volume's
// registry names the MAC of the snapshot in it, so the one commit of the registry decides create and restore.
// ============================================================================

// x9 = memory bank and x10 = LBA of snapshot slot w0; x11 = its registry entry in Live
cow_snapshot_addr:
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_SNAP_BANKS_OFF
    add  x9, x9, x10
    mov  w11, w0
    mov  x10, #COW_BANK_BYTES
    madd x9, x11, x10, x9
    mov  x10, #NVME_SNAP0_LBA
    add  x10, x10, x11, lsl #14
    live_bank x12
    mov  x13, #COW_SNAPREG_OFF
    add  x12, x12, x13
    add  x11, x12, x11, lsl #5
    ret

// The verified snapshot in slot w0. x0 = its bank in memory, or 0: not in use, damaged, replaced by another one,
// or unreadable. This is the only way to reach a snapshot's contents.
cow_snapshot_load:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  w22, w0
    mov  w1, w0
    ldr  w0, [x19, #ST_SNAP_MASK]
    mov  w2, #1
    invoke snap_can_restore
    cbz  x0, 9f
    mov  w0, w22
    bl   cow_snapshot_addr
    mov  x23, x9
    mov  x24, x11
    staddr x25, ST_SNAP_LOADED
    ldr  w12, [x25]
    lsr  w12, w12, w22
    tbnz w12, #0, 1f
    ldr  w12, [x19, #ST_STORAGE_MODE]
    mov  x0, #0
    cmp  w12, #1
    b.ne 9f
    mov  x0, x10
    mov  x1, x23
    add  w2, w22, #COW_BANK_SNAP0
    bl   cow_read_bank
    cbnz x0, 8f
    add  x0, x23, #COWH_MAC
    mov  x1, x24
    bl   crypto_eq32            // this very snapshot, not an older one of the same slot
    cbz  x0, 9f
    ldr  w12, [x25]
    mov  w9, #1
    lsl  w9, w9, w22
    orr  w12, w12, w9
    str  w12, [x25]
1:  mov  x0, x23
    b    9f
8:  mov  x0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Commit what is staged and keep it in a slot, in one step. x0 = slot (0..7), or -1: no slot free, or not durable, and
// then nothing changed: neither the running volume nor what is staged.
cow_snapshot_create:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cmp  w9, #2
    b.eq 8f
    ldr  w0, [x19, #ST_SNAP_MASK]
    invoke snap_find_free
    cmn  x0, #1
    b.eq 8f
    mov  w22, w0
    bl   cow_snapshot_addr
    mov  x23, x9
    mov  x24, x10
    mov  x25, x11
    staddr x9, ST_COW_GEN64
    ldr  x0, [x9]
    invoke cow_gen_next
    cbz  x0, 8f
    mov  x26, x0

    mov  x0, x23
    stage_bank x1
    bl   cow_copy_volume
    mov  x9, #COW_AUDIT_OFF
    add  x0, x23, x9
    mov  x1, #(COW_DATA_OFF - COW_AUDIT_OFF)
    bl   mem_zero_bytes
    mov  x0, x23
    add  w1, w22, #COW_BANK_SNAP0
    mov  x2, x26
    bl   cow_finish_volume
    cbz  x0, 8f
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cbz  w9, 1f
    mov  x0, x24
    mov  x1, x23
    bl   nvme_write_volume
    cbnz x0, 8f

1:  mov  x0, x25                // enter it in the registry, which the commit takes from Live
    add  x1, x23, #COWH_MAC
    mov  x2, #32
    bl   mem_copy_bytes
    ldr  w26, [x19, #ST_SNAP_MASK]
    mov  w0, w26
    mov  w1, w22
    invoke snap_mark_used
    str  w0, [x19, #ST_SNAP_MASK]
    bl   storage_commit_staged
    cbz  x0, 7f
    staddr x9, ST_SNAP_LOADED
    ldr  w10, [x9]
    mov  w11, #1
    lsl  w11, w11, w22
    orr  w10, w10, w11
    str  w10, [x9]
    mov  w0, w22
    b    9f
7:  str  w26, [x19, #ST_SNAP_MASK]
    mov  x0, x25
    mov  x1, #32
    bl   mem_zero_bytes
8:  mov  x0, #-1
9:  ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Make the snapshot in slot w0 the running volume. Credentials, certificates, firewall, configuration, audit trail
// and the other snapshots stay as they are. x0 = 1, or 0 and nothing changed, staged changes included.
cow_snapshot_restore:
    stp  x29, x30, [sp, #-304]!
    stp  x22, x23, [sp, #16]
    // [sp + 48 .. 303]: the snapshot's own superblock
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cmp  w9, #2
    b.eq 8f
    bl   cow_snapshot_load
    cbz  x0, 9f
    mov  x22, x0
    add  x0, sp, #48
    mov  x1, x22
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes
    mov  x9, #COW_AUDIT_OFF     // the commit takes this bank as its source: lend it the current audit ring
    add  x0, x22, x9
    live_bank x1
    add  x1, x1, x9
    mov  x2, #(COW_TLS_OFF - COW_AUDIT_OFF)
    bl   mem_copy_bytes
    mov  x0, x22
    bl   storage_commit_bank
    mov  x23, x0
    mov  x9, #COW_AUDIT_OFF     // and give the snapshot back as it was
    add  x0, x22, x9
    mov  x1, #(COW_DATA_OFF - COW_AUDIT_OFF)
    bl   mem_zero_bytes
    mov  x0, x22
    add  x1, sp, #48
    mov  x2, #COW_HDR_BYTES
    bl   mem_copy_bytes
    cbz  x23, 8f
    bl   kv_raise_floor
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #304
    ret

// ============================================================================
// Audit chain: head = HMAC-SHA-256(ST_SEAL_KAUD, previous head || record)
// ============================================================================
// Record, 128 bytes: +00 u64 number, +08 u64 ticks since boot, +10 first 8 bytes of the chain after it (zero while
// it is being authenticated), +18 u32 status, +1C u32 length, +20 text, +70 u64 principal, +78 u64 request.
// The ring keeps the last 64; COW_AUDBASE_OFF holds the chain value before the oldest of them.

// Chain value after the 128-byte record x1, whose predecessor's value is at x0 (32 bytes, replaced in place).
audit_chain_link:
    stp  x29, x30, [sp, #-192]!
    str  x22, [sp, #16]
    // [sp + 32 .. 191]: previous value, record
    mov  x22, x0
    ldp  x9, x10, [x0]
    stp  x9, x10, [sp, #32]
    ldp  x9, x10, [x0, #16]
    stp  x9, x10, [sp, #48]
    mov  x11, #0
    add  x12, sp, #64
1:  add  x13, x1, x11
    ldp  x9, x10, [x13]
    add  x13, x12, x11
    stp  x9, x10, [x13]
    add  x11, x11, #16
    cmp  x11, #128
    b.lo 1b
    str  xzr, [sp, #(64 + 0x10)]
    staddr x0, ST_SEAL_KAUD
    mov  x1, #32
    add  x2, sp, #32
    mov  x3, #160
    mov  x4, x22
    bl   crypto_hmac_sha256
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #192
    ret

// Are the records in volume x0 exactly the last ones of a chain of w1 records that ends in the 32 bytes at x2?
// Finds a record that was changed, removed, reordered or cut off. x0 = 1 or 0.
audit_chain_ok:
    stp  x29, x30, [sp, #-96]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    // [sp + 64 .. 95]: running value
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    mov  w25, #0
    mov  x9, #COW_AUDIT_OFF
    add  x26, x22, x9
1:  mov  w0, w23                // every slot holds the number that belongs there
    mov  w1, w25
    invoke cow_audit_seq
    add  x9, x26, x25, lsl #7
    ldr  x10, [x9]
    cmp  x10, x0
    b.ne 8f
    ldr  w10, [x9, #0x1C]
    cmp  w10, #COW_AUDIT_MSG_MAX
    b.hi 8f
    add  w25, w25, #1
    cmp  w25, #COW_AUDIT_MAX
    b.lo 1b

    mov  x9, #COW_AUDBASE_OFF
    add  x9, x22, x9
    ldp  x10, x11, [x9]
    stp  x10, x11, [sp, #64]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [sp, #80]
    mov  w25, #0                // number - 1 of the next record
    subs w9, w23, #COW_AUDIT_MAX
    csel w25, w9, w25, hi
2:  cmp  w25, w23
    b.hs 3f
    and  w9, w25, #(COW_AUDIT_MAX - 1)
    add  x1, x26, x9, lsl #7
    add  x0, sp, #64
    bl   audit_chain_link
    and  w9, w25, #(COW_AUDIT_MAX - 1)
    add  x1, x26, x9, lsl #7
    ldr  x10, [x1, #0x10]
    ldr  x11, [sp, #64]
    cmp  x10, x11
    b.ne 8f
    add  w25, w25, #1
    b    2b
3:  add  x0, sp, #64
    mov  x1, x24
    bl   crypto_eq32
    b    9f
8:  mov  x0, #0
9:  ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

// The same for the running volume and the current head: x0 = 1 while the trail in memory is intact.
audit_verify_live:
    live_bank x0
    ldr  w1, [x19, #ST_AUDIT_COUNT]
    staddr x2, ST_AUDIT_HEAD
    b    audit_chain_ok

// Append an audit record: x0 = text, w1 = length (cut at 79 bytes), w2 = status. It names the principal and the
// request that ST_CALLER_ID and ST_REQ_ID hold. Written to Live and Stage, so a rollback does not remove it.
audit_record_event:
    stp  x29, x30, [sp, #-192]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    // [sp + 64 .. 191]: the record
    mov  x22, x0
    mov  w23, w1
    mov  w24, w2
    mov  w9, #COW_AUDIT_MSG_MAX
    cmp  w23, w9
    csel w23, w23, w9, ls
    add  x0, sp, #64
    mov  x1, #128
    bl   mem_zero_bytes
    add  x0, sp, #(64 + 0x20)
    mov  x1, x22
    mov  x2, x23
    bl   mem_copy_bytes
    ldr  w25, [x19, #ST_AUDIT_COUNT]
    add  w9, w25, #1
    str  x9, [sp, #64]
    mrs  x9, cntvct_el0
    ldr  x10, [x19, #ST_BOOT_TICKS]
    sub  x9, x9, x10
    str  x9, [sp, #(64 + 8)]
    stp  w24, w23, [sp, #(64 + 0x18)]
    staddr x9, ST_CALLER_ID
    ldr  x9, [x9]
    staddr x10, ST_REQ_ID
    ldr  x10, [x10]
    stp  x9, x10, [sp, #(64 + 0x70)]

    and  w22, w25, #(COW_AUDIT_MAX - 1)
    cmp  w25, #COW_AUDIT_MAX
    b.lo 1f
    live_bank x9                // the record this one replaces moves into the base
    mov  x10, #COW_AUDBASE_OFF
    add  x0, x9, x10
    mov  x10, #COW_AUDIT_OFF
    add  x1, x9, x10
    add  x1, x1, x22, lsl #7
    bl   audit_chain_link
    live_bank x1
    mov  x10, #COW_AUDBASE_OFF
    add  x1, x1, x10
    stage_bank x0
    add  x0, x0, x10
    mov  x2, #32
    bl   mem_copy_bytes
1:  staddr x0, ST_AUDIT_HEAD
    add  x1, sp, #64
    bl   audit_chain_link
    staddr x9, ST_AUDIT_HEAD
    ldr  x9, [x9]
    str  x9, [x19, #ST_AUDIT_CHAIN]
    str  x9, [sp, #(64 + 0x10)]
    add  w25, w25, #1
    str  w25, [x19, #ST_AUDIT_COUNT]

    live_bank x0
    mov  x9, #COW_AUDIT_OFF
    add  x9, x9, x22, lsl #7
    add  x0, x0, x9
    add  x1, sp, #64
    mov  x2, #128
    bl   mem_copy_bytes
    stage_bank x0
    mov  x9, #COW_AUDIT_OFF
    add  x9, x9, x22, lsl #7
    add  x0, x0, x9
    add  x1, sp, #64
    mov  x2, #128
    bl   mem_copy_bytes
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #192
    ret

// ============================================================================
// Extents: files and KV values share one compact arena
// ============================================================================

// End of the last extent in volume x0, rounded up to 8 -> x0 (64-bit sums: a damaged table cannot wrap it)
cow_max_arena_used:
    mov  x9, #0
    add  x12, x0, #COW_INODE_OFF
    mov  w10, #COW_INODE_MAX
1:  ldr  w13, [x12]
    cbz  w13, 11f
    ldp  w14, w15, [x12, #0x08]
    add  x14, x14, x15
    add  x14, x14, #7
    bic  x14, x14, #7
    cmp  x14, x9
    csel x9, x14, x9, hi
11: add  x12, x12, #COW_INODE_STRIDE
    subs w10, w10, #1
    b.ne 1b
    mov  x12, #COW_KV_OFF
    add  x12, x0, x12
    mov  w10, #COW_KV_MAX
2:  ldr  w13, [x12]
    cbz  w13, 21f
    ldp  w14, w15, [x12, #0x08]
    add  x14, x14, x15
    add  x14, x14, #7
    bic  x14, x14, #7
    cmp  x14, x9
    csel x9, x14, x9, hi
21: add  x12, x12, #COW_KV_STRIDE
    subs w10, w10, #1
    b.ne 2b
    mov  x0, x9
    ret

// Remove the extent of w2 bytes (a multiple of 8) at offset w1 from volume x0 and move the ones above it down.
// An extent that does not lie inside the arena in use is left alone.
cow_excise_extent:
    cbz  w2, 9f
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    mov  w17, w2
    bl   cow_max_arena_used
    mov  x16, x0                // end before
    add  x9, x23, x17
    mov  x10, #COW_ARENA_CAP
    cmp  x9, x10
    b.hi 4f

    add  x11, x22, #COW_INODE_OFF
    mov  w9, #COW_INODE_MAX
1:  ldr  w12, [x11]
    cbz  w12, 11f
    ldr  w13, [x11, #0x08]
    cmp  w13, w23
    b.ls 11f
    sub  w13, w13, w17
    str  w13, [x11, #0x08]
11: add  x11, x11, #COW_INODE_STRIDE
    subs w9, w9, #1
    b.ne 1b
    mov  x11, #COW_KV_OFF
    add  x11, x22, x11
    mov  w9, #COW_KV_MAX
2:  ldr  w12, [x11]
    cbz  w12, 21f
    ldr  w13, [x11, #0x08]
    cmp  w13, w23
    b.ls 21f
    sub  w13, w13, w17
    str  w13, [x11, #0x08]
21: add  x11, x11, #COW_KV_STRIDE
    subs w9, w9, #1
    b.ne 2b

    mov  x10, #COW_DATA_OFF
    add  x10, x22, x10
    add  x11, x23, x17          // from
    mov  x12, x23               // to
3:  cmp  x11, x16
    b.hs 4f
    ldr  x13, [x10, x11]
    str  x13, [x10, x12]
    add  x11, x11, #8
    add  x12, x12, #8
    b    3b
4:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
9:  ret

// ============================================================================
// Key-value store: compare-and-swap on versions that are never issued twice
// ============================================================================
// Record, 256 bytes at COW_KV_OFF + idx * 256:
//   +00 u32 1 = live   +04 u32 version   +08 u32 value offset   +0C u32 value length (0..16384)
//   +10 u32 key length (1..64)   +20 key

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

// Exact key (x1, w2) in volume x0: x0 = record or 0, w1 = index
kv_find_entry:
    mov  w9, #0
1:  mov  x10, #COW_KV_STRIDE
    mul  x11, x9, x10
    mov  x10, #COW_KV_OFF
    add  x11, x11, x10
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

// One put on one volume.
//   x0 = volume, x1 = key, w2 = its length, x3 = value, w4 = its length
//   w5 = 0 any, 1 only if the version is w6, 2 only if absent
//   w7 = 0: decide only, change nothing; otherwise the version to store
// w0 = status (200/201/400/409/413/507), w1 = the version this put gets, or on refusal the record's version
kv_put_in_volume:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  x22, x0                // volume
    mov  x23, x1                // key
    mov  w24, w2                // key length
    mov  x25, x3                // value
    mov  w26, w4                // value length
    stp  w5, w6, [sp, #72]
    str  w7, [sp, #96]

    mov  x0, x23
    mov  w1, w24
    bl   kv_validate_key_chars
    str  w0, [sp, #80]          // key_clean (0/1)
    mov  x27, #0
    mov  w28, #0                // version now
    cbz  w0, 1f                 // a key we would not store is not looked up either
    mov  x0, x22
    mov  x1, x23
    mov  w2, w24
    bl   kv_find_entry
    mov  x27, x0                // record or 0
    cbz  x27, 1f
    ldr  w28, [x27, #0x04]
1:  mov  w9, #COW_KV_MAX
    mov  w10, #0
    mov  x12, #COW_KV_OFF
    add  x12, x22, x12
2:  ldr  w13, [x12]
    add  x12, x12, #COW_KV_STRIDE
    cmp  w13, #0
    cinc w10, w10, ne
    subs w9, w9, #1
    b.ne 2b
    str  w10, [sp, #92]         // records

    // Arena in use once this put is done: the end now, minus the extent an overwrite releases (excision moves
    // everything above it down by that much), plus the new value.
    mov  x0, x22
    bl   cow_max_arena_used
    mov  x9, #0
    cbz  x27, 24f
    ldr  w9, [x27, #0x0C]
    add  x9, x9, #7
    bic  x9, x9, #7
24: mov  w11, w26
    add  x11, x11, #7
    bic  x11, x11, #7
    add  x0, x0, x11
    mov  w11, #0                // arena_fits = 0 unless proven
    subs x0, x0, x9
    b.lo 25f                    // releases more than is in use: the table is inconsistent, deny
    mov  x12, #COW_ARENA_CAP
    cmp  x0, x12
    cset w11, ls
25: ldr  w10, [sp, #92]
    orr  w10, w10, w11, lsl #8  // [0:8] records | [8] arena_fits
    str  w10, [sp, #92]

    // key_len | key_clean << 16 | exists << 17 | records << 18 | arena_fits << 26
    and  w0, w24, #0xffff
    ldr  w9, [sp, #80]
    orr  w0, w0, w9, lsl #16
    cmp  x27, #0
    cset w9, ne
    orr  w0, w0, w9, lsl #17
    orr  w0, w0, w10, lsl #18
    mov  w1, w26
    ldp  w2, w9, [sp, #72]
    cmp  w28, w9
    cset w3, eq                 // version matches
    invoke kv_validate_put
    str  w0, [sp, #84]
    cmp  w0, #200
    b.eq 3f
    cmp  w0, #201
    b.ne 97f

3:  // Whatever the policy answered: a put that does not fit, or that has no version left, changes nothing.
    ldr  w9, [sp, #92]
    tbz  w9, #8, 96f
    ldr  w9, [sp, #96]
    cbnz w9, 31f
    mov  w0, w28
    staddr x1, ST_KV_FLOOR
    ldr  x1, [x1]
    invoke kv_version_after
    cbz  x0, 96f
    mov  w1, w0
    ldr  w0, [sp, #84]
    b    99f

31: mov  w28, w9                // the version to store
    cbz  x27, 4f
    ldr  w1, [x27, #0x08]
    ldr  w2, [x27, #0x0C]
    add  w2, w2, #7
    bic  w2, w2, #7
    str  wzr, [x27, #0]         // inactive while its extent is removed
    mov  x0, x22
    bl   cow_excise_extent
    b    5f
4:  mov  x27, #COW_KV_OFF       // first free record; the policy counted one
    add  x27, x22, x27
    mov  w9, #COW_KV_MAX
41: ldr  w12, [x27]
    cbz  w12, 5f
    add  x27, x27, #COW_KV_STRIDE
    subs w9, w9, #1
    b.ne 41b
    b    96f

5:  mov  x0, x22
    bl   cow_max_arena_used
    str  w0, [sp, #88]          // new value offset
    mov  w10, w26
    add  x10, x10, #7
    bic  x10, x10, #7
    add  x11, x0, x10
    mov  x12, #COW_ARENA_CAP
    cmp  x11, x12
    b.hi 96f                    // last check, directly before the copy
    mov  x9, #COW_DATA_OFF
    add  x9, x22, x9
    add  x0, x9, x0
    cbz  x10, 51f
    sub  x11, x10, #8
    str  xzr, [x0, x11]
51: mov  x1, x25
    mov  w2, w26
    bl   mem_copy_bytes

    mov  x0, x27
    mov  x1, #COW_KV_STRIDE
    bl   mem_zero_bytes
    mov  w9, #1
    stp  w9, w28, [x27, #0x00]
    ldr  w9,  [sp, #88]
    stp  w9, w26, [x27, #0x08]
    str  w24, [x27, #0x10]
    add  x0, x27, #0x20
    mov  x1, x23
    mov  w2, w24
    bl   mem_copy_bytes
    ldr  w0, [sp, #84]
97: mov  w1, w28
    b    99f
96: mov  w0, #507
    mov  w1, w28

99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

// Put a record into the running and the staged volume, or into neither.
// x0 = key, w1 = its length, x2 = value, w3 = its length, w4 = cas_mode, w5 = expected version
// w0 = status, w1 = version. The condition has to hold in both volumes, both take the same version, and the
// change is staged for the next commit.
kv_put_tx:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    mov  w25, w3
    mov  w26, w4
    mov  w27, w5

    stage_bank x0
    mov  w5, w26
    mov  w6, w27
    mov  w7, #0
    bl   91f
    stp  w0, w1, [sp, #72]
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 9f
    live_bank x0
    mov  w5, w26
    mov  w6, w27
    mov  w7, #0
    bl   91f
    ldp  w9, w28, [sp, #72]
    cmp  w0, w9                 // the volumes disagree about this record, or only one has room
    b.ne 6f
    cmp  w1, w28
    csel w28, w1, w28, hi

    // A version above what the last durable volume declared could be issued again after a power cut.
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cmp  w9, #1
    b.ne 2f
    mov  w0, w28
    staddr x1, ST_KV_RESERVED
    ldr  x1, [x1]
    invoke kv_reserved_ok
    cbnz x0, 2f
    staddr x9, ST_KV_ISSUED     // the new reservation starts above this version
    mov  w10, w28
    str  x10, [x9]
    bl   storage_reserve_versions
    cbz  x0, 7f
2:  stage_bank x0
    mov  w5, #0
    mov  w7, w28
    bl   91f
    live_bank x0
    mov  w5, #0
    mov  w7, w28
    bl   91f
    staddr x9, ST_KV_ISSUED
    ldr  x10, [x9]
    mov  w11, w28
    cmp  x11, x10
    csel x10, x11, x10, hi
    str  x10, [x9]

    live_bank x0
    mov  x1, x22
    mov  w2, w23
    bl   kv_find_entry
    staddr x9, ST_KV_AUTHOR
    ldr  x10, [x19, #ST_CALLER_ID]
    add  x10, x10, #1
    str  x10, [x9, w1, uxtw #3]

    live_bank x9
    mov  x10, #COW_KV_OFF
    add  x9, x9, x10
    mov  w10, #COW_KV_MAX
    mov  w11, #0
3:  ldr  w12, [x9]
    add  x9, x9, #COW_KV_STRIDE
    cmp  w12, #0
    cinc w11, w11, ne
    subs w10, w10, #1
    b.ne 3b
    str  w11, [x19, #ST_KV_COUNT]
    mov  x9, #1
    bfi  x21, x9, #56, #1
    ldr  w0, [sp, #72]
    mov  w1, w28
    b    9f
6:  and  w9, w0, #~1            // report the refusal, whichever volume it came from
    cmp  w9, #200
    b.ne 9f
    mov  w0, #409
    b    9f
7:  mov  w0, #507
    mov  w1, #0
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    ret
91: mov  x1, x22
    mov  w2, w23
    mov  x3, x24
    mov  w4, w25
    b    kv_put_in_volume

.section .rodata.boot,"a"
.balign 16
cow_magic:
    .ascii "ADMNTCOWADMNCTOW"
seal_secrets_label:
    .ascii "ADAMANT-SECRETS\0"
.section .text.boot,"ax"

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
#endif
