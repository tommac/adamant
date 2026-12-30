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

