// The root of the storage keys and the rollback floor, kept in the firmware's variable store.
//   AdamantSeal  NV+BS     {u32 1, u32 0, 32B random}: unreadable once boot services have ended
//   AdamantFloor NV+BS+RT  {u64 generation, 32B MAC}: no older volume is accepted, and of this generation only the one with
//                          this MAC, because a commit that failed may have used the number before; 0 = nothing committed yet
.equ FLOOR_BYTES,           40

// Before ExitBootServices: x22 = ImageHandle, x23 = SystemTable, x24 = BootServices, x19 = STATE, x20 = 0.
// uefi_collect_entropy has already run. x0 = 1, or 0 = do not boot: a variable exists but cannot be trusted or read.
// That is never taken for a first boot, which would quietly discard the volume and accept a new owner.
uefi_seal_load:
    stp  x29, x30, [sp, #-144]!
    stp  x25, x26, [sp, #16]
    str  x27, [sp, #32]
    // [sp + 48] u32 attributes, [sp + 56] u64 size, [sp + 64 .. 111] variable contents
    add  x0, sp, #48
    mov  x1, #96
    bl   mem_zero_bytes

    ldr  x25, [x23, #0x58]      // RuntimeServices
    cbz  x25, 50f
    ldr  x9, [x25, #0x48]
    cbz  x9, 50f
    ldr  x9, [x25, #0x58]
    cbz  x9, 50f

    addr x0, u16_seal_name
    mov  w1, #3                 // NV + BS, and nothing else: with RT any later code could read the key
    mov  x2, #40
    bl   uefi_get_exact
    cbz  x0, 10f                // read
    cmp  x0, #2
    b.eq 20f                    // it does not exist
    cmp  x0, #3
    b.eq 50f                    // no variable store
    b    80f

    // --- a later boot
10: ldr  x9, [sp, #64]
    cmp  x9, #1                 // version 1, reserved 0
    b.ne 80f
    add  x0, sp, #72
    bl   seal_keep_root
    addr x0, u16_floor_name
    mov  w1, #7
    mov  x2, #FLOOR_BYTES
    bl   uefi_get_exact
    cbnz x0, 80f                // the floor is written before the key, so it cannot be missing
    ldr  x9, [sp, #64]
    tbnz x9, #63, 80f
    staddr x10, ST_SEAL_FLOOR
    str  x9, [x10]
    ldp  x11, x12, [sp, #72]
    ldp  x13, x14, [sp, #88]
    staddr x10, ST_FLOOR_MAC
    stp  x11, x12, [x10]
    stp  x13, x14, [x10, #16]
    mov  w9, #2
    str  w9, [x19, #ST_SEAL_MODE]
    bl   seal_floor_from_disk
    b    70f

    // --- the first boot of this instance: floor 0, then the key. A floor above 0 means that the key was there and is gone.
20: addr x0, u16_floor_name
    mov  w1, #7
    mov  x2, #FLOOR_BYTES
    bl   uefi_get_exact
    cmp  x0, #2
    b.eq 21f
    cmp  x0, #3
    b.eq 50f
    cbnz x0, 80f
    ldr  x9, [sp, #64]
    cbnz x9, 80f                // 0: the power went between the two variables
21: str  xzr, [sp, #64]
    stp  xzr, xzr, [sp, #72]
    stp  xzr, xzr, [sp, #88]
    addr x0, u16_floor_name
    mov  w2, #7
    mov  x3, #FLOOR_BYTES
    bl   uefi_set_from_frame
    cbnz x0, 50f
    mov  w9, #1
    str  x9, [sp, #64]
    add  x0, sp, #72
    mov  x1, #32
    bl   crypto_random
    add  x0, sp, #72
    bl   seal_keep_root
    addr x0, u16_seal_name
    mov  w2, #3
    mov  x3, #40
    bl   uefi_set_from_frame
    cbnz x0, 50f
    // Only a key that reads back is one the next boot will have.
    ldp  x9, x10, [sp, #72]
    ldp  x11, x12, [sp, #88]
    stp  x9, x10, [sp, #112]
    stp  x11, x12, [sp, #128]
    addr x0, u16_seal_name
    mov  w1, #3
    mov  x2, #40
    bl   uefi_get_exact
    cbnz x0, 50f
    add  x0, sp, #72
    add  x1, sp, #112
    bl   crypto_eq32
    cbz  x0, 50f
    mov  w9, #1
    str  w9, [x19, #ST_SEAL_MODE]
    b    70f

    // --- no usable variable store: keys for this boot only, and commits that say they are not durable
50: add  x0, sp, #72
    mov  x1, #32
    bl   crypto_random
    add  x0, sp, #72
    bl   seal_keep_root
    str  wzr, [x19, #ST_SEAL_MODE]
70: mov  x27, #1
    b    90f
80: mov  x27, #0
90: add  x0, sp, #48
    mov  x1, #96
    bl   mem_zero_bytes
    mov  x0, x27
    ldr  x27, [sp, #32]
    ldp  x25, x26, [sp, #16]
    ldp  x29, x30, [sp], #144
    ret

// Read variable x0 into the caller's frame at [sp + 64], for uefi_seal_load (x25 = RuntimeServices).
// w1 = attributes it must have, x2 = size it must have.
// x0 = 0 read, 1 = present but not as expected, 2 = EFI_NOT_FOUND, 3 = EFI_UNSUPPORTED, 4 = any other error
uefi_get_exact:
    add  x9, sp, #48
    stp  x29, x30, [sp, #-48]!
    stp  x26, x27, [sp, #16]
    str  x28, [sp, #32]
    mov  x26, x9                // the frame's {attributes, size, contents}
    mov  w27, w1
    mov  x28, x2
    str  wzr, [x26, #0]
    mov  x9, #48
    str  x9, [x26, #8]
    addr x1, seal_guid
    add  x2, x26, #0
    add  x3, x26, #8
    add  x4, x26, #16
    ldr  x9, [x25, #0x48]       // GetVariable
    blr  x9
    cbz  x0, 2f
    mov  x9, #(1 << 63)
    eor  x9, x0, x9
    cmp  x9, #14
    b.eq 3f
    cmp  x9, #3
    b.eq 4f
    mov  x0, #4
    cmp  x9, #5                 // EFI_BUFFER_TOO_SMALL: longer than anything we wrote
    csinc x0, x0, xzr, ne
    b    9f
2:  ldr  w9, [x26, #0]
    cmp  w9, w27
    ldr  x9, [x26, #8]
    ccmp x9, x28, #0, eq
    cset x0, ne
    b    9f
3:  mov  x0, #2
    b    9f
4:  mov  x0, #3
9:  ldr  x28, [sp, #32]
    ldp  x26, x27, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Write the first x3 bytes at the caller's [sp + 64] to variable x0 with attributes w2. x0 = EFI status
uefi_set_from_frame:
    add  x4, sp, #64
    stp  x29, x30, [sp, #-16]!
    addr x1, seal_guid
    ldr  x9, [x25, #0x58]       // SetVariable
    blr  x9
    ldp  x29, x30, [sp], #16
    ret

// The root key at x0 is the one that this machine uses.
seal_keep_root:
#ifdef ADAMANT_PROGRAM
    ldp  x9, x10, [x0]
    ldp  x11, x12, [x0, #16]
    staddr x13, (ST_PROGRAM + PRG_ROOT)
    stp  x9, x10, [x13]
    stp  x11, x12, [x13, #16]
    ret
#endif
#ifndef ADAMANT_PROGRAM
// ST_SEAL_KMAC, KENC and KAUD from the 32B root key at x0: HMAC-SHA-256(root, 16-byte label)
seal_derive_keys:
    stp  x29, x30, [sp, #-32]!
    stp  x26, x27, [sp, #16]
    mov  x26, x0
    mov  x27, #0
1:  mov  x0, x26
    mov  x1, #32
    addr x2, seal_labels
    add  x2, x2, x27, lsl #4
    mov  x3, #16
    staddr x4, ST_SEAL_KMAC
    add  x4, x4, x27, lsl #5
    bl   crypto_hmac_sha256
    add  x27, x27, #1
    cmp  x27, #3
    b.lo 1b
    ldp  x26, x27, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret
#endif

#ifdef ADAMANT_PROGRAM
// A head of the disk as bare/store.bfc writes it: number at 8, HMAC at 96 over what is before it and the 168 bytes from 128 on
.equ HEAD_A_LBA,            (20480 * 8)
.equ HEAD_B_LBA,            (28672 * 8)
.equ HEAD_MAC,              96

// Is the page at x0 a head that this machine wrote? x0 = its number with bit 62 set, as the floor has it, or 0. Uses 1 KiB behind the page.
seal_head_ok:
    stp  x29, x30, [sp, #-64]!
    str  x22, [sp, #16]
    mov  x22, x0
    ldr  x9, [x22]
    movz x10, #0x4441           // "ADMNTHD1"
    movk x10, #0x4e4d, lsl #16
    movk x10, #0x4854, lsl #32
    movk x10, #0x3144, lsl #48
    mov  x0, #0
    cmp  x9, x10
    b.ne 9f
    staddr x0, (ST_PROGRAM + PRG_ROOT)
    mov  x1, #32
    addr x2, seal_label_rec
    mov  x3, #16
    add  x4, sp, #32
    bl   crypto_hmac_sha256
    add  x0, x22, #4096
    addr x1, seal_label_head
    mov  x2, #13
    bl   mem_copy_bytes
    add  x0, x22, #4096
    add  x0, x0, #13
    mov  x1, x22
    mov  x2, #HEAD_MAC
    bl   mem_copy_bytes
    add  x0, x22, #4096
    add  x0, x0, #(13 + HEAD_MAC)
    add  x1, x22, #128
    mov  x2, #168
    bl   mem_copy_bytes
    add  x0, sp, #32
    mov  x1, #32
    add  x2, x22, #4096
    mov  x3, #(13 + HEAD_MAC + 168)
    add  x4, sp, #32
    bl   crypto_hmac_sha256
    add  x0, sp, #32
    add  x1, x22, #HEAD_MAC
    bl   crypto_eq32
    cbz  x0, 9f
    ldr  x9, [x22, #8]
    mov  x0, #0
    lsr  x10, x9, #62
    cbnz x10, 9f
    orr  x0, x9, #(1 << 62)
9:  stp  xzr, xzr, [sp, #32]
    stp  xzr, xzr, [sp, #48]
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret
#endif

// Firmware without SetVariable at run time leaves the floor behind the last commit. Catch up here, where the
// boot services can still write it: the newest authentic superblock on any disk is one this instance completed,
// because a superblock is written only after its payload is durable. Best effort, never lowers anything.
seal_floor_from_disk:
    stp  x29, x30, [sp, #-112]!
    stp  x25, x26, [sp, #16]
    stp  x27, x28, [sp, #32]
    ldr  x25, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x25, x25, x9           // one page of scratch
    staddr x9, ST_SEAL_FLOOR
    ldr  x26, [x9]              // newest generation seen; [sp + 72]: the floor it makes
    stp  xzr, xzr, [sp, #48]    // handle count, handle buffer
    mov  w0, #2                 // ByProtocol
    addr x1, guid_block_io
    mov  x2, #0
    add  x3, sp, #48
    add  x4, sp, #56
    ldr  x9, [x24, #0x138]      // LocateHandleBuffer
    blr  x9
    cbnz x0, 9f
    mov  x27, #0
1:  ldr  x9, [sp, #48]
    cmp  x27, x9
    b.hs 7f
    ldr  x10, [sp, #56]
    ldr  x0, [x10, x27, lsl #3]
    add  x27, x27, #1
    addr x1, guid_block_io
    add  x2, sp, #64
    str  xzr, [sp, #64]
    ldr  x9, [x24, #0x98]       // HandleProtocol
    blr  x9
    cbnz x0, 1b
    ldr  x9, [sp, #64]
    cbz  x9, 1b
    ldr  x10, [x9, #8]          // Media {u32 id, u8 removable, present, partition, ..., u32 block size at 12, u64 last at 24}
    ldrb w11, [x10, #5]
    cbz  w11, 1b
    ldrb w11, [x10, #6]
    cbnz w11, 1b                // a partition of a disk we also see whole
    ldr  w11, [x10, #12]
    cmp  w11, #512
    b.ne 1b
    ldr  x11, [x10, #24]
    mov  x12, #NVME_COW_END_LBA
    cmp  x11, x12
    b.lo 1b
    mov  x28, #0
2:  ldr  x0, [sp, #64]
    ldr  x10, [x0, #8]
    ldr  w1, [x10]              // MediaId
#ifdef ADAMANT_PROGRAM
    mov32 x2, HEAD_A_LBA
    mov  x9, #(HEAD_B_LBA - HEAD_A_LBA)
#else
    mov  x2, #NVME_RING_A_LBA
    mov  x9, #(NVME_RING_B_LBA - NVME_RING_A_LBA)
#endif
    madd x2, x28, x9, x2
    mov  x3, #4096
    mov  x4, x25
    ldr  x9, [x0, #24]          // ReadBlocks
    blr  x9
    cbnz x0, 3f
#ifdef ADAMANT_PROGRAM
    mov  x0, x25
    bl   seal_head_ok
    cbz  x0, 3f
    cmp  x0, x26
    b.ls 3f
    mov  x26, x0
    ldp  x9, x10, [x25, #HEAD_MAC]
    ldp  x11, x12, [x25, #(HEAD_MAC + 16)]
#else
    mov  x0, x25
    add  w1, w28, #COW_BANK_RING_A
    bl   cow_superblock_ok
    cbz  x0, 3f
    ldr  x9, [x25, #COWH_GEN]
    cmp  x9, x26
    b.ls 3f
    mov  x26, x9
    ldp  x9, x10, [x25, #COWH_MAC]
    ldp  x11, x12, [x25, #(COWH_MAC + 16)]
#endif
    stp  x9, x10, [sp, #80]
    stp  x11, x12, [sp, #96]
3:  add  x28, x28, #1
    cmp  x28, #2
    b.lo 2b
    b    1b

7:  ldr  x0, [sp, #56]
    cbz  x0, 71f
    ldr  x9, [x24, #0x48]       // FreePool
    blr  x9
71: staddr x9, ST_SEAL_FLOOR
    ldr  x10, [x9]
    cmp  x26, x10
    b.ls 8f
    str  x26, [x9]              // in force for this boot whether or not the firmware takes it
    str  x26, [sp, #72]
    ldp  x11, x12, [sp, #80]
    ldp  x13, x14, [sp, #96]
    staddr x9, ST_FLOOR_MAC
    stp  x11, x12, [x9]
    stp  x13, x14, [x9, #16]
    addr x0, u16_floor_name
    addr x1, seal_guid
    mov  w2, #7
    mov  x3, #FLOOR_BYTES
    add  x4, sp, #72
    ldr  x9, [x23, #0x58]
    ldr  x9, [x9, #0x58]        // SetVariable
    blr  x9
    cmp  x0, #0
    cset w9, ne
    staddr x10, ST_FLOOR_PENDING
    str  w9, [x10]
8:  mov  x0, x25                // leave nothing of the volume behind
    mov  x1, #4096
    bl   mem_zero_bytes
9:  ldp  x27, x28, [sp, #32]
    ldp  x25, x26, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret

// After a durable commit or recovery of volume x0: no older volume is acceptable from now on. Without a variable
// service at run time the next boot does it instead (seal_floor_from_disk) and ST_FLOOR_PENDING says so.
storage_raise_floor:
    stp  x29, x30, [sp, #-64]!
    // [sp + 16 .. 55]: the variable
    ldr  w9, [x19, #ST_SEAL_MODE]
    cbz  w9, 9f
#ifdef ADAMANT_PROGRAM
    ldr  x10, [x0]              // x0 = the variable's 40 bytes
    ldp  x11, x12, [x0, #8]
    ldp  x13, x14, [x0, #24]
#else
    ldr  x10, [x0, #COWH_GEN]
    ldp  x11, x12, [x0, #COWH_MAC]
    ldp  x13, x14, [x0, #(COWH_MAC + 16)]
#endif
    staddr x9, ST_SEAL_FLOOR
    ldr  x15, [x9]
    cmp  x10, x15
    b.hi 1f
    staddr x9, ST_FLOOR_PENDING
    ldr  w9, [x9]
    cbz  w9, 9f                 // already there
    mov  x10, x15               // the firmware still holds an older value: never write less than the floor in force
    staddr x9, ST_FLOOR_MAC
    ldp  x11, x12, [x9]
    ldp  x13, x14, [x9, #16]
1:  str  x10, [sp, #16]
    stp  x11, x12, [sp, #24]
    stp  x13, x14, [sp, #40]
    addr x0, u16_floor_name
    addr x1, seal_guid
    mov  w2, #7
    mov  x3, #FLOOR_BYTES
    add  x4, sp, #16
    bl   uefi_rt_set_variable
    staddr x9, ST_FLOOR_PENDING
    cmp  x0, #0
    cset w10, ne
    str  w10, [x9]
    cbnz x0, 9f
    ldr  x10, [sp, #16]
    ldp  x11, x12, [sp, #24]
    ldp  x13, x14, [sp, #40]
    staddr x9, ST_SEAL_FLOOR
    str  x10, [x9]
    staddr x9, ST_FLOOR_MAC
    stp  x11, x12, [x9]
    stp  x13, x14, [x9, #16]
9:  ldp  x29, x30, [sp], #64
    ret

#ifndef ADAMANT_PROGRAM
// Is the verified ring volume x0 as new as the rollback floor demands? x0 = 1/0
storage_is_fresh:
    staddr x9, ST_SEAL_FLOOR
    ldr  x9, [x9]
    ldr  x10, [x0, #COWH_GEN]
    cmp  x10, x9
    b.hi 1f
    b.lo 2f
    add  x0, x0, #COWH_MAC
    staddr x1, ST_FLOOR_MAC
    b    crypto_eq32
1:  mov  x0, #1
    ret
2:  mov  x0, #0
    ret
#endif

.section .rodata.boot,"a"
.balign 16
seal_labels:
    .ascii "ADAMANT-KEY-MAC\0ADAMANT-KEY-ENC\0ADAMANT-KEY-AUD\0"
seal_label_rec:
    .ascii "ADAMANT-KEY-REC\0"
seal_label_head:
    .ascii "ADAMANT-HEAD\0"
seal_guid:                      // ad4a0003-2027-4a49-8003-000000000003
    .byte 0x03,0x00,0x4a,0xad, 0x27,0x20, 0x49,0x4a, 0x80,0x03, 0x00,0x00,0x00,0x00,0x00,0x03
guid_block_io:                  // 964e5b21-6459-11d2-8e39-00a0c969723b
    .byte 0x21,0x5b,0x4e,0x96, 0x59,0x64, 0xd2,0x11, 0x8e,0x39, 0x00,0xa0,0xc9,0x69,0x72,0x3b
u16_seal_name:
    .short 'A','d','a','m','a','n','t','S','e','a','l',0
u16_floor_name:
    .short 'A','d','a','m','a','n','t','F','l','o','o','r',0
.section .text.boot,"ax"
