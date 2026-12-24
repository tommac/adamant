// Drafts, seals for one path, and requests that say nothing unknown.
//
// Drafts. A changed file belongs to the principal who changed it until that principal commits it. It is kept in a bank of
// its own (WS_DRAFT_COW_OFF) in the format of a volume, with three more fields in the inode, and nobody else is affected:
// the Staged volume equals Live between two requests and is only the place where a commit is put together. A draft remembers
// the ETag of the file that it replaces, so that a commit never overwrites a change that its author has not seen.
// Drafts are in memory only. A restart drops them, as it dropped what was staged before.

.equ INO_DRAFT,             0x1C            // u32 DRAFT_REMOVES | DRAFT_EXISTED, 0 in a real volume
.equ DRAFT_REMOVES,         1
.equ DRAFT_EXISTED,         2               // the file existed when the draft was made, and INO_BASE is its ETag
.equ INO_PRINCIPAL,         0xB0            // u64 0 in a real volume
.equ INO_BASE,              0xB8            // u64

.macro draft_bank reg, tmp
    ldr  \reg, [x19, #ST_WS_BASE]
    mov  \tmp, #WS_DRAFT_COW_OFF
    add  \reg, \reg, \tmp
.endm

// Boot: no drafts.
drafts_init:
    draft_bank x0, x9
    mov  x1, #COW_DATA_OFF
    b    mem_zero_bytes

// Bit 56 of the executive word: is anything uncommitted, a draft of anybody or what svc_note_change marked? w0 = drafts.
dirty_refresh:
    draft_bank x9, x10
    add  x9, x9, #COW_INODE_OFF
    mov  w10, #COW_INODE_MAX
    mov  w0, #0
1:  ldr  w11, [x9], #COW_INODE_STRIDE
    cmp  w11, #0
    cinc w0, w0, ne
    subs w10, w10, #1
    b.ne 1b
    ldr  w9, [x19, #SVP_DIRTY]
    orr  w9, w9, w0
    cmp  w9, #0
    cset x9, ne
    bfi  x21, x9, #56, #1
    ret

// The draft of principal x2 for the file x0 (w1 bytes) -> x0 = its inode, or 0
draft_find:
    mov  x3, x2
    mov  w2, w1
    mov  x1, x0
    draft_bank x0, x9
    b    cow_find_owned

// The file x0 (w1 bytes) as the caller sees it: the caller's draft, or else the live file.
// x0 = inode or 0, x1 = its volume, w2 = 1 when it is a draft
draft_view:
    stp  x29, x30, [sp, #-32]!
    stp  x0, x1, [sp, #16]
    ldr  x2, [x19, #ST_CALLER_ID]
    bl   draft_find
    cbz  x0, 1f
    draft_bank x1, x9
    mov  w2, #1
    ldr  w9, [x0, #INO_DRAFT]
    tst  w9, #DRAFT_REMOVES
    csel x0, xzr, x0, ne
    b    9f
1:  ldp  x1, x2, [sp, #16]
    live_bank x0
    bl   cow_find_inode
    live_bank x1
    mov  w2, #0
9:  ldp  x29, x30, [sp], #32
    ret

// Does the caller know the file? x0 = path, w1 = length, x2 = the ETag that was given.
// w0 = 0: neither the caller's draft nor the live file has it, 1: the draft, 2: the live file
draft_if_etag:
    stp  x29, x30, [sp, #-48]!
    stp  x0, x1, [sp, #16]
    str  x2, [sp, #32]
    mov  w2, w1
    mov  x1, x0
    live_bank x0
    bl   cow_find_inode
    cbz  x0, 1f
    ldr  x9, [x0, #0x10]
    ldr  x10, [sp, #32]
    cmp  x9, x10
    mov  w0, #2
    b.eq 9f
1:  ldp  x0, x1, [sp, #16]
    bl   draft_view
    cbz  x0, 9f
    ldr  x9, [x0, #0x10]
    ldr  x10, [sp, #32]
    cmp  x9, x10
    cset w0, eq
9:  ldp  x29, x30, [sp], #48
    ret

// Make or replace a draft of the caller. x0 = path, w1 = length, x2 = bytes, w3 = length, w4 = 1: the draft removes the
// file (then without bytes), w5 = 1: it is based on the live file of now, also when the caller had a draft already.
// w0 = 200 (the caller saw a file there) / 201 with x1 = ETag, 404 (nothing to remove), 400, 413, 507
// Frame: [80] principal [88] base ETag [96] INO_DRAFT [100] the caller saw a file [104] drafts, bytes of the caller
draft_store:
    stp  x29, x30, [sp, #-112]!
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
    ldr  x9, [x19, #ST_CALLER_ID]
    str  x9, [sp, #80]

    live_bank x0
    mov  x1, x22
    mov  w2, w23
    bl   cow_find_inode
    stp  xzr, xzr, [sp, #88]
    cbz  x0, 1f
    ldr  x9, [x0, #0x10]
    str  x9, [sp, #88]
    mov  w9, #DRAFT_EXISTED
    mov  w10, #1
    stp  w9, w10, [sp, #96]
1:  mov  x0, x22
    mov  w1, w23
    ldr  x2, [sp, #80]
    bl   draft_find
    mov  x28, x0
    cbz  x28, 2f
    ldr  w9, [x28, #INO_DRAFT]
    mvn  w10, w9
    and  w10, w10, #DRAFT_REMOVES
    str  w10, [sp, #100]
    cbnz w27, 2f
    and  w9, w9, #DRAFT_EXISTED
    str  w9, [sp, #96]
    ldr  x9, [x28, #INO_BASE]
    str  x9, [sp, #88]
2:  cbz  w26, 3f
    ldr  w9, [sp, #100]
    mov  w0, #404
    cbz  w9, 9f
    ldr  w9, [sp, #96]
    tbnz w9, #1, 3f             // DRAFT_EXISTED
    draft_bank x0, x9           // the file is only in the draft: without the draft it is gone
    mov  x1, x28
    bl   cow_drop_inode
    bl   dirty_refresh
    mov  w0, #200
    b    9f

3:  // What the caller holds without the draft that this one replaces
    draft_bank x9, x10
    add  x9, x9, #COW_INODE_OFF
    mov  w10, #COW_INODE_MAX
    mov  w0, #1
    add  w1, w25, #7
    bic  w1, w1, #7
    ldr  x11, [sp, #80]
4:  ldr  w12, [x9]
    cbz  w12, 5f
    cmp  x9, x28
    b.eq 5f
    ldr  x12, [x9, #INO_PRINCIPAL]
    cmp  x12, x11
    b.ne 5f
    add  w0, w0, #1
    ldr  w12, [x9, #0x0C]
    add  w12, w12, #7
    bic  w12, w12, #7
    add  w1, w1, w12
5:  add  x9, x9, #COW_INODE_STRIDE
    subs w10, w10, #1
    b.ne 4b
    ldr  w2, [x19, #SVP_CLASS]
    invoke draft_quota_ok
    mov  x9, x0
    mov  w0, #507
    cbz  x9, 9f

    mov  x0, x22
    mov  w1, w23
    mov  x2, x24
    mov  w3, w25
    draft_bank x4, x9
    ldr  x5, [sp, #80]
    bl   cow_put_file
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 9f
    ldr  x9, [sp, #80]
    ldr  x10, [sp, #88]
    stp  x9, x10, [x2, #INO_PRINCIPAL]
    ldr  w9, [sp, #96]
    orr  w9, w9, w26
    str  w9, [x2, #INO_DRAFT]
    str  x1, [sp, #88]
    bl   dirty_refresh
    ldr  w9, [sp, #100]
    cmp  w9, #0
    mov  w0, #200
    cinc w0, w0, eq
    ldr  x1, [sp, #88]
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret

// Drop drafts of principal x0: the one of the file x1 (w2 bytes), or all of them when x1 = 0. w0 = how many there were
draft_drop:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    mov  x22, x0
    mov  w25, #0
    draft_bank x23, x9
    cbz  x1, 1f
    mov  x0, x1
    mov  w1, w2
    mov  x2, x22
    bl   draft_find
    cbz  x0, 8f
    mov  x1, x0
    mov  x0, x23
    bl   cow_drop_inode
    mov  w25, #1
    b    8f
1:  add  x24, x23, #COW_INODE_OFF
    mov  w26, #COW_INODE_MAX
2:  ldr  w9, [x24]
    cbz  w9, 3f
    ldr  x9, [x24, #INO_PRINCIPAL]
    cmp  x9, x22
    b.ne 3f
    mov  x0, x23
    mov  x1, x24
    bl   cow_drop_inode
    add  w25, w25, #1
3:  add  x24, x24, #COW_INODE_STRIDE
    subs w26, w26, #1
    b.ne 2b
8:  bl   dirty_refresh
    mov  w0, w25
    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// May the draft with inode x0 be published? w0 = 1/0
draft_is_current:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x0
    live_bank x0
    add  x1, x22, #0x20
    ldr  w2, [x22, #0x18]
    bl   cow_find_inode
    ldr  w9, [x22, #INO_DRAFT]
    ubfx w10, w9, #1, #1        // DRAFT_EXISTED
    bfi  w10, w9, #2, #1        // DRAFT_REMOVES
    mov  x2, #0
    cbz  x0, 1f
    orr  w10, w10, #2
    ldr  x2, [x0, #0x10]
1:  mov  w0, w10
    ldr  x1, [x22, #INO_BASE]
    ldr  x3, [x22, #0x10]
    invoke draft_publish_ok
    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Commit, with the drafts of principal x0. All of it happens or none of it, and then the drafts are still drafts.
// w0 = 200 and SVP_PUBLISHED = how many files; 409 and x1 = JSON text: somebody else changed one of them;
// 507 and x1 = JSON text: no room; 0: the volume could not be written
draft_publish:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0
    draft_bank x23, x9
    mov  w25, #0                // files
    str  wzr, [x19, #SVP_PUBLISHED]
    mov  w26, #0                // pass 0: conflicts, 1: files to remove, 2: files to store
1:  add  x24, x23, #COW_INODE_OFF
    mov  w27, #COW_INODE_MAX
2:  ldr  w9, [x24]
    cbz  w9, 6f
    ldr  x9, [x24, #INO_PRINCIPAL]
    cmp  x9, x22
    b.ne 6f
    cbnz w26, 3f
    add  w25, w25, #1
    mov  x0, x24
    bl   draft_is_current
    cbz  w0, 70f
    b    6f
3:  ldr  w9, [x24, #INO_DRAFT]
    and  w9, w9, #DRAFT_REMOVES
    cmp  w26, #1
    b.ne 4f
    cbz  w9, 6f
    stage_bank x28
    mov  x0, x28
    add  x1, x24, #0x20
    ldr  w2, [x24, #0x18]
    bl   cow_find_inode
    cbz  x0, 6f
    mov  x1, x0
    mov  x0, x28
    bl   cow_drop_inode
    b    6f
4:  cbnz w9, 6f
    add  x0, x24, #0x20
    ldr  w1, [x24, #0x18]
    mov  x2, #COW_DATA_OFF
    add  x2, x23, x2
    ldp  w9, w3, [x24, #0x08]
    add  x2, x2, w9, uxtw
    stage_bank x4
    mov  x5, #0
    bl   cow_put_file
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 71f
6:  add  x24, x24, #COW_INODE_STRIDE
    subs w27, w27, #1
    b.ne 2b
    cbz  w25, 7f                // no drafts: keys, services and settings may still have to be made durable
    add  w26, w26, #1
    cmp  w26, #3
    b.lo 1b
7:  bl   svc_commit
    cbz  x0, 72f
    str  w25, [x19, #SVP_PUBLISHED]
    cbz  w25, 8f
    mov  x0, x22
    mov  x1, #0
    bl   draft_drop
8:  mov  w0, #200
    b    9f

70: // {"ok":false,"error":"draft_conflict","path":"<path>", ...
    mov  x0, #ST_DRAFT_TEXT
    add  x0, x19, x0
    addr x1, str_err_conflict1
    bl   buf_puts
    add  x1, x24, #0x20
    ldr  w2, [x24, #0x18]
    bl   buf_put_json_escaped
    addr x1, str_err_conflict2
    bl   buf_puts
    strb wzr, [x0]
    mov  x1, #ST_DRAFT_TEXT
    add  x1, x19, x1
    mov  w0, #409
    b    9f
71: bl   draft_unstage
    mov  w0, #507
    addr x1, str_err_quota
    b    9f
72: cbz  w25, 73f
    bl   draft_unstage
73: mov  w0, #0
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// The commit did not happen: Stage is Live again.
draft_unstage:
    stp  x29, x30, [sp, #-16]!
    live_bank x1
    stage_bank x0
    bl   cow_copy_volume
    bl   dirty_refresh
    ldp  x29, x30, [sp], #16
    ret

// Drafts of others than principal x0 -> w0. Clobbers w9-w12.
drafts_of_others:
    draft_bank x9, x10
    add  x9, x9, #COW_INODE_OFF
    mov  w10, #COW_INODE_MAX
    mov  w11, #0
1:  ldr  w12, [x9]
    cbz  w12, 2f
    ldr  x12, [x9, #INO_PRINCIPAL]
    cmp  x12, x0
    cinc w11, w11, ne
2:  add  x9, x9, #COW_INODE_STRIDE
    subs w10, w10, #1
    b.ne 1b
    mov  w0, w11
    ret

// The drafts that the caller may see: {"ok":true,"source":"staged","files":[{"path":...,"change":"add" | "edit" | "delete",
// "bytes":n,"etag":"...","principal":n,"yours":bool,"conflict":bool}, ...],"count":n}. x0 = buffer -> x0 = its end
format_drafts_json:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    addr x1, str_dr_open
    bl   buf_puts
    mov  x22, x0
    draft_bank x23, x9
    add  x23, x23, #COW_INODE_OFF
    mov  w24, #0
    mov  w25, #COW_INODE_MAX
1:  ldr  w9, [x23]
    cbz  w9, 3f
    mov  w0, #1
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x18]
    bl   limit_covers
    cbz  w0, 3f
    cbz  w24, 2f
    mov  w9, #','
    strb w9, [x22], #1
2:  add  w24, w24, #1
    mov  x0, x22
    addr x1, str_cat_item_p1    // {"path":"
    bl   buf_puts
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x18]
    bl   buf_put_json_escaped
    addr x1, str_dr_change      // ","change":"
    bl   buf_puts
    ldr  w9, [x23, #INO_DRAFT]
    addr x1, str_dr_add
    addr x10, str_dr_edit
    tst  w9, #DRAFT_EXISTED
    csel x1, x10, x1, ne
    addr x10, str_dr_delete
    tst  w9, #DRAFT_REMOVES
    csel x1, x10, x1, ne
    bl   buf_puts
    addr x1, str_cat_item_p2    // ","bytes":
    bl   buf_puts
    ldr  w1, [x23, #0x0C]
    bl   buf_put_u64
    addr x1, str_cat_item_p3    // ,"etag":"
    bl   buf_puts
    ldr  x1, [x23, #0x10]
    bl   buf_put_hex64
    addr x1, str_dr_principal   // ","principal":
    bl   buf_puts
    ldr  x1, [x23, #INO_PRINCIPAL]
    bl   buf_put_u64
    addr x1, str_dr_yours       // ,"yours":
    bl   buf_puts
    ldr  x9, [x23, #INO_PRINCIPAL]
    ldr  x10, [x19, #ST_CALLER_ID]
    cmp  x9, x10
    cset w1, eq
    bl   buf_put_bool
    addr x1, str_dr_conflict    // ,"conflict":
    bl   buf_puts
    mov  x22, x0
    mov  x0, x23
    bl   draft_is_current
    eor  w1, w0, #1
    mov  x0, x22
    bl   buf_put_bool
    mov  w9, #'}'
    strb w9, [x0], #1
    mov  x22, x0
3:  add  x23, x23, #COW_INODE_STRIDE
    subs w25, w25, #1
    b.ne 1b
    mov  x0, x22
    addr x1, str_kvs_tail       // ],"count":
    bl   buf_puts
    mov  w1, w24
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// w1 = 0/1 as JSON at x0
buf_put_bool:
    cmp  w1, #0
    addr x1, str_true
    addr x9, str_false
    csel x1, x9, x1, eq
    b    buf_puts

// The live files that the caller may see, in short. x0 = buffer -> x0 = its end
format_files_json:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    addr x1, str_fl_open        // {"ok":true,"source":"live","generation":
    bl   buf_puts
    mov  x9, #ST_COW_GEN64
    ldr  x1, [x19, x9]
    bl   buf_put_u64
    addr x1, str_fl_files       // ,"files":[
    bl   buf_puts
    live_bank x1
    bl   format_catalog
    mov  w24, w1
    addr x1, str_kvs_tail       // ],"count":
    bl   buf_puts
    mov  w1, w24
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// {"path":...,"bytes":n,"etag":"..."}, ... of the files of volume x1 that the caller may see. x0 = buffer -> x0 = its end,
// w1 = files
format_catalog:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    add  x23, x1, #COW_INODE_OFF
    mov  w24, #0
    mov  w25, #COW_INODE_MAX
1:  ldr  w9, [x23]
    cbz  w9, 3f
    mov  w0, #1
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x18]
    bl   limit_covers
    cbz  w0, 3f
    cbz  w24, 2f
    mov  w9, #','
    strb w9, [x22], #1
2:  add  w24, w24, #1
    mov  x0, x22
    addr x1, str_cat_item_p1
    bl   buf_puts
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x18]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p2
    bl   buf_puts
    ldr  w1, [x23, #0x0C]
    bl   buf_put_u64
    addr x1, str_cat_item_p3
    bl   buf_puts
    ldr  x1, [x23, #0x10]
    bl   buf_put_hex64
    addr x1, str_cat_item_p4
    bl   buf_puts
    mov  x22, x0
3:  add  x23, x23, #COW_INODE_STRIDE
    subs w25, w25, #1
    b.ne 1b
    mov  x0, x22
    mov  w1, w24
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Search without going back in the text (Knuth, Morris, Pratt): the time is the sum of the lengths, never their product,
// so that nobody can keep the machine busy with a text that almost matches everywhere.
// x0 = pattern, w1 = its length (not 0), x2 = table of w1 words: how much of the pattern still stands after a mismatch
text_table:
    str  wzr, [x2]
    mov  w9, #1                 // next byte
    mov  w10, #0                // matched so far
1:  cmp  w9, w1
    b.hs 9f
    ldrb w11, [x0, w9, uxtw]
2:  ldrb w12, [x0, w10, uxtw]
    cmp  w11, w12
    b.eq 3f
    cbz  w10, 4f
    sub  w10, w10, #1
    ldr  w10, [x2, w10, uxtw #2]
    b    2b
3:  add  w10, w10, #1
4:  str  w10, [x2, w9, uxtw #2]
    add  w9, w9, #1
    b    1b
9:  ret

// First place of the pattern x3 (w4 bytes, table x5) in x0[w1..w2) -> w0, or -1. Clobbers w1, w9-w11.
text_find:
    mov  w9, #0
1:  cmp  w1, w2
    b.hs 8f
    ldrb w10, [x0, w1, uxtw]
2:  ldrb w11, [x3, w9, uxtw]
    cmp  w10, w11
    b.eq 3f
    cbz  w9, 4f
    sub  w9, w9, #1
    ldr  w9, [x5, w9, uxtw #2]
    b    2b
3:  add  w9, w9, #1
    cmp  w9, w4
    b.eq 7f
4:  add  w1, w1, #1
    b    1b
7:  sub  w0, w1, w4
    add  w0, w0, #1
    ret
8:  mov  w0, #-1
    ret

// Replace text in memory. x0 = bytes, w1 = length, x2 = old, w3 = length (not 0), x4 = new, w5 = length, x6 = out, with
// room for the table of old behind COW_FILE_MAX bytes, w7 = 1: every place, else the only one.
// w0 = places found (nothing is written unless it is 1 or w7 = 1 and it is not 0), w1 = length of the result, or -1 when it
// is longer than a file may be
text_replace:
    stp  x29, x30, [sp, #-112]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    stp  x28, x6, [sp, #64]     // [72]: where the next byte goes
    str  x6, [sp, #96]
    stp  w5, w7, [sp, #80]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    mov  w25, w3
    mov  x26, x4
    mov  w27, #0                // places
    mov  x0, x24
    mov  w1, w25
    add  x2, x6, #COW_FILE_MAX
    bl   text_table
    mov  w28, #0                // where to go on
1:  bl   10f
    cmn  w0, #1
    b.eq 2f
    add  w27, w27, #1
    add  w28, w0, w25
    b    1b
2:  mov  w1, #0
    cbz  w27, 9f
    ldr  w9, [sp, #84]
    cbnz w9, 3f
    cmp  w27, #1
    b.ne 9f
3:  ldr  w9, [sp, #80]          // length of the result
    sub  x9, x9, w25, uxtw
    uxtw x10, w27
    uxtw x11, w23
    madd x9, x9, x10, x11
    mov  w1, #-1
    cmp  x9, #COW_FILE_MAX
    b.hi 9f
    mov  w28, #0
4:  bl   10f                    // what stands before the next place, then the new text
    cmn  w0, #1
    csel w9, w23, w0, eq
    str  w0, [sp, #88]
    ldr  x0, [sp, #72]
    add  x1, x22, w28, uxtw
    sub  w2, w9, w28
    bl   buf_putn
    str  x0, [sp, #72]
    ldr  w9, [sp, #88]
    cmn  w9, #1
    b.eq 5f
    add  w28, w9, w25
    mov  x1, x26
    ldr  w2, [sp, #80]
    bl   buf_putn
    str  x0, [sp, #72]
    b    4b
5:  ldr  x1, [sp, #72]
    ldr  x9, [sp, #96]
    sub  x1, x1, x9
9:  mov  w0, w27
    ldp  x28, x9, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret
10: mov  x0, x22
    mov  w1, w28
    mov  w2, w23
    mov  x3, x24
    mov  w4, w25
    ldr  x5, [sp, #96]
    add  x5, x5, #COW_FILE_MAX
    b    text_find

.equ SEARCH_TEXT_MAX,       128
.equ SEARCH_LINES_MAX,      100
.equ SEARCH_SHOWN,          200             // bytes of a line, and of them at most
.equ SEARCH_BEFORE,         60              // before the text that was found

// The lines of files that contain a text. x0 = buffer, x1 = text, w2 = bytes (1..SEARCH_TEXT_MAX), x3 = start of the paths,
// w4 = bytes, w5 = 1: with the caller's drafts instead of the files that they replace. x0 = end
// Frame: [72] lines found [76] there are more [80] text [88] paths [96] bytes of both [104] w5 [108] line [112] where it
// starts [116] counted up to here [120] end of the line [128] table
format_search_json:
    sub  sp, sp, #(128 + 4 * SEARCH_TEXT_MAX)
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    str  xzr, [sp, #72]
    stp  x1, x3, [sp, #80]
    stp  w2, w4, [sp, #96]
    str  w5, [sp, #104]
    addr x1, str_srch_live      // {"ok":true,"source":"live","matches":[
    addr x9, str_srch_staged
    cmp  w5, #0
    csel x1, x1, x9, eq
    bl   buf_puts
    mov  x22, x0
    ldr  x0, [sp, #80]
    ldr  w1, [sp, #96]
    add  x2, sp, #128
    bl   text_table
    live_bank x27
    mov  w28, #0                // 0: the live files, 1: the caller's drafts
1:  add  x23, x27, #COW_INODE_OFF
    mov  w25, #COW_INODE_MAX
2:  ldr  w9, [x23]
    cbz  w9, 8f
    cbz  w28, 3f
    ldr  x9, [x23, #INO_PRINCIPAL]
    ldr  x10, [x19, #ST_CALLER_ID]
    cmp  x9, x10
    b.ne 8f
    ldr  w9, [x23, #INO_DRAFT]
    tbnz w9, #0, 8f             // DRAFT_REMOVES
    b    4f
3:  ldr  w9, [sp, #104]
    cbz  w9, 4f
    add  x0, x23, #0x20
    ldr  w1, [x23, #0x18]
    ldr  x2, [x19, #ST_CALLER_ID]
    bl   draft_find
    cbnz x0, 8f                 // its draft comes later, or says that it is gone
4:  ldr  w2, [x23, #0x18]
    ldr  w9, [sp, #100]
    cmp  w9, w2
    b.hi 8f
    ldr  x10, [sp, #88]
    add  x1, x23, #0x20
41: cbz  w9, 42f
    sub  w9, w9, #1
    ldrb w11, [x10, w9, uxtw]
    ldrb w12, [x1, w9, uxtw]
    cmp  w11, w12
    b.eq 41b
    b    8f
42: mov  w0, #1
    bl   limit_covers
    cbz  w0, 8f
    ldp  w9, w26, [x23, #0x08]
    mov  x24, #COW_DATA_OFF
    add  x24, x27, x24
    add  x24, x24, w9, uxtw     // the bytes of the file, w26 of them
    mov  x0, x24
    mov  w1, w26
    bl   text_check
    cbz  w0, 8f                 // a picture has no lines
    mov  w9, #1
    str  w9, [sp, #108]
    stp  wzr, wzr, [sp, #112]
    str  wzr, [sp, #120]

5:  mov  x0, x24
    ldr  w1, [sp, #120]
    mov  w2, w26
    ldr  x3, [sp, #80]
    ldr  w4, [sp, #96]
    add  x5, sp, #128
    bl   text_find
    cmn  w0, #1
    b.eq 8f
    ldr  w9, [sp, #72]
    cmp  w9, #SEARCH_LINES_MAX
    b.lo 51f
    mov  w9, #1
    str  w9, [sp, #76]
    b    9f
51: add  w9, w9, #1
    str  w9, [sp, #72]
    ldr  w9, [sp, #108]         // which line is it, and where does it start?
    ldp  w10, w11, [sp, #112]
52: cmp  w11, w0
    b.hs 53f
    ldrb w12, [x24, w11, uxtw]
    add  w11, w11, #1
    cmp  w12, #'\n'
    b.ne 52b
    add  w9, w9, #1
    mov  w10, w11
    b    52b
53: str  w9, [sp, #108]
    stp  w10, w11, [sp, #112]
    mov  w11, w0                // and where does it end?
54: cmp  w11, w26
    b.hs 55f
    ldrb w12, [x24, w11, uxtw]
    cmp  w12, #'\n'
    b.eq 55f
    add  w11, w11, #1
    b    54b
55: add  w12, w11, #1
    str  w12, [sp, #120]        // the search goes on in the next line
    sub  w12, w11, w10
    cmp  w12, #SEARCH_SHOWN
    b.ls 58f
    subs w12, w0, #SEARCH_BEFORE
    csel w12, wzr, w12, lo
    cmp  w12, w10
    csel w10, w12, w10, hi
56: ldrb w12, [x24, w10, uxtw]  // not in the middle of a character
    and  w12, w12, #0xC0
    cmp  w12, #0x80
    cinc w10, w10, eq
    b.eq 56b
    add  w12, w10, #SEARCH_SHOWN
    cmp  w12, w11
    b.hs 58f
    mov  w11, w12
57: ldrb w12, [x24, w11, uxtw]
    and  w12, w12, #0xC0
    cmp  w12, #0x80
    b.ne 58f
    sub  w11, w11, #1
    b    57b
58: add  x1, x24, w10, uxtw
    sub  w2, w11, w10
    stp  x1, x2, [sp, #-16]!
    mov  x0, x22
    ldr  w9, [sp, #(16 + 72)]
    cmp  w9, #1
    b.eq 59f
    mov  w9, #','
    strb w9, [x0], #1
59: addr x1, str_cat_item_p1    // {"path":"
    bl   buf_puts
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x18]
    bl   buf_put_json_escaped
    addr x1, str_srch_line      // ","line":
    bl   buf_puts
    ldr  w1, [sp, #(16 + 108)]
    bl   buf_put_u64
    addr x1, str_srch_text      // ,"text":"
    bl   buf_puts
    ldp  x1, x2, [sp], #16
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4    // "}
    bl   buf_puts
    mov  x22, x0
    ldr  w9, [sp, #120]
    cmp  w9, w26
    b.lo 5b
8:  add  x23, x23, #COW_INODE_STRIDE
    subs w25, w25, #1
    b.ne 2b
    ldr  w9, [sp, #104]
    cbz  w9, 9f
    cbnz w28, 9f
    mov  w28, #1
    draft_bank x27, x9
    b    1b

9:  mov  x0, x22
    addr x1, str_kvs_tail       // ],"count":
    bl   buf_puts
    ldr  w1, [sp, #72]
    bl   buf_put_u64
    addr x1, str_srch_more      // ,"more":
    bl   buf_puts
    ldr  w1, [sp, #76]
    bl   buf_put_bool
    mov  w9, #'}'
    strb w9, [x0], #1
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #(128 + 4 * SEARCH_TEXT_MAX)
    ret

// ,"uncommitted_by":<principal> at x0 for the record x1 of the volume x2, or nothing: it is committed, or no live record
buf_put_author:
    live_bank x9
    cmp  x2, x9
    b.ne 9f
    mov  x10, #COW_KV_OFF
    add  x9, x9, x10
    sub  x1, x1, x9
    lsr  x1, x1, #8             // COW_KV_STRIDE
    staddr x9, ST_KV_AUTHOR
    ldr  x1, [x9, x1, lsl #3]
    cbz  x1, 9f
    stp  x29, x30, [sp, #-32]!
    sub  x1, x1, #1
    str  x1, [sp, #16]
    addr x1, str_kv_author
    bl   buf_puts
    ldr  x1, [sp, #16]
    bl   buf_put_u64
    ldp  x29, x30, [sp], #32
9:  ret

// What a commit is about to make durable, as far as the caller may read names: ,"files":[...] with the drafts of principal
// x1, not for x1 = -1, and ,"records":[{"key":...,"principal":n}]. x0 = buffer -> x0 = its end, a zero byte
format_uncommitted:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    mov  x22, x0
    mov  x24, x1
    cmn  x24, #1
    b.eq 4f
    mov  w0, #6                 // may the caller list files?
    bl   authz_query
    cmp  w0, #200
    b.ne 4f
    mov  x0, x22
    addr x1, str_fl_files       // ,"files":[
    bl   buf_puts
    mov  x22, x0
    draft_bank x23, x9
    add  x23, x23, #COW_INODE_OFF
    mov  w25, #COW_INODE_MAX
    mov  w26, #0
1:  ldr  w9, [x23]
    cbz  w9, 3f
    ldr  x9, [x23, #INO_PRINCIPAL]
    cmp  x9, x24
    b.ne 3f
    mov  w0, #1
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x18]
    bl   limit_covers
    cbz  w0, 3f
    cbz  w26, 2f
    mov  w9, #','
    strb w9, [x22], #1
2:  mov  w26, #1
    mov  w9, #'"'
    strb w9, [x22], #1
    mov  x0, x22
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x18]
    bl   buf_put_json_escaped
    mov  w9, #'"'
    strb w9, [x0], #1
    mov  x22, x0
3:  add  x23, x23, #COW_INODE_STRIDE
    subs w25, w25, #1
    b.ne 1b
    mov  w9, #']'
    strb w9, [x22], #1
4:  mov  w0, #25                // may the caller list keys?
    bl   authz_query
    cmp  w0, #200
    b.ne 8f
    mov  x0, x22
    addr x1, str_cmt_records    // ,"records":[
    bl   buf_puts
    mov  x22, x0
    live_bank x23
    mov  x9, #COW_KV_OFF
    add  x23, x23, x9
    staddr x24, ST_KV_AUTHOR
    mov  w25, #COW_KV_MAX
    mov  w26, #0
5:  ldr  x9, [x24]
    cbz  x9, 7f
    mov  w0, #2
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x10]
    bl   limit_covers
    cbz  w0, 7f
    cbz  w26, 6f
    mov  w9, #','
    strb w9, [x22], #1
6:  mov  w26, #1
    mov  x0, x22
    addr x1, str_kvs_p1         // {"key":"
    bl   buf_puts
    add  x1, x23, #0x20
    ldr  w2, [x23, #0x10]
    bl   buf_put_json_escaped
    addr x1, str_dr_principal   // ","principal":
    bl   buf_puts
    ldr  x1, [x24]
    sub  x1, x1, #1
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    mov  x22, x0
7:  add  x24, x24, #8
    add  x23, x23, #COW_KV_STRIDE
    subs w25, w25, #1
    b.ne 5b
    mov  w9, #']'
    strb w9, [x22], #1
8:  strb wzr, [x22]
    mov  x0, x22
    ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// ---------------------------------------------------------------------------------------------------------------------
// Seals for one path. The path follows the tag in the token (cap_<32 hex>_<32 hex>/kv/orders/), is covered by the tag, and
// SVP_LIMIT_LEN, SVP_LIMIT hold it while a request of such a seal is served.
// ---------------------------------------------------------------------------------------------------------------------

// Tree that the path of a seal names: x0 = path, w1 = length -> w0 = 1 /web, 2 /kv, 0 = not a path that a seal can have.
// Allowed is what can stand in a header and in JSON without a change. A site path starts with '/', a key does not.
limit_tree:
    cmp  w1, #5
    b.lo 8f
    cmp  w1, #SEAL_PATH_MAX
    b.hi 8f
    mov  w9, #0
1:  ldrb w10, [x0, w9, uxtw]
    sub  w11, w10, #33
    cmp  w11, #93
    b.hi 8f
    cmp  w10, #'"'
    b.eq 8f
    cmp  w10, #'\\'
    b.eq 8f
    add  w9, w9, #1
    cmp  w9, w1
    b.lo 1b
    ldr  w9, [x0]
    movz w10, #0x772f           // "/web"
    movk w10, #0x6265, lsl #16
    cmp  w9, w10
    b.ne 2f
    ldrb w9, [x0, #4]
    cmp  w9, #'/'
    mov  w0, #1
    b.eq 9f
    b    8f
2:  movz w10, #0x6b2f           // "/kv/"
    movk w10, #0x2f76, lsl #16
    cmp  w9, w10
    mov  w0, #2
    b.eq 9f
8:  mov  w0, #0
9:  ret

// May this request see the name? w0 = 1: x1 is the path of a site file, 2: a key; w2 = bytes -> w0 = 1/0
// Without a limited seal every name of a tree that the matrix has opened is visible.
limit_covers:
    ldr  w9, [x19, #SVP_LIMIT_LEN]
    cbz  w9, 7f
    ldr  x10, [x19, #ST_CALLER_META]
    ubfx x10, x10, #24, #8
    cmp  w10, w0
    b.ne 8f
    mov  x10, #SVP_LIMIT
    add  x10, x19, x10
    mov  w0, #4                 // "/web" or "/kv/": the same bytes in both
1:  cmp  w0, w9
    b.hs 2f
    sub  w11, w0, #4
    cmp  w11, w2
    b.hs 2f
    ldrb w12, [x10, w0, uxtw]
    ldrb w13, [x1, w11, uxtw]
    cmp  w12, w13
    b.ne 2f
    add  w0, w0, #1
    b    1b
2:  stp  x29, x30, [sp, #-16]!
    mov  w1, w9
    add  w2, w2, #4
    sub  w9, w9, #1
    ldrb w3, [x10, w9, uxtw]
    invoke cap_covers
    ldp  x29, x30, [sp], #16
    ret
7:  mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// ---------------------------------------------------------------------------------------------------------------------
// The arguments of a tool are the members of "properties" in its inputSchema and no others. The catalog that tools/list
// shows is the only place where they are written down.
// ---------------------------------------------------------------------------------------------------------------------

// First member name of the object x0 (w1 bytes) that tool w2 does not have. x0 = the name with its quotes, w1 = length, or
// x0 = 0; x2, w3 = the "properties" of the tool
args_unknown:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0
    add  x23, x0, w1, uxtw
    addr x9, tbl_tool_entries
1:  ldrh w10, [x9], #4
    cbz  w10, 8f                // a tool without an entry: nothing is known about it
    cmp  w10, w2
    b.ne 1b
    ldrh w10, [x9, #-2]
    ldrh w11, [x9, #2]
    addr x24, str_mcp_tools_res
    add  x24, x24, x10
    sub  w25, w11, w10
    mov  x0, x24
    mov  w1, w25
    addr x2, str_jkey_schema
    mov  w3, #13
    bl   json_member_object
    cbz  x0, 8f
    sub  x9, x0, x24
    sub  w25, w25, w9
    mov  x24, x0
    mov  w1, w25
    addr x2, str_jkey_props
    mov  w3, #12
    bl   json_member_object
    cbz  x0, 8f
    sub  x9, x0, x24
    sub  w25, w25, w9
    mov  x24, x0                // "properties": x24, w25 bytes up to the end of the entry

    mov  w26, #0                // depth
2:  cmp  x22, x23
    b.hs 8f
    ldrb w9, [x22], #1
    cmp  w9, #'"'
    b.eq 3f
    orr  w9, w9, #0x20          // '[' -> '{', ']' -> '}'
    cmp  w9, #'{'
    cinc w26, w26, eq
    cmp  w9, #'}'
    b.ne 2b
    subs w26, w26, #1
    b.hi 2b
    b    8f
3:  sub  x27, x22, #1           // a string: a name when a ':' follows it
4:  ldrb w9, [x22], #1
    cmp  w9, #'\\'
    b.ne 5f
    add  x22, x22, #1
    b    4b
5:  cmp  w9, #'"'
    b.ne 4b
    cmp  w26, #1
    b.ne 2b
    mov  x10, x22
6:  ldrb w9, [x10], #1
    cmp  w9, #32
    b.ls 6b
    cmp  w9, #':'
    b.ne 2b
    mov  x0, x24
    mov  w1, w25
    mov  x2, x27
    sub  w3, w22, w27
    bl   find_json_key
    cbnz x0, 2b
    mov  x0, x27
    sub  w1, w22, w27
    b    9f
8:  mov  x0, #0
9:  mov  x2, x24
    mov  w3, w25
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// May tool w2 be called with the object x0 (w1 bytes)? x0 = 0, or the end of the refusal at x3. A request that gives a
// verdict on itself goes on to the tools that would act on one: they refuse it with a record.
args_refused:
    stp  x29, x30, [sp, #-80]!
    stp  x0, x1, [sp, #16]
    stp  x2, x3, [sp, #32]
    bl   args_unknown
    cbz  x0, 9f
    stp  x0, x1, [sp, #48]
    stp  x2, x3, [sp, #64]
    ldr  w9, [sp, #32]
    cmp  w9, #17                // deploy, power, rcpu
    mov  w10, #20
    ccmp w9, w10, #4, ne
    mov  w10, #23
    ccmp w9, w10, #4, ne
    b.ne 1f
    ldp  x0, x1, [sp, #16]
    bl   json_has_assertion
    cbnz w0, 8f
1:  ldr  x0, [sp, #40]
    ldp  x1, x2, [sp, #48]
    ldp  x3, x4, [sp, #64]
    bl   format_unknown_arg
    b    9f
8:  mov  x0, #0
9:  ldp  x29, x30, [sp], #80
    ret

// The refusal: {"ok":false,"error":"unknown_argument","argument":<name>,"accepted":[<names>],"hint":...,"status":400}
// x0 = buffer, x1, w2 = the name with its quotes, x3, w4 = "properties" of the tool -> x0 = end
format_unknown_arg:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x1, x2, [sp, #48]
    mov  x22, x3
    add  x23, x3, w4, uxtw
    addr x1, str_err_arg1
    bl   buf_puts
    ldp  x1, x2, [sp, #48]
    cmp  w2, #64                // a longer name is not repeated
    addr x9, str_err_arg_long
    csel x1, x9, x1, hi
    mov  w9, #2
    csel w2, w9, w2, hi
    bl   buf_putn
    addr x1, str_err_arg2       // ,"accepted":[
    bl   buf_puts
    mov  w24, #0                // depth
    mov  w25, #0                // names
1:  ldrb w9, [x22], #1
    cmp  w9, #'"'
    b.eq 3f
    orr  w9, w9, #0x20
    cmp  w9, #'{'
    cinc w24, w24, eq
    cmp  w9, #'}'
    b.ne 2f
    subs w24, w24, #1
    b.ls 6f
2:  cmp  x22, x23
    b.lo 1b
    b    6f
3:  sub  x1, x22, #1            // the texts of the catalog have no escaped quotes
4:  ldrb w9, [x22], #1
    cmp  w9, #'"'
    b.ne 4b
    ldrb w9, [x22]
    cmp  w9, #':'
    ccmp w24, #1, #0, eq
    b.ne 2b
    cbz  w25, 5f
    mov  w9, #','
    strb w9, [x0], #1
5:  add  w25, w25, #1
    sub  w2, w22, w1
    bl   buf_putn
    b    2b
6:  addr x1, str_err_arg3       // ],"hint":...
    bl   buf_puts
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

.pushsection .rodata.boot,"a"
.balign 8
str_jkey_schema: .asciz "\"inputSchema\""
str_jkey_props: .asciz "\"properties\""
str_err_arg_long: .asciz "\"\""
str_srch_live: .asciz "{\"ok\":true,\"source\":\"live\",\"matches\":["
str_srch_staged: .asciz "{\"ok\":true,\"source\":\"staged\",\"matches\":["
str_srch_line: .asciz "\",\"line\":"
str_srch_text: .asciz ",\"text\":\""
str_srch_more: .asciz ",\"more\":"
str_kv_author: .asciz ",\"uncommitted_by\":"
str_cmt_records: .asciz ",\"records\":["
.popsection
.balign 4
