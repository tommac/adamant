// ============================================================================
// Adamant OS 1.0 — Beacon v2 HTTP/HTTPS (:80 & :443), HSTS, ACME, Prometheus
// /metrics, Dynamic Sandboxed /api/* Services, /_adamant/* REST & 16-Tool MCP v2
// ============================================================================

buf_puts:
1:  ldrb w9, [x1], #1
    cbz  w9, 2f
    strb w9, [x0], #1
    b    1b
2:  ret

buf_putn:
    cbz  w2, 2f
1:  ldrb w9, [x1], #1
    strb w9, [x0], #1
    subs w2, w2, #1
    b.ne 1b
2:  ret

buf_put_u64:
    sub  sp, sp, #32
    mov  x9, sp
    mov  x10, #10
    mov  w11, #0
    cbnz x1, 1f
    mov  w12, #'0'
    strb w12, [x0], #1
    add  sp, sp, #32
    ret
1:  cbz  x1, 2f
    udiv x12, x1, x10
    msub x13, x12, x10, x1
    add  w13, w13, #'0'
    strb w13, [x9, w11, uxtw]
    add  w11, w11, #1
    mov  x1, x12
    b    1b
2:  subs w11, w11, #1
    ldrb w12, [x9, w11, uxtw]
    strb w12, [x0], #1
    b.ne 2b
    add  sp, sp, #32
    ret

buf_put_hex64:
    mov  w9, #60
1:  lsr  x10, x1, x9
    and  w10, w10, #15
    cmp  w10, #10
    add  w11, w10, #'0'
    add  w12, w10, #('a' - 10)
    csel w10, w11, w12, lo
    strb w10, [x0], #1
    subs w9, w9, #4
    b.pl 1b
    ret

buf_put_hex_bytes:
    // Format w2 bytes at x1 as lowercase hex into x0 -> returns updated x0
    cbz  w2, 3f
1:  ldrb w9, [x1], #1
    lsr  w10, w9, #4
    cmp  w10, #10
    add  w11, w10, #'0'
    add  w12, w10, #('a' - 10)
    csel w10, w11, w12, lo
    strb w10, [x0], #1
    and  w10, w9, #15
    cmp  w10, #10
    add  w11, w10, #'0'
    add  w12, w10, #('a' - 10)
    csel w10, w11, w12, lo
    strb w10, [x0], #1
    subs w2, w2, #1
    b.ne 1b
3:  ret

buf_put_json_escaped:
    cbz  w2, 9f
1:  ldrb w9, [x1], #1
    cmp  w9, #'"'
    b.eq 2f
    cmp  w9, #'\\'
    b.eq 2f
    cmp  w9, #10
    b.eq 3f
    cmp  w9, #13
    b.eq 4f
    cmp  w9, #9
    b.eq 5f
    cmp  w9, #32
    b.lo 6f
    strb w9, [x0], #1
    b    8f
2:  mov  w10, #'\\'
    strb w10, [x0], #1
    strb w9, [x0], #1
    b    8f
3:  mov  w10, #'\\'
    strb w10, [x0], #1
    mov  w10, #'n'
    strb w10, [x0], #1
    b    8f
4:  mov  w10, #'\\'
    strb w10, [x0], #1
    mov  w10, #'r'
    strb w10, [x0], #1
    b    8f
5:  mov  w10, #'\\'
    strb w10, [x0], #1
    mov  w10, #'t'
    strb w10, [x0], #1
    b    8f
6:  mov  w10, #' '
    strb w10, [x0], #1
8:  subs w2, w2, #1
    b.ne 1b
9:  ret

find_header_end:
    cmp  w1, #4
    b.lo 8f
    sub  w9, w1, #3
    mov  w10, #0
1:  cmp  w10, w9
    b.hs 8f
    ldrb w11, [x0, w10, uxtw]
    cmp  w11, #13
    b.ne 2f
    add  x12, x0, w10, uxtw
    ldrb w13, [x12, #1]
    cmp  w13, #10
    b.ne 2f
    ldrb w13, [x12, #2]
    cmp  w13, #13
    b.ne 2f
    ldrb w13, [x12, #3]
    cmp  w13, #10
    b.ne 2f
    add  w0, w10, #4
    ret
2:  add  w10, w10, #1
    b    1b
8:  mov  x0, #0
    ret

find_substr:
    cbz  w3, 8f
    cmp  w1, w3
    b.lo 8f
    sub  w9, w1, w3
    mov  w10, #0
1:  cmp  w10, w9
    b.hi 8f
    mov  w11, #0
2:  cmp  w11, w3
    b.hs 3f
    add  w12, w10, w11
    ldrb w13, [x0, w12, uxtw]
    ldrb w14, [x2, w11, uxtw]
    cmp  w13, w14
    b.ne 4f
    add  w11, w11, #1
    b    2b
3:  add  x0, x0, w10, uxtw
    add  x0, x0, w3, uxtw
    ret
4:  add  w10, w10, #1
    b    1b
8:  mov  x0, #0
    ret

find_header_ci:
    cmp  w1, w3
    b.lo 8f
    sub  w9, w1, w3
    mov  w10, #0
1:  cmp  w10, w9
    b.hi 8f
    mov  w11, #0
2:  cmp  w11, w3
    b.hs 3f
    add  w12, w10, w11
    ldrb w13, [x0, w12, uxtw]
    cmp  w13, #'A'
    b.lo 21f
    cmp  w13, #'Z'
    b.hi 21f
    add  w13, w13, #32
21: ldrb w14, [x2, w11, uxtw]
    cmp  w13, w14
    b.ne 4f
    add  w11, w11, #1
    b    2b
3:  add  x15, x0, w10, uxtw
    add  x15, x15, w3, uxtw
    add  x16, x0, w1, uxtw
31: cmp  x15, x16
    b.hs 32f
    ldrb w13, [x15]
    cmp  w13, #' '
    b.eq 33f
    cmp  w13, #9
    b.ne 32f
33: add  x15, x15, #1
    b    31b
32: mov  x0, x15
    ret
4:  add  w10, w10, #1
    b    1b
8:  mov  x0, #0
    ret

parse_u64_dec:
    mov  x9, #0
    mov  x10, #10
1:  cmp  x0, x1
    b.hs 2f
    ldrb w11, [x0], #1
    cmp  w11, #'0'
    b.lo 2f
    cmp  w11, #'9'
    b.hi 2f
    sub  w11, w11, #'0'
    madd x9, x9, x10, x11
    b    1b
2:  mov  x0, x9
    ret

http_check_complete:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    mov  w9, #0x20000
    sub  w9, w9, #16
    cmp  w23, w9
    b.hs 7f
    bl   find_header_end
    cbz  x0, 8f
    mov  w9, w0
    sub  sp, sp, #16
    str  w9, [sp]
    mov  x0, x22
    mov  w1, w9
    addr x2, str_hdr_clen
    mov  w3, #17
    bl   find_header_ci
    cbz  x0, 6f
    ldr  w9, [sp]
    add  x1, x22, w9, uxtw
    bl   parse_u64_dec
    ldr  w9, [sp], #16
    add  x10, x0, w9, uxtw
    cmp  x23, x10
    b.lo 8f
    b    7f
6:  add  sp, sp, #16
7:  mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

infer_mime_id:
    mov  w9, w1
1:  cbz  w9, 8f
    sub  w9, w9, #1
    ldrb w10, [x0, w9, uxtw]
    cmp  w10, #'/'
    b.eq 8f
    cmp  w10, #'.'
    b.ne 1b
    add  w9, w9, #1
    sub  w11, w1, w9
    add  x12, x0, w9, uxtw
    cmp  w11, #2
    b.eq 20f
    cmp  w11, #3
    b.eq 30f
    cmp  w11, #4
    b.eq 40f
    cmp  w11, #5
    b.eq 50f
    b    8f
20: ldrb w13, [x12, #0]
    orr  w13, w13, #0x20
    ldrb w14, [x12, #1]
    orr  w14, w14, #0x20
    cmp  w13, #'j'
    b.ne 8f
    cmp  w14, #'s'
    b.ne 8f
    mov  w0, #3
    ret
30: ldrb w13, [x12, #0]
    orr  w13, w13, #0x20
    ldrb w14, [x12, #1]
    orr  w14, w14, #0x20
    ldrb w15, [x12, #2]
    orr  w15, w15, #0x20
    lsl  w13, w13, #16
    orr  w13, w13, w14, lsl #8
    orr  w13, w13, w15
    movz w9, #0x746d
    movk w9, #0x0068, lsl #16
    cmp  w13, w9
    b.ne 31f
    mov  w0, #1
    ret
31: movz w9, #0x7373
    movk w9, #0x0063, lsl #16
    cmp  w13, w9
    b.ne 32f
    mov  w0, #2
    ret
32: movz w9, #0x7667
    movk w9, #0x0073, lsl #16
    cmp  w13, w9
    b.ne 33f
    mov  w0, #5
    ret
33: movz w9, #0x6e67
    movk w9, #0x0070, lsl #16
    cmp  w13, w9
    b.ne 34f
    mov  w0, #6
    ret
34: movz w9, #0x636f
    movk w9, #0x0069, lsl #16
    cmp  w13, w9
    b.ne 35f
    mov  w0, #7
    ret
35: movz w9, #0x7874
    movk w9, #0x0074, lsl #16
    cmp  w13, w9
    b.eq 351f
    movz w9, #0x6663
    movk w9, #0x0062, lsl #16
    cmp  w13, w9
    b.ne 36f
351:mov  w0, #9
    ret
36: movz w9, #0x6466
    movk w9, #0x0070, lsl #16
    cmp  w13, w9
    b.ne 37f
    mov  w0, #10
    ret
37: movz w9, #0x6970
    movk w9, #0x007a, lsl #16
    cmp  w13, w9
    b.ne 38f
    mov  w0, #11
    ret
38: movz w9, #0x6d6c
    movk w9, #0x0078, lsl #16
    cmp  w13, w9
    b.ne 39f
    mov  w0, #12
    ret
39: movz w9, #0x7067
    movk w9, #0x006a, lsl #16
    cmp  w13, w9
    b.ne 395f
    mov  w0, #15
    ret
395:movz w9, #0x6a73
    movk w9, #0x006d, lsl #16
    cmp  w13, w9
    b.ne 8f
    mov  w0, #3
    ret
40: ldrb w13, [x12, #0]
    orr  w13, w13, #0x20
    ldrb w14, [x12, #1]
    orr  w14, w14, #0x20
    ldrb w15, [x12, #2]
    orr  w15, w15, #0x20
    ldrb w16, [x12, #3]
    orr  w16, w16, #0x20
    lsl  w13, w13, #24
    orr  w13, w13, w14, lsl #16
    orr  w13, w13, w15, lsl #8
    orr  w13, w13, w16
    movz w9, #0x6d6c
    movk w9, #0x6874, lsl #16
    cmp  w13, w9
    b.ne 41f
    mov  w0, #1
    ret
41: movz w9, #0x6f6e
    movk w9, #0x6a73, lsl #16
    cmp  w13, w9
    b.ne 42f
    mov  w0, #4
    ret
42: movz w9, #0x6270
    movk w9, #0x7765, lsl #16
    cmp  w13, w9
    b.ne 43f
    mov  w0, #13
    ret
43: movz w9, #0x736d
    movk w9, #0x7761, lsl #16
    cmp  w13, w9
    b.ne 44f
    mov  w0, #14
    ret
44: movz w9, #0x6567
    movk w9, #0x6a70, lsl #16
    cmp  w13, w9
    b.ne 8f
    mov  w0, #15
    ret
50: ldrb w13, [x12, #0]
    orr  w13, w13, #0x20
    cmp  w13, #'w'
    b.ne 8f
    ldrb w13, [x12, #4]
    cmp  w13, #'2'
    b.ne 8f
    mov  w0, #8
    ret
8:  mov  w0, #0
    ret

mime_str_ptr:
    stp  x29, x30, [sp, #-16]!
    invoke beacon_mime
    ldp  x29, x30, [sp], #16
    cmp  w0, #1
    b.ne 2f
    addr x0, str_mime_html
    ret
2:  cmp  w0, #2
    b.ne 3f
    addr x0, str_mime_css
    ret
3:  cmp  w0, #3
    b.ne 4f
    addr x0, str_mime_js
    ret
4:  cmp  w0, #4
    b.ne 5f
    addr x0, str_mime_json
    ret
5:  cmp  w0, #5
    b.ne 6f
    addr x0, str_mime_svg
    ret
6:  cmp  w0, #6
    b.ne 7f
    addr x0, str_mime_png
    ret
7:  cmp  w0, #7
    b.ne 8f
    addr x0, str_mime_ico
    ret
8:  cmp  w0, #8
    b.ne 9f
    addr x0, str_mime_woff2
    ret
9:  cmp  w0, #9
    b.ne 10f
    addr x0, str_mime_txt
    ret
10: cmp  w0, #10
    b.ne 11f
    addr x0, str_mime_pdf
    ret
11: cmp  w0, #11
    b.ne 12f
    addr x0, str_mime_zip
    ret
12: cmp  w0, #12
    b.ne 13f
    addr x0, str_mime_xml
    ret
13: cmp  w0, #13
    b.ne 14f
    addr x0, str_mime_webp
    ret
14: cmp  w0, #14
    b.ne 15f
    addr x0, str_mime_wasm
    ret
15: cmp  w0, #15
    b.ne 16f
    addr x0, str_mime_jpg
    ret
16: addr x0, str_mime_bin
    ret

// Lookup exact path (x1 = path_ptr, w2 = path_len) in CoW volume x0 (COW_INODE_OFF = 0x0100):
cow_find_inode:
    mov  w9, #0
1:  mov  x10, #COW_INODE_STRIDE
    mul  x11, x9, x10
    add  x11, x11, #COW_INODE_OFF
    add  x11, x0, x11
    ldr  w12, [x11, #0]
    cbz  w12, 4f
    ldr  w13, [x11, #0x18]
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
    cmp  w9, #COW_INODE_MAX
    b.lo 1b
    mov  x0, #0
    mov  w1, #0
    ret

// Validate site upload path syntax (rejects "/mcp", "/_adamant*", "/_baifai*", "/api/*", "..", "//")
validate_site_path:
    cmp  w1, #2
    b.lo 8f
    cmp  w1, #124
    b.hi 8f
    ldrb w9, [x0, #0]
    cmp  w9, #'/'
    b.ne 8f
    sub  w9, w1, #1
    ldrb w10, [x0, w9, uxtw]
    cmp  w10, #'/'
    b.eq 8f

    cmp  w1, #4
    b.lo 1f
    ldrb w9, [x0, #1]
    ldrb w10, [x0, #2]
    ldrb w11, [x0, #3]
    cmp  w9, #'m'
    b.ne 01f
    cmp  w10, #'c'
    b.ne 01f
    cmp  w11, #'p'
    b.ne 01f
    cmp  w1, #4
    b.eq 8f
    ldrb w12, [x0, #4]
    cmp  w12, #'/'
    b.eq 8f
01: cmp  w9, #'a'
    b.ne 02f
    cmp  w10, #'p'
    b.ne 02f
    cmp  w11, #'i'
    b.ne 02f
    cmp  w1, #4
    b.eq 8f
    ldrb w12, [x0, #4]
    cmp  w12, #'/'
    b.eq 8f
02: cmp  w9, #'_'
    b.ne 1f
    cmp  w10, #'a'
    b.eq 8f
    cmp  w10, #'b'
    b.eq 8f

1:  mov  w9, #0
    mov  w10, #0
2:  cmp  w9, w1
    b.hs 7f
    ldrb w11, [x0, w9, uxtw]
    cmp  w11, #33
    b.lo 8f
    cmp  w11, #126
    b.hi 8f
    cmp  w11, #'\\'
    b.eq 8f
    cmp  w11, #'?'
    b.eq 8f
    cmp  w11, #'#'
    b.eq 8f
    cmp  w11, #'"'
    b.eq 8f
    cmp  w11, #'/'
    b.ne 21f
    cmp  w10, #'/'
    b.eq 8f
21: cmp  w11, #'.'
    b.ne 22f
    cmp  w10, #'.'
    b.eq 8f
22: mov  w10, w11
    add  w9, w9, #1
    b    2b
7:  mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// Delete a file from Staged CoW Volume using unified cow_excise_extent (preserves KV offsets too!)
staged_delete_file:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]

    mov  x2, x0
    mov  w3, w1
    ldr  x22, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x22, x22, x9
    mov  x0, x22
    mov  x1, x2
    mov  w2, w3
    bl   cow_find_inode
    cbz  x0, 8f

    mov  x23, x0
    ldr  w24, [x23, #0x08]      // data_offset
    ldr  w25, [x23, #0x0C]      // data_len
    add  w25, w25, #7
    bic  w25, w25, #7

    mov  x0, x23
    mov  x1, #COW_INODE_STRIDE
    bl   mem_zero_bytes

    mov  x0, x22
    mov  w1, w24
    mov  w2, w25
    bl   cow_excise_extent

    mov  x9, #1
    bfi  x21, x9, #56, #1       // staged_dirty = 1
    mov  w0, #1
    b    9f
8:  mov  w0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Stage or replace a website file in Staged CoW Volume (validated by verified BAIFAI bf_cow_inode_admit!)
// Input: x0 = path_ptr, w1 = path_len, x2 = content_ptr, w3 = content_len
// Output: w0 = HTTP status (200, 201, 400, 413, 507), x1 = etag_fnv
staged_put_file:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    mov  w25, w3

    bl   validate_site_path
    mov  w26, w0                // path_clean (0/1)

    ldr  x27, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x27, x27, x9
    mov  x0, x27
    mov  x1, x22
    mov  w2, w23
    bl   cow_find_inode
    mov  w28, #0                // exists
    mov  w9, #0                 // old_aligned
    cbz  x0, 1f
    mov  w28, #1
    ldr  w9, [x0, #0x0C]
    add  w9, w9, #7
    bic  w9, w9, #7
1:  str  w9, [sp, #-16]!

    // Count active inodes
    mov  w10, #0
    mov  w11, #0
2:  mov  x12, #COW_INODE_STRIDE
    mul  x13, x10, x12
    add  x13, x13, #COW_INODE_OFF
    add  x13, x27, x13
    ldr  w14, [x13, #0]
    cbz  w14, 21f
    add  w11, w11, #1
21: add  w10, w10, #1
    cmp  w10, #COW_INODE_MAX
    b.lo 2b
    // Cap at 64 physical inode slots (treat >=64 as 255 for bf_cow_inode_admit)
    cmp  w11, #COW_INODE_MAX
    mov  w12, #255
    csel w11, w12, w11, hs
    str  w11, [sp, #4]

    mov  x0, x27
    bl   cow_max_arena_used
    ldr  w9, [sp, #0]           // old_aligned
    ldr  w11, [sp, #4]          // icnt
    add  sp, sp, #16

    sub  w2, w0, w9
    add  w10, w25, #7
    bic  w10, w10, #7
    add  w2, w2, w10            // arena_bytes_after

    // Pack $0 = path_len | (path_clean << 16) | (exists << 17) | (inode_count << 18)
    and  w0, w23, #0xffff
    orr  w0, w0, w26, lsl #16
    orr  w0, w0, w28, lsl #17
    orr  w0, w0, w11, lsl #18
    mov  w1, w25                // new_file_bytes
    mov  w3, #COW_ARENA_CAP     // COW_ARENA_CAP
    invoke cow_inode_admit
    mov  w26, w0
    cmp  w26, #200
    b.eq 3f
    cmp  w26, #201
    b.eq 3f
    mov  x1, #0
    b    9f

3:  cbz  w28, 31f
    mov  x0, x22
    mov  w1, w23
    bl   staged_delete_file

31: // Find first free inode slot & current max arena end
    mov  x0, x27
    bl   cow_max_arena_used
    mov  w12, w0                // new_data_off

    mov  w10, #0
    mov  x28, #0
32: mov  x13, #COW_INODE_STRIDE
    mul  x14, x10, x13
    add  x14, x14, #COW_INODE_OFF
    add  x14, x27, x14
    ldr  w15, [x14, #0]
    cbz  w15, 33f
    add  w10, w10, #1
    cmp  w10, #COW_INODE_MAX
    b.lo 32b
    mov  w0, #507
    mov  x1, #0
    b    9f
33: mov  x28, x14

    // Copy content into arena at x27 + COW_DATA_OFF + w12
    mov  x13, #COW_DATA_OFF
    add  x13, x27, x13
    add  x13, x13, w12, uxtw
    add  w14, w25, #7
    bic  w14, w14, #7
    cbz  w14, 36f
    sub  w15, w14, #8
    str  xzr, [x13, w15, uxtw]
36: str  w12, [sp, #-16]!
    mov  x0, x13
    mov  x1, x24
    uxtw x2, w25
    bl   mem_copy_bytes

    // Compute 64-bit BAIFAI fnv64_step ETag over file bytes
    movz x14, #0x2325
    movk x14, #0x8422, lsl #16
    movk x14, #0x9ce4, lsl #32
    movk x14, #0xcbf2, lsl #48
    mov  w15, #0
39: cmp  w15, w25
    b.hs 40f
    str  w15, [sp, #8]
    ldrb w1, [x24, w15, uxtw]
    mov  x0, x14
    invoke fnv64_step
    mov  x14, x0
    ldr  w15, [sp, #8]
    add  w15, w15, #1
    b    39b
40: ldr  w12, [sp], #16         // x14 = etag_fnv, w12 = data_off

    str  x14, [sp, #-16]!
    str  w12, [sp, #8]
    mov  x0, x22
    mov  w1, w23
    bl   infer_mime_id
    mov  w15, w0
    ldr  w12, [sp, #8]
    ldr  x14, [sp], #16

    stp  x14, x15, [sp, #-16]!
    str  w12, [sp, #-16]!
    mov  x0, x28
    mov  x1, #COW_INODE_STRIDE
    bl   mem_zero_bytes
    ldr  w12, [sp], #16
    ldp  x14, x15, [sp], #16

    mov  w9, #1
    str  w9,  [x28, #0x00]
    str  w15, [x28, #0x04]
    str  w12, [x28, #0x08]
    str  w25, [x28, #0x0C]
    str  x14, [x28, #0x10]
    str  w23, [x28, #0x18]
    add  x0, x28, #0x20
    mov  x1, x22
    uxtw x2, w23
    str  x14, [sp, #-16]!
    bl   mem_copy_bytes
    ldr  x14, [sp], #16

    mov  x9, #1
    bfi  x21, x9, #56, #1
    mov  w0, w26
    mov  x1, x14

9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// Format HTTP response status line + verified BAIFAI Beacon v2 security/HSTS/cache headers:
// Input: x0=out_ptr, x1=reply_word, x2=mime_str_ptr, x3=content_len, x4=etag_fnv, x5=redir_ptr, w6=redir_len
write_http_headers:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]

    mov  x22, x0
    mov  x23, x1                // reply_word: [0:16] status | [16:24] act | [24:25] send_b | [25:33] hdr_mask8
    mov  x24, x2
    mov  x25, x3
    mov  x26, x4
    mov  x27, x5
    ubfx x14, x23, #25, #8      // verified BAIFAI header_mask8!
    stp  w6, w14, [sp, #-16]!

    ubfx x9, x23, #0, #16
    addr x1, str_http_200
    cmp  w9, #200
    b.eq 1f
    addr x1, str_http_201
    cmp  w9, #201
    b.eq 1f
    addr x1, str_http_202
    cmp  w9, #202
    b.eq 1f
    addr x1, str_http_204
    cmp  w9, #204
    b.eq 1f
    addr x1, str_http_206
    cmp  w9, #206
    b.eq 1f
    addr x1, str_http_301
    cmp  w9, #301
    b.eq 1f
    addr x1, str_http_304
    cmp  w9, #304
    b.eq 1f
    addr x1, str_http_400
    cmp  w9, #400
    b.eq 1f
    addr x1, str_http_401
    cmp  w9, #401
    b.eq 1f
    addr x1, str_http_403
    cmp  w9, #403
    b.eq 1f
    addr x1, str_http_404
    cmp  w9, #404
    b.eq 1f
    addr x1, str_http_405
    cmp  w9, #405
    b.eq 1f
    addr x1, str_http_409
    cmp  w9, #409
    b.eq 1f
    addr x1, str_http_413
    cmp  w9, #413
    b.eq 1f
    addr x1, str_http_415
    cmp  w9, #415
    b.eq 1f
    addr x1, str_http_416
    cmp  w9, #416
    b.eq 1f
    addr x1, str_http_422
    cmp  w9, #422
    b.eq 1f
    addr x1, str_http_429
    cmp  w9, #429
    b.eq 1f
    addr x1, str_http_500
    cmp  w9, #500
    b.eq 1f
    addr x1, str_http_507
1:  mov  x0, x22
    bl   buf_puts
    mov  x22, x0

    addr x1, str_hdr_server
    mov  x0, x22
    bl   buf_puts
    addr x1, str_hdr_engine
    bl   buf_puts
    mov  x22, x0

    // Emit Accept-Ranges: bytes on 200 static responses (and 206/416 range responses)
    ubfx x9,  x23, #0, #16
    ubfx x10, x23, #16, #8
    cmp  w9, #206
    b.eq 15f
    cmp  w9, #416
    b.eq 15f
    cmp  w9, #200
    b.ne 16f
    cmp  w10, #1
    b.ne 16f
15: addr x1, str_hdr_acc_ranges
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
16:
    cbz  x24, 2f
    addr x1, str_hdr_ctype
    mov  x0, x22
    bl   buf_puts
    mov  x1, x24
    bl   buf_puts
    addr x1, str_crlf
    bl   buf_puts
    mov  x22, x0

2:  addr x1, str_hdr_clen_out
    mov  x0, x22
    bl   buf_puts
    mov  x1, x25
    bl   buf_put_u64
    addr x1, str_crlf
    bl   buf_puts
    mov  x22, x0

    cbz  x27, 3f
    ubfx x9, x23, #0, #16
    cmp  w9, #206
    b.eq 28f
    cmp  w9, #416
    b.eq 28f
    addr x1, str_hdr_location
    b    29f
28: addr x1, str_hdr_crange
29: mov  x0, x22
    bl   buf_puts
    mov  x1, x27
    ldr  w2, [sp, #0]
    bl   buf_putn
    addr x1, str_crlf
    bl   buf_puts
    mov  x22, x0

3:  cbz  x26, 4f
    addr x1, str_hdr_etag_open
    mov  x0, x22
    bl   buf_puts
    mov  x1, x26
    bl   buf_put_hex64
    addr x1, str_quote_crlf
    bl   buf_puts
    mov  x22, x0

4:  ubfx x9, x23, #0, #16
    cmp  w9, #401
    b.ne 41f
    addr x1, str_hdr_www_auth
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
41: ubfx x9, x23, #0, #16
    cmp  w9, #405
    b.ne 43f
    ubfx x10, x23, #16, #8
    addr x1, str_hdr_allow
    cmp  w10, #20
    b.ne 42f
    addr x1, str_hdr_allow_post
42: mov  x0, x22
    bl   buf_puts
    mov  x22, x0
43: // Emit X-Robots-Tag: noindex on /mcp responses (action_code 20..24)
    ubfx x10, x23, #16, #8
    cmp  w10, #20
    b.lo 5f
    cmp  w10, #24
    b.hi 5f
    addr x1, str_hdr_noindex
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0

5:  // Security headers controlled by verified BAIFAI header_mask8 ([sp+4]):
    ldr  w14, [sp, #4]
    tbz  w14, #0, 50f
    addr x1, str_hdr_nosniff
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
50: ldr  w14, [sp, #4]
    tbz  w14, #1, 51f
    addr x1, str_hdr_referrer
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
51: ldr  w14, [sp, #4]
    tbz  w14, #2, 52f
    addr x1, str_hdr_xfo
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
52: ldr  w14, [sp, #4]
    tbz  w14, #3, 53f
    addr x1, str_hdr_coop
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
53: // Emit strict CSP only on public static responses (bit 4 == 1 && bit 5 == 0) when csp_strict == 1
    ldr  w14, [sp, #4]
    tbz  w14, #4, 54f
    tbnz w14, #5, 54f
    tbz  x21, #57, 54f
    addr x9, mcp_docs_count
    ldr  w9, [x9]
    addr x1, str_hdr_csp
    addr x10, str_hdr_csp_site
    cmp  w9, #0
    csel x1, x10, x1, ne
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
54: // Emit HSTS when bit 7 set (TLS 1.3 :443!)
    ldr  w14, [sp, #4]
    tbz  w14, #7, 55f
    addr x1, str_hdr_hsts
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
55: // Emit CORS when bit 6 set
    ldr  w14, [sp, #4]
    tbz  w14, #6, 56f
    addr x1, str_hdr_cors
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0

56: // Cache-Control: if bit 5 (admin/api/mcp/metrics), always no-store; else executive cache_mode [58:60]
    ldr  w14, [sp, #4]
    tbnz w14, #5, 57f
    ubfx x9, x21, #58, #2
    addr x1, str_cc_300
    cmp  w9, #0
    b.eq 58f
    addr x1, str_cc_3600
    cmp  w9, #1
    b.eq 58f
    addr x1, str_cc_nocache
    cmp  w9, #2
    b.eq 58f
    addr x1, str_cc_immut
    b    58f
57: addr x1, str_cc_nostore
58: mov  x0, x22
    bl   buf_puts
    addr x1, str_hdr_conn_close
    bl   buf_puts

    add  sp, sp, #16
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

check_if_none_match:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    cbz  x2, 8f

    add  x0, sp, #32
    mov  x1, x2
    bl   buf_put_hex64

    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_inm
    mov  w3, #16
    bl   find_header_ci
    cbz  x0, 8f

    ldrb w9, [x0, #0]
    cmp  w9, #'*'
    b.ne 1f
    mov  w0, #1                 // match -> 1 for bf_beacon_static_hit bit 4
    b    9f
1:  cmp  w9, #'W'
    b.ne 2f
    ldrb w11, [x0, #1]
    cmp  w11, #'/'
    b.ne 8f
    add  x0, x0, #2
2:  ldrb w9, [x0], #1
    cmp  w9, #'"'
    b.ne 8f
    add  x12, sp, #32
    mov  w13, #0
3:  cmp  w13, #16
    b.hs 4f
    ldrb w14, [x0, w13, uxtw]
    ldrb w15, [x12, w13, uxtw]
    cmp  w14, w15
    b.ne 8f
    add  w13, w13, #1
    b    3b
4:  ldrb w14, [x0, #16]
    cmp  w14, #'"'
    b.ne 8f
    mov  w0, #1
    b    9f
8:  mov  w0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Parse 16 hex characters at x0 into u64 -> returns x0 = val, w1 = 1 if valid else 0
parse_hex64_16:
    mov  x9, #0
    mov  w10, #0
1:  cmp  w10, #16
    b.hs 7f
    ldrb w11, [x0, w10, uxtw]
    cmp  w11, #'0'
    b.lo 8f
    cmp  w11, #'9'
    b.hi 2f
    sub  w11, w11, #'0'
    b    5f
2:  orr  w11, w11, #0x20
    cmp  w11, #'a'
    b.lo 8f
    cmp  w11, #'f'
    b.hi 8f
    sub  w11, w11, #('a' - 10)
5:  lsl  x9, x9, #4
    orr  x9, x9, x11
    add  w10, w10, #1
    b    1b
7:  mov  x0, x9
    mov  w1, #1
    ret
8:  mov  x0, #0
    mov  w1, #0
    ret

// Constant-time Bearer & Factotum Capability Seal verification via BAIFAI bf_beacon_auth & bf_cap_verify!
// Output: w0 = authed (0/1), w1 = caller_ns_mask (0..255), w2 = caller_rights (0..65535)
check_http_bearer:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    str  wzr, [x19, #ST_CALLER_ROOT]    // set only for the root token, never for a delegated seal
    addr x2, str_hdr_auth
    mov  w3, #16
    bl   find_header_ci
    cbz  x0, 7f

    add  x10, x22, w23, uxtw
    add  x11, x0, #7
    cmp  x11, x10
    b.hi 7f
    ldrb w9, [x0, #0]
    orr  w9, w9, #0x20
    cmp  w9, #'b'
    b.ne 7f
    ldrb w9, [x0, #6]
    cmp  w9, #' '
    b.ne 7f
    add  x0, x0, #7
1:  cmp  x0, x10
    b.hs 7f
    ldrb w9, [x0]
    cmp  w9, #' '
    b.ne 2f
    add  x0, x0, #1
    b    1b
2:  mov  x11, x0
3:  cmp  x11, x10
    b.hs 4f
    ldrb w9, [x11]
    cmp  w9, #32
    b.ls 4f
    add  x11, x11, #1
    b    3b
4:  sub  w22, w11, w0           // tok_len in callee-saved w22!
    cbz  w22, 7f
    mov  x23, x0                // tok_ptr in callee-saved x23!

    // Check for Factotum Delegated Agent Capability Seal: "cap_<16hex_meta>_<16hex_mac>" (37 chars)
    cmp  w22, #37
    b.ne 6f
    ldrb w9, [x23, #0]
    cmp  w9, #'c'
    b.ne 6f
    ldrb w9, [x23, #1]
    cmp  w9, #'a'
    b.ne 6f
    ldrb w9, [x23, #2]
    cmp  w9, #'p'
    b.ne 6f
    ldrb w9, [x23, #3]
    cmp  w9, #'_'
    b.ne 6f
    ldrb w9, [x23, #20]
    cmp  w9, #'_'
    b.ne 6f

    add  x0, x23, #4
    bl   parse_hex64_16
    cbz  w1, 8f
    mov  x24, x0                // cap_meta
    add  x0, x23, #21
    bl   parse_hex64_16
    cbz  w1, 8f
    mov  x25, x0                // presented_mac

    mov  x0, x24
    ldr  x1, [x19, #ST_CAP_K0]
    ldr  x2, [x19, #ST_CAP_K1]
    invoke cap_compute_mac
    mov  x2, x0                 // expected_mac
    mov  x0, x24                // cap_meta
    mov  x1, x25                // presented_mac
    ldr  w3, [x19, #ST_CAP_EPOCH]
    invoke cap_verify
    cbz  x0, 8f
    ubfx x1, x24, #24, #8       // caller_ns_mask from scope_id[0:8]
    and  w2, w24, #0xffff       // caller_rights
    mov  w0, #1
    b    9f

6:  mov  x0, x23
    mov  w1, w22
    bl   hash_token_128
    ldr  x9,  [x19, #ST_TOK_LO]
    ldr  x10, [x19, #ST_TOK_HI]
    eor  x2, x1, x10            // xor_hi
    eor  x1, x0, x9             // xor_lo
    ldr  w9, [x19, #ST_AUTH_READY]
    and  w9, w9, #1
    orr  w0, w9, #2             // ready | (present=1 << 1)
    mov  w3, w22                // tok_len
    invoke beacon_auth
    cbz  w0, 8f
    mov  w9, #1
    str  w9, [x19, #ST_CALLER_ROOT]
    mov  w1, #255               // root maintenance agent owns all 8 synthetic trees
    mov  w2, #65535             // all capability rights
    b    9f

7:  ldr  w0, [x19, #ST_AUTH_READY]
    and  w0, w0, #1             // present = 0
    mov  x1, #1
    mov  x2, #1
    mov  x3, #0
    invoke beacon_auth
    cbz  w0, 8f
    mov  w9, #1
    str  w9, [x19, #ST_CALLER_ROOT]
    mov  w1, #255
    mov  w2, #65535
    b    9f
8:  mov  w0, #0
    mov  w1, #1                 // unauthenticated callers only see public /web read-only
    mov  w2, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// --- Minimal JSON Parsers ---
json_extract_id:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x2
    add  x10, x0, w1, uxtw
    str  x10, [sp, #24]
    addr x2, str_jkey_id
    mov  w3, #4
    bl   find_substr
    ldr  x10, [sp, #24]
    cbz  x0, 7f
1:  cmp  x0, x10
    b.hs 7f
    ldrb w9, [x0], #1
    cmp  w9, #':'
    b.ne 1b
2:  cmp  x0, x10
    b.hs 7f
    ldrb w9, [x0]
    cmp  w9, #32
    b.hi 3f
    add  x0, x0, #1
    b    2b
3:  mov  w11, #0
    cmp  w9, #'"'
    b.eq 5f
4:  cmp  x0, x10
    b.hs 6f
    cmp  w11, #28
    b.hs 6f
    ldrb w9, [x0], #1
    cmp  w9, #','
    b.eq 6f
    cmp  w9, #'}'
    b.eq 6f
    cmp  w9, #32
    b.ls 6f
    strb w9, [x22, w11, uxtw]
    add  w11, w11, #1
    b    4b
5:  strb w9, [x22], #1
    add  x0, x0, #1
51: cmp  x0, x10
    b.hs 52f
    cmp  w11, #26
    b.hs 52f
    ldrb w9, [x0], #1
    strb w9, [x22, w11, uxtw]
    add  w11, w11, #1
    cmp  w9, #'"'
    b.ne 51b
52: strb wzr, [x22, w11, uxtw]
    b    9f
6:  cbz  w11, 7f
    strb wzr, [x22, w11, uxtw]
    b    9f
7:  mov  w9, #'n'
    strb w9, [x22, #0]
    mov  w9, #'u'
    strb w9, [x22, #1]
    mov  w9, #'l'
    strb w9, [x22, #2]
    strb w9, [x22, #3]
    strb wzr, [x22, #4]
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

json_extract_str:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x4
    mov  w23, w5
    add  x24, x0, w1, uxtw
    bl   find_substr
    cbz  x0, 8f
1:  cmp  x0, x24
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #':'
    b.ne 1b
2:  cmp  x0, x24
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #32
    b.ls 2b
    cmp  w9, #'"'
    b.ne 8f

    mov  w25, #0
3:  cmp  x0, x24
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #'"'
    b.eq 7f
    cmp  w9, #'\\'
    b.ne 6f
    cmp  x0, x24
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #'n'
    b.ne 31f
    mov  w9, #10
    b    6f
31: cmp  w9, #'r'
    b.ne 32f
    mov  w9, #13
    b    6f
32: cmp  w9, #'t'
    b.ne 33f
    mov  w9, #9
    b    6f
33: cmp  w9, #'u'
    b.ne 6f
    add  x11, x0, #4
    cmp  x11, x24
    b.hi 8f
    ldrb w12, [x0, #0]
    ldrb w13, [x0, #1]
    bl   hex_nibble_pair
    mov  w17, w12
    ldrb w12, [x0, #2]
    ldrb w13, [x0, #3]
    add  x0, x0, #4
    bl   hex_nibble_pair
    orr  w11, w12, w17, lsl #8
    cmp  w11, #0x7F
    b.hi 34f
    mov  w9, w11
    b    6f
34: cmp  w11, #0x7FF
    b.hi 35f
    add  w9, w25, #2
    cmp  w9, w23
    b.hi 8f
    lsr  w9, w11, #6
    orr  w9, w9, #0xC0
    strb w9, [x22, w25, uxtw]
    add  w25, w25, #1
    and  w9, w11, #0x3F
    orr  w9, w9, #0x80
    b    6f
35: add  w9, w25, #3
    cmp  w9, w23
    b.hi 8f
    lsr  w9, w11, #12
    orr  w9, w9, #0xE0
    strb w9, [x22, w25, uxtw]
    add  w25, w25, #1
    lsr  w9, w11, #6
    and  w9, w9, #0x3F
    orr  w9, w9, #0x80
    strb w9, [x22, w25, uxtw]
    add  w25, w25, #1
    and  w9, w11, #0x3F
    orr  w9, w9, #0x80
6:  cmp  w25, w23
    b.hs 8f
    strb w9, [x22, w25, uxtw]
    add  w25, w25, #1
    b    3b
7:  strb wzr, [x22, w25, uxtw]
    mov  w0, w25
    b    9f
8:  mov  x0, #-1
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

hex_nibble_pair:
    orr  w14, w12, #0x20
    cmp  w12, #'9'
    sub  w15, w12, #'0'
    sub  w16, w14, #('a' - 10)
    csel w12, w15, w16, ls
    and  w12, w12, #15
    orr  w14, w13, #0x20
    cmp  w13, #'9'
    sub  w15, w13, #'0'
    sub  w16, w14, #('a' - 10)
    csel w13, w15, w16, ls
    and  w13, w13, #15
    orr  w12, w13, w12, lsl #4
    ret

// Decode w1 hex characters (must be even & >0) at x0 into raw bytes at x2 -> x0 = raw_len or -1
hex_decode_bytes:
    cbz  w1, 8f
    tbnz w1, #0, 8f
    mov  w9, #0
    mov  w10, #0
1:  cmp  w9, w1
    b.hs 7f
    ldrb w11, [x0, w9, uxtw]
    cmp  w11, #'0'
    b.lo 8f
    cmp  w11, #'9'
    b.hi 2f
    sub  w11, w11, #'0'
    b    3f
2:  orr  w11, w11, #0x20
    cmp  w11, #'a'
    b.lo 8f
    cmp  w11, #'f'
    b.hi 8f
    sub  w11, w11, #('a' - 10)
3:  add  w12, w9, #1
    ldrb w13, [x0, w12, uxtw]
    cmp  w13, #'0'
    b.lo 8f
    cmp  w13, #'9'
    b.hi 4f
    sub  w13, w13, #'0'
    b    5f
4:  orr  w13, w13, #0x20
    cmp  w13, #'a'
    b.lo 8f
    cmp  w13, #'f'
    b.hi 8f
    sub  w13, w13, #('a' - 10)
5:  orr  w11, w13, w11, lsl #4
    strb w11, [x2, w10, uxtw]
    add  w9, w9, #2
    add  w10, w10, #1
    b    1b
7:  uxtw x0, w10
    ret
8:  mov  x0, #-1
    ret

json_extract_int:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    add  x22, x0, w1, uxtw
    bl   find_substr
    cbz  x0, 8f
1:  cmp  x0, x22
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #':'
    b.ne 1b
2:  cmp  x0, x22
    b.hs 8f
    ldrb w9, [x0]
    cmp  w9, #32
    b.hi 3f
    add  x0, x0, #1
    b    2b
3:  cmp  w9, #'t'
    b.ne 4f
    mov  x0, #1
    b    9f
4:  cmp  w9, #'f'
    b.ne 5f
    mov  x0, #0
    b    9f
5:  cmp  w9, #'0'
    b.lo 8f
    cmp  w9, #'9'
    b.hi 8f
    mov  x1, x22
    bl   parse_u64_dec
    b    9f
8:  mov  x0, #-1
9:  ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

str_eq:
1:  ldrb w9, [x0], #1
    ldrb w10, [x1], #1
    cmp  w9, w10
    b.ne 8f
    cbnz w9, 1b
    mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// Format OpenTelemetry / Prometheus `/metrics` exposition text at x0 -> returns updated x0
format_metrics_text:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x0

    addr x1, str_met_hdr
    mov  x0, x22
    bl   buf_puts
    ldr  x1, [x19, #ST_HTTP_REQS]
    bl   buf_put_u64

    addr x1, str_met_tls_hs
    bl   buf_puts
    ldr  x1, [x19, #ST_TLS_HANDSHAKES]
    bl   buf_put_u64

    addr x1, str_met_tls_rx
    bl   buf_puts
    ldr  x1, [x19, #ST_TLS_RECORDS_RX]
    bl   buf_put_u64

    addr x1, str_met_tls_tx
    bl   buf_puts
    ldr  x1, [x19, #ST_TLS_RECORDS_TX]
    bl   buf_put_u64

    addr x1, str_met_fw_drops
    bl   buf_puts
    ldr  x1, [x19, #ST_FW_DROPS]
    bl   buf_put_u64

    addr x1, str_met_mmu_ptes
    bl   buf_puts
    ldr  w1, [x19, #ST_MMU_PTE_CHECKED]
    bl   buf_put_u64

    addr x1, str_met_faults
    bl   buf_puts
    ldr  x1, [x19, #ST_FAULT_ISOLATIONS]
    bl   buf_put_u64

    addr x1, str_met_commits
    bl   buf_puts
    ldr  w1, [x19, #ST_NVME_COMMITS]
    bl   buf_put_u64

    addr x1, str_met_gen
    bl   buf_puts
    ubfx x1, x21, #32, #15
    bl   buf_put_u64

    addr x1, str_met_files
    bl   buf_puts
    ubfx x1, x21, #48, #8
    bl   buf_put_u64

    addr x1, str_met_kv
    bl   buf_puts
    ldr  w1, [x19, #ST_KV_COUNT]
    bl   buf_put_u64

    addr x1, str_met_svc
    bl   buf_puts
    ldr  w1, [x19, #ST_SVC_COUNT]
    bl   buf_put_u64

    addr x1, str_met_snaps
    bl   buf_puts
    ldr  w1, [x19, #ST_SNAP_MASK]
    bl   buf_put_u64

    addr x1, str_met_audit
    bl   buf_puts
    ldr  w1, [x19, #ST_AUDIT_COUNT]
    bl   buf_put_u64

    addr x1, str_met_ipv6
    bl   buf_puts
    ldr  x1, [x19, #ST_IPV6_PKTS]
    bl   buf_put_u64

    addr x1, str_lf
    bl   buf_puts

    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Format comprehensive Adamant OS status JSON at x0 (w1 = include_catalogs 0/1, w2 = authed 0/1) -> returns updated x0
format_status_json:
    mov  w2, #1
format_status_json_auth:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    mov  w25, w2

    addr x1, str_st_p1
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0
    ldr  w9, [x19, #ST_CALLER_ROOT]     // instance_id is the default root token: root callers only
    and  w0, w25, w9
    invoke status_expose_iid
    cbz  w0, 00f
    mov  x0, x22
    add  x1, x19, #ST_IID_STR
    ldr  w2, [x19, #ST_IID_LEN]
    bl   buf_putn
    b    02f
00: mov  x0, x22
    addr x1, str_redacted
    bl   buf_puts
02: addr x1, str_st_p2          // ","auth_mode":
    bl   buf_puts
    ubfx x1, x21, #20, #4
    bl   buf_put_u64
    addr x1, str_st_slot        // ,"active_boot_slot":
    bl   buf_puts
    ubfx x1, x21, #24, #4
    bl   buf_put_u64
    addr x1, str_st_smp         // ,"smp_cores":
    bl   buf_puts
    ldr  w1, [x19, #ST_SMP_CORES]
    cbnz w1, 01f
    mov  w1, #1
01: bl   buf_put_u64
    addr x1, str_st_mmu         // ,"mmu_wx_active":
    bl   buf_puts
    ldr  w9, [x19, #ST_MMU_WX_ACTIVE]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_st_ptes        // ,"mmu_ptes_verified":
    bl   buf_puts
    ldr  w1, [x19, #ST_MMU_PTE_CHECKED]
    bl   buf_put_u64
    addr x1, str_st_post        // ,"crypto_post_ok":
    bl   buf_puts
    ldr  w9, [x19, #ST_CRYPTO_POST_OK]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_st_tlshs       // ,"tls13_handshakes":
    bl   buf_puts
    ldr  x1, [x19, #ST_TLS_HANDSHAKES]
    bl   buf_put_u64
    addr x1, str_st_tlscust     // ,"tls_cert_custom":
    bl   buf_puts
    ldr  w9, [x19, #ST_TLS_CERT_CUSTOM]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_st_p3          // ,"nvme_ready":
    bl   buf_puts
    ldr  w9, [x19, #ST_NVME_READY]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_st_p4          // ,"active_ring":
    bl   buf_puts
    ldr  w1, [x19, #ST_NVME_ACTIVE_RING]
    bl   buf_put_u64
    addr x1, str_st_p5          // ,"generation":
    bl   buf_puts
    ubfx x1, x21, #32, #15
    bl   buf_put_u64
    addr x1, str_st_merkle      // ,"merkle_root_sha256":"
    bl   buf_puts
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x1, x9, x10
    add  x1, x1, #0x80
    mov  w2, #32
    bl   buf_put_hex_bytes
    addr x1, str_st_p6          // ","files":
    bl   buf_puts
    ubfx x1, x21, #48, #8
    bl   buf_put_u64
    addr x1, str_st_kvc         // ,"kv_records":
    bl   buf_puts
    ldr  w1, [x19, #ST_KV_COUNT]
    bl   buf_put_u64
    addr x1, str_st_svcc        // ,"services":
    bl   buf_puts
    ldr  w1, [x19, #ST_SVC_COUNT]
    bl   buf_put_u64
    addr x1, str_st_snapm       // ,"snapshot_mask":
    bl   buf_puts
    ldr  w1, [x19, #ST_SNAP_MASK]
    bl   buf_put_u64
    addr x1, str_st_fwd         // ,"firewall_drops":
    bl   buf_puts
    ldr  x1, [x19, #ST_FW_DROPS]
    bl   buf_put_u64
    addr x1, str_st_flti        // ,"fault_isolations":
    bl   buf_puts
    ldr  x1, [x19, #ST_FAULT_ISOLATIONS]
    bl   buf_put_u64
    addr x1, str_st_audc        // ,"audit_entries":
    bl   buf_puts
    ldr  w1, [x19, #ST_AUDIT_COUNT]
    bl   buf_put_u64
    addr x1, str_st_audh        // ,"audit_chain":"
    bl   buf_puts
    ldr  x1, [x19, #ST_AUDIT_CHAIN]
    bl   buf_put_hex64
    addr x1, str_st_p7          // ","staged_dirty":
    bl   buf_puts
    ubfx x9, x21, #56, #1
    addr x1, str_true
    addr x10, str_false
    cmp  x9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_st_p8          // ,"csp_strict":
    bl   buf_puts
    ubfx x9, x21, #57, #1
    addr x1, str_true
    addr x10, str_false
    cmp  x9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_st_p9          // ,"cache_mode":
    bl   buf_puts
    ubfx x1, x21, #58, #2
    bl   buf_put_u64
    addr x1, str_st_p10         // ,"nvme_commits":
    bl   buf_puts
    ldr  w1, [x19, #ST_NVME_COMMITS]
    bl   buf_put_u64
    addr x1, str_st_p11         // ,"http_requests":
    bl   buf_puts
    ldr  x1, [x19, #ST_HTTP_REQS]
    bl   buf_put_u64
    mov  x22, x0

    cbz  w23, 5f
    // Append ,"catalog":[...] from Live CoW Volume
    addr x1, str_st_cat_open
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0

    ldr  x24, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x24, x24, x9
    mov  w25, #0
    mov  w23, #0
1:  mov  x9, #COW_INODE_STRIDE
    mul  x10, x25, x9
    add  x10, x10, #COW_INODE_OFF
    add  x10, x24, x10
    ldr  w11, [x10, #0]
    cbz  w11, 3f
    cbz  w23, 2f
    mov  w9, #','
    strb w9, [x22], #1
2:  add  w23, w23, #1
    str  x10, [sp, #-16]!
    addr x1, str_cat_item_p1
    mov  x0, x22
    bl   buf_puts
    ldr  x10, [sp]
    add  x1, x10, #0x20
    ldr  w2, [x10, #0x18]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p2
    bl   buf_puts
    ldr  x10, [sp]
    ldr  w1, [x10, #0x0C]
    bl   buf_put_u64
    addr x1, str_cat_item_p3
    bl   buf_puts
    ldr  x10, [sp]
    ldr  x1, [x10, #0x10]
    bl   buf_put_hex64
    addr x1, str_cat_item_p4
    bl   buf_puts
    mov  x22, x0
    add  sp, sp, #16
3:  add  w25, w25, #1
    cmp  w25, #COW_INODE_MAX
    b.lo 1b

    mov  w9, #']'
    strb w9, [x22], #1

5:  mov  w9, #'}'
    strb w9, [x22], #1
    mov  x0, x22
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Format hash-chained security audit logs JSON at x0 -> returns updated x0
format_audit_logs_json:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0

    addr x1, str_aud_open       // {"ok":true,"total_entries":
    mov  x0, x22
    bl   buf_puts
    ldr  w1, [x19, #ST_AUDIT_COUNT]
    bl   buf_put_u64
    addr x1, str_aud_head       // ,"chain_head":"
    bl   buf_puts
    ldr  x1, [x19, #ST_AUDIT_CHAIN]
    bl   buf_put_hex64
    addr x1, str_aud_arr        // ","entries":[
    bl   buf_puts
    mov  x22, x0

    ldr  x24, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x24, x24, x9
    mov  x9, #COW_AUDIT_OFF
    add  x24, x24, x9
    mov  w25, #0
    mov  w23, #0
1:  uxtw x10, w25
    add  x10, x24, x10, lsl #7
    ldr  x11, [x10, #0x00]      // seq
    cbz  x11, 3f
    cbz  w23, 2f
    mov  w9, #','
    strb w9, [x22], #1
2:  add  w23, w23, #1
    str  x10, [sp, #-16]!
    addr x1, str_aud_e1         // {"seq":
    mov  x0, x22
    bl   buf_puts
    ldr  x10, [sp]
    ldr  x1, [x10, #0x00]
    bl   buf_put_u64
    addr x1, str_aud_e2         // ,"status":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  w1, [x10, #0x18]
    bl   buf_put_u64
    addr x1, str_aud_e3         // ,"hash":"
    bl   buf_puts
    ldr  x10, [sp]
    ldr  x1, [x10, #0x10]
    bl   buf_put_hex64
    addr x1, str_aud_e4         // ","event":"
    bl   buf_puts
    ldr  x10, [sp]
    add  x1, x10, #0x20
    ldr  w2, [x10, #0x1C]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4    // "}
    bl   buf_puts
    mov  x22, x0
    add  sp, sp, #16
3:  add  w25, w25, #1
    cmp  w25, #COW_AUDIT_MAX
    b.lo 1b

    mov  w9, #']'
    strb w9, [x22], #1
    mov  w9, #'}'
    strb w9, [x22], #1
    mov  x0, x22
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Format Factotum zero-key-exposure enclave public identity JSON at x0 -> returns updated x0
format_factotum_pub_json:
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    mov  x22, x0

    addr x1, str_fac_pub1       // {"ok":true,"enclave":"factotum","private_key_exportable":false,"cap_epoch":
    mov  x0, x22
    bl   buf_puts
    ldr  w1, [x19, #ST_CAP_EPOCH]
    bl   buf_put_u64
    addr x1, str_fac_pub2       // ,"ed25519_pub":"
    bl   buf_puts
    add  x1, x19, #ST_TLS_ED25519_PUB
    mov  w2, #32
    bl   buf_put_hex_bytes
    addr x1, str_fac_pub3       // ","x25519_pub":"
    bl   buf_puts
    add  x1, x19, #ST_TLS_X25519_PUB
    mov  w2, #32
    bl   buf_put_hex_bytes
    addr x1, str_fac_pub4       // ","p256_pub":"
    bl   buf_puts
    mov  x12, #ST_TLS_P256_PUB
    add  x1, x19, x12
    mov  w2, #65
    bl   buf_put_hex_bytes
    addr x1, str_fac_pub5       // ","tls_cert_custom":
    bl   buf_puts
    ldr  w9, [x19, #ST_TLS_CERT_CUSTOM]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_fac_pub6       // ,"tls_cert_count":
    bl   buf_puts
    ldr  w1, [x19, #ST_TLS_CERT_COUNT]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1

    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Format /srv service bulletin board JSON at x0 -> returns updated x0
format_srv_list_json:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0

    addr x1, str_srv_open       // {"ok":true,"services":[
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0

    ldr  x24, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x24, x24, x9
    mov  x9, #COW_SVC_OFF
    add  x24, x24, x9
    mov  w25, #0
    mov  w23, #0
1:  uxtw x10, w25
    add  x10, x24, x10, lsl #8
    ldr  w11, [x10, #0]
    cbz  w11, 3f
    cbz  w23, 2f
    mov  w9, #','
    strb w9, [x22], #1
2:  add  w23, w23, #1
    str  x10, [sp, #-16]!
    addr x1, str_srv_p1         // {"port":
    mov  x0, x22
    bl   buf_puts
    mov  w1, w25
    bl   buf_put_u64
    addr x1, str_srv_p2         // ,"route":"
    bl   buf_puts
    ldr  x10, [sp]
    add  x1, x10, #0x20
    ldr  w2, [x10, #0x14]
    bl   buf_put_json_escaped
    addr x1, str_srv_p3         // ","op":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  w1, [x10, #0x04]
    bl   buf_put_u64
    addr x1, str_srv_p4         // ,"invocations":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  x1, [x10, #0x08]
    bl   buf_put_u64
    addr x1, str_srv_p5         // ,"faults":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  w1, [x10, #0x10]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    mov  x22, x0
    add  sp, sp, #16
3:  add  w25, w25, #1
    cmp  w25, #COW_SVC_MAX
    b.lo 1b

    mov  w9, #']'
    strb w9, [x22], #1
    mov  w9, #'}'
    strb w9, [x22], #1
    mov  x0, x22
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Format ACID KV prefix/table scan JSON at x0 (x1 = prefix_ptr, w2 = prefix_len) -> returns updated x0
format_kv_scan_json:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0                // out_ptr
    mov  x26, x1                // prefix_ptr
    mov  w27, w2                // prefix_len

    addr x1, str_kvs_open       // {"ok":true,"tuples":[
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0

    ldr  x24, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x24, x24, x9
    mov  w25, #0
    mov  w23, #0                // match_count
1:  mov  x9, #COW_KV_STRIDE
    mul  x10, x25, x9
    mov  x9, #COW_KV_OFF
    add  x10, x10, x9
    add  x10, x24, x10
    ldr  w11, [x10, #0]
    cbz  w11, 4f
    ldr  w12, [x10, #0x10]      // key_len
    cmp  w12, w27
    b.lo 4f
    cbz  w27, 2f
    add  x13, x10, #0x20
    mov  w14, #0
15: cmp  w14, w27
    b.hs 2f
    ldrb w15, [x13, w14, uxtw]
    ldrb w16, [x26, w14, uxtw]
    cmp  w15, w16
    b.ne 4f
    add  w14, w14, #1
    b    15b
2:  cbz  w23, 3f
    mov  w9, #','
    strb w9, [x22], #1
3:  add  w23, w23, #1
    str  x10, [sp, #-16]!
    addr x1, str_kvs_p1         // {"key":"
    mov  x0, x22
    bl   buf_puts
    ldr  x10, [sp]
    add  x1, x10, #0x20
    ldr  w2, [x10, #0x10]
    bl   buf_put_json_escaped
    addr x1, str_kvs_p2         // ","version":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  w1, [x10, #0x04]
    bl   buf_put_u64
    addr x1, str_kv_get2        // ,"value":"
    bl   buf_puts
    ldr  x10, [sp]
    ldr  w11, [x10, #0x08]
    ldr  w2,  [x10, #0x0C]
    mov  x9, #COW_DATA_OFF
    add  x12, x24, x9
    add  x1, x12, w11, uxtw
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4    // "}
    bl   buf_puts
    mov  x22, x0
    add  sp, sp, #16
4:  add  w25, w25, #1
    cmp  w25, #COW_KV_MAX
    b.lo 1b

    addr x1, str_kvs_tail       // ],"count":
    mov  x0, x22
    bl   buf_puts
    mov  w1, w23
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1

    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret

// ============================================================================
// Native Binary Machine-to-Machine Agent Capsule Protocol (`POST /_acp`)
// Zero ASCII, Zero JSON, Zero Shell: Fixed 64B Binary Header + Raw Payload
// ============================================================================
// Input:
//   x0 = body_ptr, w1 = body_len, x2 = out_ptr, w3 = is_tls
//   w4 = http_authed, w5 = http_ns_mask, w6 = http_rights
// Output: x0 = total HTTP response byte length at out_ptr
beacon_handle_acp_binary:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  x22, x0                // body_ptr
    mov  w23, w1                // body_len
    mov  x24, x2                // out_ptr
    str  w3, [sp, #72]          // is_tls
    mov  w25, w4                // cap_ok
    mov  w26, w5                // ns_mask
    mov  w27, w6                // rights

    add  x28, x24, #0x40000     // binary response frame buffer (64B header + payload)
    mov  x0, x28
    mov  x1, #64
    bl   mem_zero_bytes

    // Stamp response magic "ADMNTACP" = 0x504341544e4d4441
    movz x9, #0x4441
    movk x9, #0x4e4d, lsl #16
    movk x9, #0x4154, lsl #32
    movk x9, #0x5043, lsl #48
    str  x9, [x28, #0x00]

    cmp  w23, #64
    b.lo 80f
    ldur x10, [x22, #0x00]
    cmp  x10, x9
    cset w11, eq                // magic_ok
    str  w11, [sp, #76]

    // If HTTP Bearer was not set, check inline binary capability seal [body + 0x10..0x1F]
    cbnz w25, 1f
    ldur x12, [x22, #0x10]      // cap_meta
    cbz  x12, 1f
    str  x12, [sp, #80]
    mov  x0, x12
    ldr  x1, [x19, #ST_CAP_K0]
    ldr  x2, [x19, #ST_CAP_K1]
    invoke cap_compute_mac
    mov  x2, x0
    ldr  x0, [sp, #80]
    ldur x1, [x22, #0x18]       // cap_mac
    ldr  w3, [x19, #ST_CAP_EPOCH]
    invoke cap_verify
    cbz  x0, 1f
    mov  w25, #1
    ldr  x12, [sp, #80]
    ubfx x26, x12, #24, #8      // ns_mask
    and  w27, w12, #0xffff      // rights

1:  ldur w1, [x22, #0x08]       // opcode
    ldur x3, [x22, #0x38]       // payload_len
    sub  w9, w23, #64
    uxtw x9, w9
    cmp  x3, x9
    b.hi 80f                    // truncated binary payload -> 400
    str  w1, [sp, #84]          // opcode
    str  w3, [sp, #88]          // payload_len

    ldr  w0, [sp, #76]          // magic_ok
    mov  w2, w25                // cap_ok
    invoke acp_frame_decide
    cmp  w0, #200
    b.ne 85f

    ldr  w9, [sp, #84]          // opcode (1..6)
    cmp  w9, #1
    b.eq 10f
    cmp  w9, #2
    b.eq 20f
    cmp  w9, #3
    b.eq 30f
    cmp  w9, #4
    b.eq 40f
    cmp  w9, #5
    b.eq 50f
    b    60f

10: // Opcode 1: STATE_VEC -> 48B binary machine telemetry vector
    ldr  x9,  [x19, #ST_HTTP_REQS]
    str  x9,  [x28, #0x40]
    ldr  x9,  [x19, #ST_TLS_HANDSHAKES]
    str  x9,  [x28, #0x48]
    ldr  x9,  [x19, #ST_FAULT_ISOLATIONS]
    str  x9,  [x28, #0x50]
    ldr  x9,  [x19, #ST_FW_DROPS]
    str  x9,  [x28, #0x58]
    add  x11, x19, #ST_TLS_ED25519_PUB
    ldp  x9, x10, [x11, #0]
    stp  x9, x10, [x28, #0x60]
    ldr  x1, [x19, #ST_AUDIT_CHAIN]
    mov  w0, #200
    mov  w2, #48
    b    70f

20: // Opcode 2: KV_GET_BIN (requires /kv bit 1 & READ bit 0)
    tbz  w26, #1, 84f
    tbz  w27, #0, 83f
    ldr  w2, [sp, #88]          // key_len == payload_len
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    add  x1, x22, #64
    bl   kv_find_entry
    cbz  x0, 84f
    ldr  w9,  [x0, #0x04]       // version
    ldr  w10, [x0, #0x08]       // val_off
    ldr  w11, [x0, #0x0C]       // val_len
    stp  w9, w11, [sp, #96]
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x13, #WS_LIVE_COW_OFF
    add  x12, x12, x13
    mov  x13, #COW_DATA_OFF
    add  x12, x12, x13
    add  x1, x12, w10, uxtw
    add  x0, x28, #64
    uxtw x2, w11
    bl   mem_copy_bytes
    ldp  w1, w2, [sp, #96]
    mov  w0, #200
    b    70f

30: // Opcode 3: KV_PUT_CAS_BIN (requires /kv bit 1 & WRITE bit 1)
    tbz  w26, #1, 84f
    tbz  w27, #1, 83f
    ldur x9,  [x22, #0x20]      // arg0 = key_len
    ldr  w10, [sp, #88]         // payload_len
    cmp  x9, x10
    b.hi 80f
    sub  w3, w10, w9            // val_len
    add  x0, x22, #64           // key_ptr
    mov  w1, w9                 // key_len
    add  x2, x0, w9, uxtw       // val_ptr
    ldur w11, [x22, #0x0C]      // flags: bit0=commit, bits[2:1]=cas_mode
    ubfx w4, w11, #1, #2
    ldur x12, [x22, #0x28]      // arg1 = expected_ver
    mov  w5, w12
    str  w11, [sp, #96]
    bl   kv_put_tx
    stp  w0, w1, [sp, #100]
    cmp  w0, #200
    b.eq 31f
    cmp  w0, #201
    b.ne 32f
31: ldr  w11, [sp, #96]
    tbz  w11, #0, 32f
    bl   storage_commit_staged
32: addr x0, str_aud_acp_kv
    mov  w1, #14
    ldr  w2, [sp, #100]
    bl   audit_record_event
    ldp  w0, w1, [sp, #100]
    mov  w2, #0
    b    70f

40: // Opcode 4: RCPU_EVAL_BIN (requires /srv bit 5 & EXEC bit 2)
    tbz  w26, #5, 84f
    tbz  w27, #2, 83f
    ldur x0, [x22, #0x20]       // arg0 = handler_op (1..7)
    ldur x1, [x22, #0x28]       // arg1 = req_param
    mov  x2, #0
    ldr  w9, [sp, #88]
    cmp  w9, #8
    b.lo 41f
    ldur x2, [x22, #64]         // optional 64-bit state operand in payload
41: invoke app_exec_node
    mov  x1, x0
    mov  w0, #200
    mov  w2, #0
    b    70f

50: // Opcode 5: FACTOTUM_SIGN_BIN (requires /factotum bit 3)
    tbz  w26, #3, 84f
    ldr  w2, [sp, #88]          // msg_len
    mov  w0, #2                 // SIGN_ED25519
    mov  w1, w25
    invoke factotum_decide
    cmp  w0, #200
    b.ne 85f
    mov  x12, #ST_TLS_ED25519_EXP
    add  x0, x19, x12
    add  x1, x19, #ST_TLS_ED25519_PUB
    add  x2, x22, #64
    ldr  w3, [sp, #88]
    uxtw x3, w3
    add  x4, x28, #64           // write 64B raw Ed25519 signature into frame payload
    bl   crypto_ed25519_sign
    addr x0, str_aud_acp_sig
    mov  w1, #17
    mov  w2, #200
    bl   audit_record_event
    mov  w0, #200
    mov  x1, #64
    mov  w2, #64
    b    70f

60: // Opcode 6: COMMIT_MERKLE (requires COMMIT bit 3)
    tbz  w27, #3, 83f
    bl   storage_commit_staged
    cbz  x0, 86f
    addr x0, str_aud_acp_cmt
    mov  w1, #17
    mov  w2, #200
    bl   audit_record_event
    mov  w0, #200
    ubfx x1, x21, #32, #15      // committed generation
    mov  w2, #0
    b    70f

80: mov  w0, #400
    b    85f
83: mov  w0, #403
    b    85f
84: mov  w0, #404
    b    85f
86: mov  w0, #500
85: mov  x1, #0
    mov  w2, #0

70: // Finalize 64B binary ACP response header:
    // +0x08 status_u32, +0x0C result_len_u32, +0x10 x21 exec_state, +0x18 result_u64, +0x20 32B SHA-256 Merkle root
    str  w0,  [x28, #0x08]
    str  w2,  [x28, #0x0C]
    str  x21, [x28, #0x10]
    str  x1,  [x28, #0x18]
    stp  w0, w2, [sp, #96]

    add  x0, x28, #0x20
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x1, x9, x10
    add  x1, x1, #0x80
    mov  x2, #32
    bl   mem_copy_bytes

    ldr  w0, [sp, #96]          // status
    mov  x1, #1
    mov  x2, #1
    ldr  w3, [sp, #72]          // is_tls
    invoke beacon_headers
    mov  x3, x0
    ldr  w0, [sp, #96]
    mov  x1, #29
    mov  x2, #1
    invoke beacon_reply_pack
    mov  x1, x0
    mov  x0, x24
    addr x2, str_mime_bin
    ldr  w9, [sp, #100]         // result_len
    add  x3, x9, #64            // total binary body = 64 + result_len
    str  w3, [sp, #104]
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    mov  x1, x28
    ldr  w2, [sp, #104]
    bl   buf_putn
    sub  x0, x0, x24

    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

// Apply JSON configuration body (x0=body, w1=len): csp_strict, cache_mode, rotate_token, firewall_enabled, acme_token, acme_key_auth
// Only the root token may replace the root token. A delegated seal that sends rotate_token gets w0 = -1 and nothing is applied.
apply_config_body:
    sub  sp, sp, #304
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    mov  w24, #0                // mask
    mov  w25, #0                // vals

    ldr  w9, [x19, #ST_CALLER_ROOT]
    cbnz w9, 5f
    mov  x0, x22
    mov  w1, w23
    addr x2, str_jkey_rot
    mov  w3, #14
    add  x4, sp, #48
    mov  w5, #96
    bl   json_extract_str
    cmn  x0, #1
    b.eq 5f
    mov  w0, #-1
    b    6f

5:  mov  x0, x22
    mov  w1, w23
    addr x2, str_jkey_csp
    mov  w3, #12
    bl   json_extract_int
    cmn  x0, #1
    b.eq 1f
    orr  w24, w24, #1
    and  w0, w0, #1
    orr  w25, w25, w0

1:  mov  x0, x22
    mov  w1, w23
    addr x2, str_jkey_cache
    mov  w3, #12
    bl   json_extract_int
    cmn  x0, #1
    b.eq 2f
    orr  w24, w24, #2
    and  w0, w0, #3
    orr  w25, w25, w0, lsl #1

2:  mov  x0, x22
    mov  w1, w23
    addr x2, str_jkey_fw_en
    mov  w3, #18
    bl   json_extract_int
    cmn  x0, #1
    b.eq 25f
    orr  w24, w24, #8
    and  w0, w0, #1
    orr  w25, w25, w0, lsl #3

25: mov  x0, x22
    mov  w1, w23
    addr x2, str_jkey_rot
    mov  w3, #14
    add  x4, sp, #48
    mov  w5, #96
    bl   json_extract_str
    cmn  x0, #1
    b.eq 3f
    cmp  w0, #8
    b.lo 3f
    mov  w1, w0
    add  x0, sp, #48
    bl   hash_token_128
    str  x0, [x19, #ST_TOK_LO]
    str  x1, [x19, #ST_TOK_HI]
    mov  w9, #1
    str  w9, [x19, #ST_AUTH_READY]
    orr  w24, w24, #4

3:  // Optional ACME HTTP-01 challenge registration ("acme_token" + "acme_key_auth")
    mov  x0, x22
    mov  w1, w23
    addr x2, str_jkey_acme_tok
    mov  w3, #12
    mov  x9, #ST_ACME_TOK_STR
    add  x4, x19, x9
    mov  w5, #120
    bl   json_extract_str
    cmn  x0, #1
    b.eq 4f
    mov  x9, #ST_ACME_TOK_LEN
    str  w0, [x19, x9]
    mov  x0, x22
    mov  w1, w23
    addr x2, str_jkey_acme_val
    mov  w3, #15
    mov  x9, #ST_ACME_VAL_STR
    add  x4, x19, x9
    mov  w5, #250
    bl   json_extract_str
    cmn  x0, #1
    b.eq 4f
    mov  x9, #ST_ACME_VAL_LEN
    str  w0, [x19, x9]

4:  mov  x0, x21
    mov  w1, w24
    mov  w2, w25
    invoke sys_apply_config
    mov  x21, x0
    mov  w0, w24
6:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #304
    ret

// ============================================================================
// Main Beacon v2 + REST + 16-Tool MCP v2 HTTP/HTTPS Handler
// Input: x0 = req_ptr, w1 = req_len, x2 = out_ptr, w3 = is_tls (0=:80, 1=:443)
// Output: x0 = total HTTP response byte length at out_ptr
// ============================================================================

beacon_handle_http:
    sub  sp, sp, #800
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  x22, x0                // req_ptr
    mov  w23, w1                // req_len
    mov  x24, x2                // out_ptr
    and  w3, w3, #1
    str  w3, [sp, #768]          // is_tls (0 or 1)

    ldr  x9, [x19, #ST_HTTP_REQS]
    add  x9, x9, #1
    str  x9, [x19, #ST_HTTP_REQS]

    mov  x0, x22
    mov  w1, w23
    bl   find_header_end
    cbz  x0, 900f
    mov  w25, w0                // hdr_end_off
    add  x26, x22, w25, uxtw    // body_ptr
    sub  w27, w23, w25          // body_len

    mov  x0, x22
    mov  w1, w25
    addr x2, str_hdr_clen
    mov  w3, #17
    bl   find_header_ci
    cbz  x0, 1f
    add  x1, x22, w25, uxtw
    bl   parse_u64_dec
    cmp  x0, x27
    csel w27, w0, w27, lo
1:
    // Parse HTTP Method (1=GET 2=HEAD 3=POST 4=PUT 5=DELETE 6=OPTIONS)
    mov  w28, #0
    ldrb w9,  [x22, #0]
    ldrb w10, [x22, #1]
    ldrb w11, [x22, #2]
    ldrb w12, [x22, #3]
    cmp  w9, #'G'
    b.ne 11f
    cmp  w10, #'E'
    b.ne 16f
    cmp  w11, #'T'
    b.ne 16f
    cmp  w12, #' '
    b.ne 16f
    mov  w28, #1
    add  x13, x22, #4
    b    17f
11: cmp  w9, #'H'
    b.ne 12f
    cmp  w10, #'E'
    b.ne 16f
    ldrb w13, [x22, #4]
    cmp  w13, #' '
    b.ne 16f
    mov  w28, #2
    add  x13, x22, #5
    b    17f
12: cmp  w9, #'P'
    b.ne 14f
    cmp  w10, #'O'
    b.ne 13f
    ldrb w13, [x22, #4]
    cmp  w13, #' '
    b.ne 16f
    mov  w28, #3
    add  x13, x22, #5
    b    17f
13: cmp  w10, #'U'
    b.ne 16f
    cmp  w11, #'T'
    b.ne 16f
    cmp  w12, #' '
    b.ne 16f
    mov  w28, #4
    add  x13, x22, #4
    b    17f
14: cmp  w9, #'D'
    b.ne 15f
    ldrb w13, [x22, #6]
    cmp  w13, #' '
    b.ne 16f
    mov  w28, #5
    add  x13, x22, #7
    b    17f
15: cmp  w9, #'O'
    b.ne 16f
    ldrb w13, [x22, #7]
    cmp  w13, #' '
    b.ne 16f
    mov  w28, #6
    add  x13, x22, #8
    b    17f
16: mov  x13, x22
161:add  x14, x22, w25, uxtw
    cmp  x13, x14
    b.hs 900f
    ldrb w9, [x13], #1
    cmp  w9, #' '
    b.ne 161b

17: // Extract raw path into [sp + 128 .. 271] & optional query string into [sp + 464 .. 527]
    ldrb w9, [x13]
    cmp  w9, #'/'
    b.ne 900f
    add  x14, sp, #128
    mov  w15, #0
    add  x16, x22, w25, uxtw
    strb wzr, [sp, #464]
    str  wzr, [sp, #104]        // query_len
18: cmp  x13, x16
    b.hs 19f
    ldrb w9, [x13], #1
    cmp  w9, #' '
    b.eq 19f
    cmp  w9, #13
    b.ls 19f
    cmp  w9, #'?'
    b.eq 185f
    cmp  w15, #140
    b.hs 900f
    strb w9, [x14, w15, uxtw]
    add  w15, w15, #1
    b    18b
185:// Capture query string up to space / CR (max 60 chars)
    add  x10, sp, #464
    mov  w11, #0
186:cmp  x13, x16
    b.hs 187f
    ldrb w9, [x13], #1
    cmp  w9, #' '
    b.eq 187f
    cmp  w9, #13
    b.ls 187f
    cmp  w11, #60
    b.hs 187f
    strb w9, [x10, w11, uxtw]
    add  w11, w11, #1
    b    186b
187:strb wzr, [x10, w11, uxtw]
    str  w11, [sp, #104]        // query_len

19: strb wzr, [x14, w15, uxtw]
    str  w15, [sp, #72]         // raw_path_len

    // Classify HTTP Host: header into host_kind (0=ip/local/adamant, 1=baifai.dev, 2=www.baifai.dev, 3=foreign)
    mov  x0, x22
    mov  w1, w25
    add  x2, sp, #640
    bl   classify_http_host
    str  w0, [sp, #704]         // host_kind

    // Check if path starts with "/.well-known/acme-challenge/" (28 chars, len >= 29)
    mov  w14, #0
    ldr  w15, [sp, #72]
    cmp  w15, #29
    b.lo 192f
    add  x0, sp, #128
    mov  w1, #28
    addr x2, str_prefix_acme
    mov  w3, #28
    bl   find_substr
    cmp  x0, #0
    cset w14, ne
192:str  w14, [sp, #708]        // is_acme_http01 (0/1)

    // Foreign Host header on baifai.dev build -> 404 Not Found
    ldr  w9, [sp, #704]
    cmp  w9, #3
    b.ne 193f
    mov  x0, #404
    mov  x1, #0
    mov  x2, #1
    ldr  w3, [sp, #768]
    invoke beacon_headers
    mov  x3, x0
    mov  x0, #404
    mov  x1, #3
    mov  x2, #1
    invoke beacon_reply_pack
    mov  x23, x0
    b    374f

193:// Evaluate canonical Host & HTTPS redirect policy via verified BAIFAI bf_beacon_host_redirect!
    ldr  w0, [sp, #704]         // host_kind (0, 1, or 2)
    ldr  w1, [sp, #768]          // is_tls (0/1)
    ldr  w2, [sp, #708]         // is_acme_http01 (0/1)
    invoke beacon_host_redirect
    cbz  w0, 195f

    // Build canonical Location: https://baifai.dev<raw_path>[?<query>] in WS_HTTP_TX_OFF scratch
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_HTTP_TX_OFF
    add  x11, x9, x10
    str  x11, [sp, #712]
    mov  x0, x11
    addr x1, str_https_baifai
    bl   buf_puts
    add  x1, sp, #128
    ldr  w2, [sp, #72]
    bl   buf_putn
    ldr  w2, [sp, #104]
    cbz  w2, 194f
    mov  w9, #'?'
    strb w9, [x0], #1
    add  x1, sp, #464
    bl   buf_putn
194:ldr  x11, [sp, #712]
    sub  w6, w0, w11
    str  w6, [sp, #720]
    mov  x0, #301
    mov  x1, #1
    mov  x2, #0
    ldr  w3, [sp, #768]
    invoke beacon_headers
    mov  x3, x0
    mov  x0, #301
    mov  x1, #2
    mov  x2, #0
    invoke beacon_reply_pack
    mov  x1, x0
    mov  x0, x24
    mov  x2, #0
    mov  x3, #0
    mov  x4, #0
    ldr  x5, [sp, #712]
    ldr  w6, [sp, #720]
    bl   write_http_headers
    b    999f

195:// Evaluate Bearer / Factotum Capability Seal via BAIFAI bf_beacon_auth & bf_cap_verify
    mov  x0, x22
    mov  w1, w25
    bl   check_http_bearer
    str  w0, [sp, #76]          // authed (0/1)
    str  w1, [sp, #544]         // caller_ns_mask (0..255)
    str  w2, [sp, #548]         // caller_rights (0..65535)

    // Route 0: Native Binary Agent Capsule Protocol ("/_acp" — zero human text!)
    cmp  w28, #3                // POST
    b.ne 05f
    add  x0, sp, #128
    addr x1, str_path_acp
    bl   str_eq
    cbz  w0, 05f
    mov  x0, x26                // body_ptr
    mov  w1, w27                // body_len
    mov  x2, x24                // out_ptr
    ldr  w3, [sp, #768]          // is_tls
    ldr  w4, [sp, #76]          // authed
    ldr  w5, [sp, #544]         // caller_ns_mask
    ldr  w6, [sp, #548]         // caller_rights
    bl   beacon_handle_acp_binary
    add  x0, x24, x0
    b    999f

05: // Route 1: "/mcp"
    add  x0, sp, #128
    addr x1, str_path_mcp
    bl   str_eq
    cbnz w0, 500f

    // Route 2: "/_adamant/" (10 chars) or "/_baifai/" (9 chars)
    ldr  w15, [sp, #72]
    cmp  w15, #10
    b.lo 20f
    add  x0, sp, #128
    mov  w1, #10
    addr x2, str_prefix_adamant
    mov  w3, #10
    bl   find_substr
    cbz  x0, 20f
    mov  w9, #10
    str  w9, [sp, #108]         // admin prefix len = 10
    b    400f
20: ldr  w15, [sp, #72]
    cmp  w15, #9
    b.lo 300f
    add  x0, sp, #128
    mov  w1, #9
    addr x2, str_prefix_baifai
    mov  w3, #9
    bl   find_substr
    cbz  x0, 300f
    mov  w9, #9
    str  w9, [sp, #108]         // admin prefix len = 9
    b    400f

// ============================================================================
// Public Static, Discovery, ACME, /metrics & Dynamic /api/* Router
// ============================================================================
300:str  xzr, [sp, #80]         // matched inode ptr
    str  wzr, [sp, #88]         // disc_kind (0=static, 1=json, 2=llms, 3=metrics, 4=acme, 5=api)

    // Check discovery / special routes
    add  x0, sp, #128
    addr x1, str_path_wk_adamant
    bl   str_eq
    cbnz w0, 301f
    add  x0, sp, #128
    addr x1, str_path_wk_baifai
    bl   str_eq
    cbz  w0, 302f
301:mov  w9, #1
    str  w9, [sp, #88]
    b    310f
302:add  x0, sp, #128
    addr x1, str_path_llms
    bl   str_eq
    cbz  w0, 303f
    // Prefer /llms.txt from Live CoW Volume when present (e.g. baifai.dev/llms.txt)
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    addr x1, str_path_llms
    mov  w2, #9
    bl   cow_find_inode
    cbnz x0, 310f
    mov  w9, #2
    str  w9, [sp, #88]
    b    310f
303:add  x0, sp, #128
    addr x1, str_path_metrics
    bl   str_eq
    cbz  w0, 304f
    mov  w9, #3
    str  w9, [sp, #88]
    b    310f
304:// Check "/.well-known/acme-challenge/" (28 chars)
    ldr  w15, [sp, #72]
    cmp  w15, #29
    b.lo 305f
    add  x0, sp, #128
    mov  w1, #28
    addr x2, str_prefix_acme
    mov  w3, #28
    bl   find_substr
    cbz  x0, 305f
    mov  w9, #4
    str  w9, [sp, #88]
    b    310f
305:// Check "/api/" prefix (5 chars)
    ldr  w15, [sp, #72]
    cmp  w15, #6
    b.lo 310f
    add  x0, sp, #128
    mov  w1, #5
    addr x2, str_prefix_api
    mov  w3, #5
    bl   find_substr
    cbz  x0, 310f
    mov  w9, #5
    str  w9, [sp, #88]

310:add  x0, sp, #128
    addr x1, str_path_404
    bl   str_eq
    lsl  w9, w0, #2             // bit 2 = is_404_path
    ldr  w10, [sp, #768]         // is_tls
    orr  w9, w9, w10, lsl #5    // bit 5 = is_tls!
    str  w9, [sp, #96]          // lookup_flags

    // Normalized static lookup path at [sp + 288 .. 447]
    add  x0, sp, #288
    add  x1, sp, #128
    ldr  w2, [sp, #72]
    bl   buf_putn
    ldr  w15, [sp, #72]
    add  x14, sp, #128
    sub  w9, w15, #1
    ldrb w10, [x14, w9, uxtw]
    cmp  w10, #'/'
    b.ne 330f
    addr x1, str_index_html
    bl   buf_puts
330:strb wzr, [x0]
    add  x1, sp, #288
    sub  w2, w0, w1

    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    bl   cow_find_inode
    cbz  x0, 340f
    str  x0, [sp, #80]
    ldr  w9, [sp, #96]
    orr  w9, w9, #1             // bit 0 = exact_hit
    str  w9, [sp, #96]
    b    360f

340:ldr  w15, [sp, #72]
    add  x14, sp, #128
    sub  w9, w15, #1
    ldrb w10, [x14, w9, uxtw]
    cmp  w10, #'/'
    b.eq 360f
    add  x0, sp, #288
    mov  x1, x14
    mov  w2, w15
    bl   buf_putn
    addr x1, str_slash_index
    bl   buf_puts
    strb wzr, [x0]
    add  x1, sp, #288
    sub  w2, w0, w1
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    bl   cow_find_inode
    cbz  x0, 360f
    ldr  w9, [sp, #96]
    orr  w9, w9, #2             // bit 1 = dir_hit (301)
    str  w9, [sp, #96]

360:mov  w0, #0
    ldr  x10, [sp, #80]
    cbz  x10, 370f
    ldr  x2, [x10, #0x10]
    mov  x0, x22
    mov  w1, w25
    bl   check_if_none_match
370:ldr  w1, [sp, #96]
    and  w0, w0, #1
    orr  w1, w1, w0, lsl #4     // bit 4 = etag_eq
    mov  w0, w28                // method
    ldr  w2, [sp, #88]          // disc_kind
    invoke beacon_route_public
    mov  x23, x0                // reply_word

    ubfx x9, x23, #16, #8       // action_code
    cmp  w9, #1
    b.eq 380f                   // STATIC_ASSET
    cmp  w9, #2
    b.eq 385f                   // STATIC_REDIRECT 301
    cmp  w9, #4
    b.eq 390f                   // DISCOVERY_JSON
    cmp  w9, #5
    b.eq 391f                   // DISCOVERY_LLMS
    cmp  w9, #6
    b.eq 392f                   // METRICS (/metrics)
    cmp  w9, #7
    b.eq 393f                   // ACME HTTP-01
    cmp  w9, #8
    b.eq 394f                   // DYNAMIC /api/* MICROSERVICE
    cmp  w9, #19
    b.eq 398f                   // 204 OPTIONS
    cmp  w9, #30
    b.eq 398f                   // 405

374:// Action 3: STATIC_404 -> serve custom /404.html from Live CoW Volume if present
    mov  x9, #404
    bfi  x23, x9, #0, #16
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    addr x1, str_path_404
    mov  w2, #9
    bl   cow_find_inode
    cbz  x0, 375f
    str  x0, [sp, #80]
    ldr  w3, [x0, #0x0C]
    mov  x0, x24
    mov  x1, x23
    addr x2, str_mime_html
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    ubfx x9, x23, #24, #1
    cbz  w9, 999f
    ldr  x10, [sp, #80]
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x12, x12, x9
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    ldr  w11, [x10, #0x08]
    add  x1, x12, w11, uxtw
    ldr  w2, [x10, #0x0C]
    bl   buf_putn
    b    999f
375:addr x1, str_fallback_404
    add  x0, x24, #0x40000
    bl   buf_puts
    add  x10, x24, #0x40000
    sub  x3, x0, x10
    str  x3, [sp, #80]
    mov  x0, x24
    mov  x1, x23
    addr x2, str_mime_txt
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    ubfx x9, x23, #24, #1
    cbz  w9, 999f
    add  x1, x24, #0x40000
    ldr  w2, [sp, #80]
    bl   buf_putn
    b    999f

380:// STATIC_ASSET (200, 206, 304, or 416)
    ldr  x10, [sp, #80]
    ldr  w0, [x10, #0x04]
    bl   mime_str_ptr
    str  x0, [sp, #712]         // mime_str_ptr

    // Check RFC 9110 Range: bytes=... on 200 GET static hits via BAIFAI bf_beacon_range_decide!
    ubfx x9, x23, #0, #16
    cmp  w9, #200
    b.ne 381f
    cmp  w28, #1                // HTTP GET only
    b.ne 381f
    mov  x0, x22
    mov  w1, w25
    bl   parse_http_range       // w0 = range_mode (0..4), x1 = r_a, x2 = r_b
    cbz  w0, 381f
    mov  x3, x2
    mov  x2, x1
    mov  w1, w0
    ldr  x10, [sp, #80]
    ldr  w0, [x10, #0x0C]       // file_len
    invoke beacon_range_decide
    and  w9, w0, #0xffff        // 206 or 416
    cmp  w9, #416
    b.eq 383f
    // 206 Partial Content: slice_start = bits[16:40], slice_len = bits[40:64]
    ubfx x11, x0, #16, #24
    ubfx x12, x0, #40, #24
    str  x11, [sp, #720]        // slice_start
    str  x12, [sp, #728]        // slice_len
    mov  x9, #206
    bfi  x23, x9, #0, #16
    // Format "bytes <start>-<end>/<total>" at [sp + 640]
    add  x0, sp, #640
    addr x1, str_bytes_sp
    bl   buf_puts
    ldr  x1, [sp, #720]
    bl   buf_put_u64
    mov  w9, #'-'
    strb w9, [x0], #1
    ldr  x11, [sp, #720]
    ldr  x12, [sp, #728]
    add  x1, x11, x12
    sub  x1, x1, #1
    bl   buf_put_u64
    mov  w9, #'/'
    strb w9, [x0], #1
    ldr  x10, [sp, #80]
    ldr  w1, [x10, #0x0C]
    bl   buf_put_u64
    add  x5, sp, #640
    sub  w6, w0, w5
    ldr  x10, [sp, #80]
    ldr  x4, [x10, #0x10]       // ETag
    ldr  x2, [sp, #712]         // mime
    ldr  x3, [sp, #728]         // slice_len
    mov  x0, x24
    mov  x1, x23
    bl   write_http_headers
    ldr  x10, [sp, #80]
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x12, x12, x9
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    ldr  w11, [x10, #0x08]
    ldr  x13, [sp, #720]        // slice_start
    add  x1, x12, w11, uxtw
    add  x1, x1, x13
    ldr  w2, [sp, #728]         // slice_len
    bl   buf_putn
    b    999f

383:// 416 Range Not Satisfiable: format "bytes */<total>" at [sp + 640]
    mov  x9, #416
    bfi  x23, x9, #0, #16
    add  x0, sp, #640
    addr x1, str_bytes_star
    bl   buf_puts
    ldr  x10, [sp, #80]
    ldr  w1, [x10, #0x0C]
    bl   buf_put_u64
    add  x5, sp, #640
    sub  w6, w0, w5
    mov  x0, x24
    mov  x1, x23
    mov  x2, #0
    mov  x3, #0
    mov  x4, #0
    bl   write_http_headers
    b    999f

381:ldr  x2, [sp, #712]
    ldr  x10, [sp, #80]
    ubfx x9, x23, #0, #16
    ldr  w3, [x10, #0x0C]
    cmp  w9, #304
    csel w3, wzr, w3, eq
    ldr  x4, [x10, #0x10]
    mov  x0, x24
    mov  x1, x23
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    ubfx x9, x23, #24, #1
    cbz  w9, 999f
    ldr  x10, [sp, #80]
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x12, x12, x9
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    ldr  w11, [x10, #0x08]
    add  x1, x12, w11, uxtw
    ldr  w2, [x10, #0x0C]
    bl   buf_putn
    b    999f

385:// STATIC_REDIRECT 301 (<raw_path>/[?<query>])
    add  x0, sp, #288
    add  x1, sp, #128
    ldr  w2, [sp, #72]
    bl   buf_putn
    mov  w9, #'/'
    strb w9, [x0], #1
    ldr  w2, [sp, #104]
    cbz  w2, 386f
    mov  w9, #'?'
    strb w9, [x0], #1
    add  x1, sp, #464
    bl   buf_putn
386:add  x5, sp, #288
    sub  w6, w0, w5
    mov  x0, x24
    mov  x1, x23
    mov  x2, #0
    mov  x3, #0
    mov  x4, #0
    bl   write_http_headers
    b    999f

390:// DISCOVERY_JSON (/.well-known/adamant.json & /.well-known/baifai.json)
    addr x1, str_disc_json
    addr x2, str_mime_json
    b    396f
391:// DISCOVERY_LLMS (/llms.txt)
    addr x1, str_disc_llms
    addr x2, str_mime_txt
396:str  x2, [sp, #88]
    add  x0, x24, #0x40000
    bl   buf_puts
    b    397f

392:// METRICS (/metrics Prometheus / OpenTelemetry exposition)
    addr x2, str_mime_txt
    str  x2, [sp, #88]
    add  x0, x24, #0x40000
    bl   format_metrics_text
    b    397f

393:// ACME HTTP-01 (/.well-known/acme-challenge/<tok>)
    mov  x9, #ST_ACME_TOK_LEN
    ldr  w10, [x19, x9]
    cbz  w10, 374b
    add  x0, sp, #(128 + 28)
    mov  x9, #ST_ACME_TOK_STR
    add  x1, x19, x9
    bl   str_eq
    cbz  w0, 374b
    addr x2, str_mime_txt
    str  x2, [sp, #88]
    add  x0, x24, #0x40000
    mov  x9, #ST_ACME_VAL_STR
    add  x1, x19, x9
    mov  x9, #ST_ACME_VAL_LEN
    ldr  w2, [x19, x9]
    bl   buf_putn
    b    397f

394:// DYNAMIC PROOF-CARRYING BAIFAI MICROSERVICE (/api/<service>)
    // Parse optional param=<N> or JSON "param":<N> and fault=<0|1>
    mov  x12, #0                // param
    mov  w13, #0                // fault_probe
    ldr  w1, [sp, #104]         // query_len
    cbz  w1, 3942f
    add  x0, sp, #464
    addr x2, str_q_param
    mov  w3, #6                 // "param="
    bl   find_substr
    cbz  x0, 3941f
    add  x1, sp, #464
    ldr  w9, [sp, #104]
    add  x1, x1, w9, uxtw
    bl   parse_u64_dec
    mov  x12, x0
3941:add x0, sp, #464
    ldr  w1, [sp, #104]
    addr x2, str_q_fault
    mov  w3, #7                 // "fault=1" (7 chars)
    str  x12, [sp, #112]
    bl   find_substr
    ldr  x12, [sp, #112]
    cmp  x0, #0
    cset w13, ne
    b    3943f
3942:cbz w27, 3943f
    str  w13, [sp, #112]
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_param
    mov  w3, #7
    bl   json_extract_int
    ldr  w13, [sp, #112]
    cmn  x0, #1
    csel x12, xzr, x0, eq

3943:add x0, sp, #128
    ldr  w1, [sp, #72]
    mov  x2, x12
    mov  w3, w13
    bl   svc_execute_sandboxed
    cbz  w0, 374b               // undeployed route -> 404
    cmp  w0, #500
    b.eq 3945f

    // 200 OK JSON response: {"ok":true,"service":"...","result":<x1>,"kv_version":<w2>}
    stp  x1, x2, [sp, #112]
    addr x2, str_mime_json
    str  x2, [sp, #88]
    add  x0, x24, #0x40000
    addr x1, str_svc_ok1        // {"ok":true,"service":"
    bl   buf_puts
    add  x1, sp, #128
    ldr  w2, [sp, #72]
    bl   buf_put_json_escaped
    addr x1, str_svc_ok2        // ","result":
    bl   buf_puts
    ldr  x1, [sp, #112]
    bl   buf_put_u64
    addr x1, str_svc_ok3        // ,"kv_version":
    bl   buf_puts
    ldr  w1, [sp, #120]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    397f

3945:// 500 Fault Isolated JSON response!
    mov  x9, #500
    bfi  x23, x9, #0, #16
    addr x2, str_mime_json
    str  x2, [sp, #88]
    add  x0, x24, #0x40000
    addr x1, str_svc_flt1       // {"ok":false,"error":"worker_fault_isolated","fault_isolations":
    bl   buf_puts
    ldr  x1, [x19, #ST_FAULT_ISOLATIONS]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1

397:add  x10, x24, #0x40000
    sub  x3, x0, x10
    str  x3, [sp, #80]
    ldr  x2, [sp, #88]
    mov  x0, x24
    mov  x1, x23
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    ubfx x9, x23, #24, #1
    cbz  w9, 999f
    add  x1, x24, #0x40000
    ldr  w2, [sp, #80]
    bl   buf_putn
    b    999f

398:mov  x0, x24
    mov  x1, x23
    mov  x2, #0
    mov  x3, #0
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    b    999f

// ============================================================================
// REST Control Plane (`/_adamant/*` & `/_baifai/*`, routed by bf_admin_route_v2)
// ============================================================================
400:mov  x14, x0                // pointer right after "/_adamant/" or "/_baifai/"
    mov  w15, #0                // sub_id (0=unknown, 1=health, 2=status, 3=site/*, 4=config, 5=commit, 6=rollback, 7=kv/*, 8=service/*, 9=power)
    mov  x0, x14
    addr x1, str_sub_health
    bl   str_eq
    cbz  w0, 401f
    mov  w15, #1
    b    410f
401:mov  x0, x14
    addr x1, str_sub_status
    bl   str_eq
    cbz  w0, 402f
    mov  w15, #2
    b    410f
402:mov  x0, x14
    addr x1, str_sub_config
    bl   str_eq
    cbz  w0, 403f
    mov  w15, #4
    b    410f
403:mov  x0, x14
    addr x1, str_sub_commit
    bl   str_eq
    cbz  w0, 404f
    mov  w15, #5
    b    410f
404:mov  x0, x14
    addr x1, str_sub_rollback
    bl   str_eq
    cbz  w0, 405f
    mov  w15, #6
    b    410f
405:mov  x0, x14
    addr x1, str_sub_power
    bl   str_eq
    cbz  w0, 406f
    mov  w15, #9
    b    410f
406:// Check "site/" (5 chars)
    ldrb w9, [x14, #0]
    cmp  w9, #'s'
    b.ne 407f
    ldrb w9, [x14, #1]
    cmp  w9, #'i'
    b.ne 410f
    ldrb w9, [x14, #2]
    cmp  w9, #'t'
    b.ne 410f
    ldrb w9, [x14, #3]
    cmp  w9, #'e'
    b.ne 410f
    ldrb w9, [x14, #4]
    cmp  w9, #'/'
    b.ne 410f
    mov  w15, #3
    b    410f
407:// Check "kv/" (3 chars)
    cmp  w9, #'k'
    b.ne 410f
    ldrb w9, [x14, #1]
    cmp  w9, #'v'
    b.ne 410f
    ldrb w9, [x14, #2]
    cmp  w9, #'/'
    b.ne 410f
    mov  w15, #7

410:mov  w0, w15
    mov  w1, w28                // method
    ldr  w2, [sp, #76]          // authed
    ldr  w3, [sp, #768]          // is_tls
    invoke admin_route_v2
    mov  x23, x0
    ubfx x9, x23, #16, #8

    cmp  w9, #10
    b.eq 420f                   // HEALTH
    cmp  w9, #11
    b.eq 425f                   // 401

    // Apply the MCP capability gate (bf_agent_tool_decide) to the equivalent REST action.
    mov  w0, #0
    cmp  w9, #12                // STATUS (with catalogs) -> list_files
    mov  w10, #6
    csel w0, w10, w0, eq
    cmp  w9, #13                // PUT_FILE
    mov  w10, #8
    csel w0, w10, w0, eq
    cmp  w9, #14                // DEL_FILE
    mov  w10, #9
    csel w0, w10, w0, eq
    cmp  w9, #15                // GET_FILE
    mov  w10, #7
    csel w0, w10, w0, eq
    cmp  w9, #16                // CONFIG
    mov  w10, #10
    csel w0, w10, w0, eq
    cmp  w9, #17                // COMMIT
    mov  w10, #11
    csel w0, w10, w0, eq
    cmp  w9, #18                // ROLLBACK
    mov  w10, #12
    csel w0, w10, w0, eq
    cmp  w9, #25                // KV PUT
    mov  w10, #16
    csel w0, w10, w0, eq
    cmp  w9, #26                // KV GET
    mov  w10, #15
    csel w0, w10, w0, eq
    cmp  w9, #28                // POWER
    mov  w10, #20
    csel w0, w10, w0, eq
    cbz  w0, 429f               // 204/404/405 replies carry no privileged action
    ldr  w1, [sp, #544]         // caller_ns_mask
    ldr  w2, [sp, #548]         // caller_rights
    ldr  w3, [sp, #76]          // authed
    invoke agent_tool_decide
    cmp  w0, #200
    b.eq 429f
    bfi  x23, x0, #0, #16
    addr x1, str_err_cap_403
    addr x10, str_err_ns_404
    cmp  w0, #404
    csel x1, x10, x1, eq
    b    490f
429:ubfx x9, x23, #16, #8

    cmp  w9, #12
    b.eq 430f                   // STATUS
    cmp  w9, #13
    b.eq 435f                   // PUT_FILE
    cmp  w9, #14
    b.eq 440f                   // DEL_FILE
    cmp  w9, #15
    b.eq 445f                   // GET_FILE
    cmp  w9, #16
    b.eq 450f                   // CONFIG
    cmp  w9, #17
    b.eq 455f                   // COMMIT
    cmp  w9, #18
    b.eq 460f                   // ROLLBACK
    cmp  w9, #25
    b.eq 465f                   // KV PUT
    cmp  w9, #26
    b.eq 470f                   // KV GET
    cmp  w9, #28
    b.eq 475f                   // POWER
    cmp  w9, #19
    b.eq 398b
    addr x1, str_err_not_found
    b    490f

420:add  x0, x24, #0x40000
    mov  w1, #0
    ldr  w2, [sp, #76]
    bl   format_status_json_auth
    b    492f
425:addr x1, str_err_unauth
    b    490f
430:add  x0, x24, #0x40000
    mov  w1, #1
    bl   format_status_json
    b    492f

435:// site/<path>: site path starts at sp + 128 + prefix_len + 4 (including leading '/')
    ldr  w9, [sp, #108]
    add  w9, w9, #4
    add  x0, sp, #128
    add  x0, x0, w9, uxtw
    ldr  w1, [sp, #72]
    sub  w1, w1, w9
    mov  x2, x26
    mov  w3, w27
    bl   staged_put_file
    bfi  x23, x0, #0, #16
    str  x1, [sp, #80]
    str  w0, [sp, #88]
    addr x0, str_aud_rest_put
    mov  w1, #13
    ldr  w2, [sp, #88]
    bl   audit_record_event
    ldr  w0, [sp, #88]
    cmp  w0, #200
    b.eq 436f
    cmp  w0, #201
    b.eq 436f
    addr x1, str_err_bad_put
    b    490f
436:add  x0, x24, #0x40000
    addr x1, str_put_ok_p1
    bl   buf_puts
    mov  w1, w27
    bl   buf_put_u64
    addr x1, str_put_ok_p2
    bl   buf_puts
    ldr  x1, [sp, #80]
    bl   buf_put_hex64
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    492f

440:ldr  w9, [sp, #108]
    add  w9, w9, #4
    add  x0, sp, #128
    add  x0, x0, w9, uxtw
    ldr  w1, [sp, #72]
    sub  w1, w1, w9
    bl   staged_delete_file
    cbz  w0, 441f
    addr x0, str_aud_rest_del
    mov  w1, #13
    mov  w2, #200
    bl   audit_record_event
    addr x1, str_del_ok
    b    490f
441:mov  x9, #404
    bfi  x23, x9, #0, #16
    addr x1, str_err_not_found
    b    490f

445:ldr  w9, [sp, #108]
    add  w9, w9, #4
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x10, #WS_STAGE_COW_OFF
    add  x0, x0, x10
    add  x1, sp, #128
    add  x1, x1, w9, uxtw
    ldr  w2, [sp, #72]
    sub  w2, w2, w9
    bl   cow_find_inode
    cbz  x0, 441b
    str  x0, [sp, #80]
    ldr  w0, [x0, #0x04]
    bl   mime_str_ptr
    mov  x2, x0
    ldr  x10, [sp, #80]
    ldr  w3, [x10, #0x0C]
    ldr  x4, [x10, #0x10]
    mov  x0, x24
    mov  x1, x23
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    ubfx x9, x23, #24, #1
    cbz  w9, 999f
    ldr  x10, [sp, #80]
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x12, x12, x9
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    ldr  w11, [x10, #0x08]
    add  x1, x12, w11, uxtw
    ldr  w2, [x10, #0x0C]
    bl   buf_putn
    b    999f

450:mov  x0, x26
    mov  w1, w27
    bl   apply_config_body
    cmn  w0, #1
    b.eq 451f                   // rotate_token from a delegated seal
    addr x0, str_aud_rest_cfg
    mov  w1, #11
    mov  w2, #200
    bl   audit_record_event
    add  x0, x24, #0x40000
    mov  w1, #0
    bl   format_status_json
    b    492f

451:mov  x9, #403
    bfi  x23, x9, #0, #16
    addr x1, str_err_cap_403
    b    490f

455:addr x0, str_aud_rest_cmt
    mov  w1, #11
    mov  w2, #200
    bl   audit_record_event
    bl   storage_commit_staged
    cbz  x0, 456f
    add  x0, x24, #0x40000
    mov  w1, #1
    bl   format_status_json
    b    492f
456:mov  x9, #500
    bfi  x23, x9, #0, #16
    addr x1, str_err_commit
    b    490f

460:ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x0, x10, x9
    mov  x9, #WS_LIVE_COW_OFF
    add  x1, x10, x9
    bl   cow_copy_volume
    bfi  x21, xzr, #56, #1
    addr x1, str_rollback_ok
    b    490f

465:// REST PUT /_adamant/kv/<key>
    ldr  w9, [sp, #108]
    add  w9, w9, #3             // skip "kv/"
    add  x0, sp, #128
    add  x0, x0, w9, uxtw
    ldr  w1, [sp, #72]
    sub  w1, w1, w9
    mov  x2, x26
    mov  w3, w27
    mov  w4, #0
    mov  w5, #0
    bl   kv_put_tx
    bfi  x23, x0, #0, #16
    str  w1, [sp, #80]
    cmp  w0, #200
    b.eq 466f
    cmp  w0, #201
    b.eq 466f
    addr x1, str_err_bad_put
    b    490f
466:add  x0, x24, #0x40000
    addr x1, str_kv_ok1         // {"ok":true,"version":
    bl   buf_puts
    ldr  w1, [sp, #80]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    492f

470:// REST GET /_adamant/kv/<key>
    ldr  w9, [sp, #108]
    add  w9, w9, #3
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x0, x0, x10
    add  x1, sp, #128
    add  x1, x1, w9, uxtw
    ldr  w2, [sp, #72]
    sub  w2, w2, w9
    bl   kv_find_entry
    cbz  x0, 441b
    str  x0, [sp, #80]
    add  x0, x24, #0x40000
    addr x1, str_kv_get1        // {"ok":true,"found":true,"version":
    bl   buf_puts
    ldr  x10, [sp, #80]
    ldr  w1, [x10, #0x04]
    bl   buf_put_u64
    addr x1, str_kv_get2        // ,"value":"
    bl   buf_puts
    ldr  x10, [sp, #80]
    ldr  w11, [x10, #0x08]
    ldr  w2,  [x10, #0x0C]
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x12, x12, x9
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    add  x1, x12, w11, uxtw
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    492f

475:// REST POST /_adamant/power ({"action":"reboot"|"shutdown"})
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_action
    mov  w3, #8
    add  x4, sp, #288
    mov  w5, #32
    bl   json_extract_str
    mov  w9, #3                 // default reboot (PSCI SYSTEM_RESET)
    add  x0, sp, #288
    addr x1, str_act_shutdown
    bl   str_eq
    cbz  w0, 476f
    mov  w9, #2                 // shutdown (PSCI SYSTEM_OFF)
476:str  w9, [sp, #80]
    addr x0, str_aud_power
    mov  w1, #9
    mov  w2, #200
    bl   audit_record_event
    bl   storage_commit_staged
    ldr  w9, [sp, #80]
    str  w9, [x19, #ST_PENDING_POWER_OP]
    addr x1, str_pwr_ok
    b    490f

490:add  x0, x24, #0x40000
    bl   buf_puts
492:add  x10, x24, #0x40000
    sub  x3, x0, x10
    str  x3, [sp, #80]
    mov  x0, x24
    mov  x1, x23
    addr x2, str_mime_json
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    ubfx x9, x23, #24, #1
    cbz  w9, 999f
    add  x1, x24, #0x40000
    ldr  w2, [sp, #80]
    bl   buf_putn
    b    999f

// ============================================================================
// 16-Tool Streamable HTTP MCP v2 + Open `baifai-docs` MCP (`POST /mcp`)
// ============================================================================
500:// When unauthenticated (authed == 0) AND `.rodata.mcpdocs` is populated (`mcp_docs_count > 0`),
    // serve the full 133-section `baifai-docs` Streamable HTTP MCP specification (`search`, `fetch`, `resources/*`)!
    ldr  w9, [sp, #76]          // authed
    cbnz w9, 5005f
    addr x10, mcp_docs_count
    ldr  w10, [x10]
    cbz  w10, 5005f

    mov  x0, x22                // req_ptr
    mov  w1, w25                // hdr_len
    mov  x2, x26                // body_ptr
    mov  w3, w27                // body_len
    mov  x4, x24                // out_ptr
    mov  w5, w28                // http_method
    ldr  w6, [sp, #768]          // is_tls
    ldr  w7, [sp, #104]         // query_len
    bl   mcp_handle_baifai_docs
    add  x0, x24, x0
    b    999f

5005:
    mov  x0, x26
    mov  w1, w27
    add  x2, sp, #288           // JSON-RPC id [sp + 288 .. 319]
    bl   json_extract_id

    mov  w15, #0
    cmp  w28, #3
    b.ne 530f
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_method
    mov  w3, #8
    add  x4, sp, #320
    mov  w5, #60
    bl   json_extract_str
    cmn  x0, #1
    b.eq 530f

    add  x0, sp, #320
    addr x1, str_rpc_init
    bl   str_eq
    cbz  w0, 501f
    mov  w15, #1
    b    530f
501:add  x0, sp, #320
    addr x1, str_rpc_inited
    bl   str_eq
    cbz  w0, 502f
    mov  w15, #2
    b    530f
502:add  x0, sp, #320
    addr x1, str_rpc_ping
    bl   str_eq
    cbz  w0, 503f
    mov  w15, #3
    b    530f
503:add  x0, sp, #320
    addr x1, str_rpc_tlist
    bl   str_eq
    cbz  w0, 5031f
    mov  w15, #4
    b    530f
5031:add x0, sp, #320
    addr x1, str_rpc_rlist
    bl   str_eq
    cbz  w0, 5032f
    mov  w15, #28
    b    530f
5032:add x0, sp, #320
    addr x1, str_rpc_rread
    bl   str_eq
    cbz  w0, 504f
    mov  w15, #29
    b    530f
504:add  x0, sp, #320
    addr x1, str_rpc_tcall
    bl   str_eq
    cbz  w0, 530f

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_name
    mov  w3, #6
    add  x4, sp, #384
    mov  w5, #60
    bl   json_extract_str
    cmn  x0, #1
    b.eq 530f

    // Match tool suffix after "adamant_" (8 chars) or "baifai_" (7 chars)!
    add  x14, sp, #384
    ldrb w9, [x14, #0]
    cmp  w9, #'a'
    b.ne 505f
    ldrb w9, [x14, #7]
    cmp  w9, #'_'
    b.ne 530f
    add  x14, x14, #8
    b    506f
505:cmp  w9, #'b'
    b.ne 530f
    ldrb w9, [x14, #6]
    cmp  w9, #'_'
    b.ne 530f
    add  x14, x14, #7

506:str  x14, [sp, #536]
    mov  x0, x14
    addr x1, str_tsuf_status
    bl   str_eq
    cbz  w0, 511f
    mov  w15, #5
    b    530f
511:ldr  x0, [sp, #536]
    addr x1, str_tsuf_list
    bl   str_eq
    cbz  w0, 512f
    mov  w15, #6
    b    530f
512:ldr  x0, [sp, #536]
    addr x1, str_tsuf_get
    bl   str_eq
    cbz  w0, 513f
    mov  w15, #7
    b    530f
513:ldr  x0, [sp, #536]
    addr x1, str_tsuf_put
    bl   str_eq
    cbz  w0, 514f
    mov  w15, #8
    b    530f
514:ldr  x0, [sp, #536]
    addr x1, str_tsuf_del
    bl   str_eq
    cbz  w0, 515f
    mov  w15, #9
    b    530f
515:ldr  x0, [sp, #536]
    addr x1, str_tsuf_cfg
    bl   str_eq
    cbz  w0, 516f
    mov  w15, #10
    b    530f
516:ldr  x0, [sp, #536]
    addr x1, str_tsuf_commit
    bl   str_eq
    cbz  w0, 517f
    mov  w15, #11
    b    530f
517:ldr  x0, [sp, #536]
    addr x1, str_tsuf_rollback
    bl   str_eq
    cbz  w0, 518f
    mov  w15, #12
    b    530f
518:ldr  x0, [sp, #536]
    addr x1, str_tsuf_snap_c
    bl   str_eq
    cbz  w0, 519f
    mov  w15, #13
    b    530f
519:ldr  x0, [sp, #536]
    addr x1, str_tsuf_snap_r
    bl   str_eq
    cbz  w0, 520f
    mov  w15, #14
    b    530f
520:ldr  x0, [sp, #536]
    addr x1, str_tsuf_kv_get
    bl   str_eq
    cbz  w0, 521f
    mov  w15, #15
    b    530f
521:ldr  x0, [sp, #536]
    addr x1, str_tsuf_kv_put
    bl   str_eq
    cbz  w0, 522f
    mov  w15, #16
    b    530f
522:ldr  x0, [sp, #536]
    addr x1, str_tsuf_svc_dep
    bl   str_eq
    cbz  w0, 523f
    mov  w15, #17
    b    530f
523:ldr  x0, [sp, #536]
    addr x1, str_tsuf_fw_rule
    bl   str_eq
    cbz  w0, 524f
    mov  w15, #18
    b    530f
524:ldr  x0, [sp, #536]
    addr x1, str_tsuf_audit
    bl   str_eq
    cbz  w0, 525f
    mov  w15, #19
    b    530f
525:ldr  x0, [sp, #536]
    addr x1, str_tsuf_power
    bl   str_eq
    cbz  w0, 526f
    mov  w15, #20
    b    530f
526:ldr  x0, [sp, #536]
    addr x1, str_tsuf_ns_walk
    bl   str_eq
    cbz  w0, 527f
    mov  w15, #21
    b    530f
527:ldr  x0, [sp, #536]
    addr x1, str_tsuf_factotum
    bl   str_eq
    cbz  w0, 528f
    mov  w15, #22
    b    530f
528:ldr  x0, [sp, #536]
    addr x1, str_tsuf_rcpu
    bl   str_eq
    cbz  w0, 529f
    mov  w15, #23
    b    530f
529:ldr  x0, [sp, #536]
    addr x1, str_tsuf_plumb
    bl   str_eq
    cbz  w0, 5295f
    mov  w15, #24
    b    530f
5295:ldr x0, [sp, #536]
    addr x1, str_tsuf_kv_scan
    bl   str_eq
    cbz  w0, 5296f
    mov  w15, #25
    b    530f
5296:ldr x0, [sp, #536]
    addr x1, str_tsuf_tls_cert
    bl   str_eq
    cbz  w0, 5297f
    mov  w15, #26
    b    530f
5297:ldr x0, [sp, #536]
    addr x1, str_tsuf_about
    bl   str_eq
    cbnz w0, 5299f
    ldr  x0, [sp, #536]
    addr x1, str_tsuf_info
    bl   str_eq
    cbnz w0, 5299f
    ldr  x0, [sp, #536]
    addr x1, str_tsuf_docs
    bl   str_eq
    cbz  w0, 530f
5299:mov w15, #27

530:str  w15, [sp, #84]         // rpc_tool_id
    mov  w0, w28                // method
    mov  w1, w15                // rpc_tool_id
    ldr  w2, [sp, #76]          // authed
    ldr  w3, [sp, #768]          // is_tls
    invoke mcp_route_v2
    mov  x23, x0
    ubfx x9, x23, #16, #8

    cmp  w9, #19
    b.eq 398b
    cmp  w9, #20
    b.eq 580f
    cmp  w9, #23
    b.eq 582f
    cmp  w9, #24
    b.eq 584f

    ldr  w15, [sp, #84]
    cmp  w15, #2
    b.eq 398b

    add  x0, x24, #0x40000
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #288
    bl   buf_puts
    addr x1, str_rpc_res_key
    bl   buf_puts
    mov  x12, x0

    ldr  w15, [sp, #84]
    cmp  w15, #1
    b.eq 531f
    cmp  w15, #3
    b.eq 533f
    cmp  w15, #4
    b.eq 534f
    cmp  w15, #28
    b.eq 535f
    cmp  w15, #29
    b.eq 536f

    // Tool result wrapper: {"content":[{"type":"text","text":"..."}],"isError":...}
    str  x12, [sp, #616]
    add  x0, x24, #0x60000
    mov  w9, #0
    str  w9, [sp, #92]          // is_error

    // Enforce Per-Agent Capability Rights & rfork Private Namespace Gate via BAIFAI bf_agent_tool_decide!
    mov  w0, w15                // rpc_tool_id
    ldr  w1, [sp, #544]         // caller_ns_mask
    ldr  w2, [sp, #548]         // caller_rights
    ldr  w3, [sp, #76]          // authed
    invoke agent_tool_decide
    cmp  w0, #404
    b.eq 5615f
    cmp  w0, #403
    b.eq 562f
    cmp  w0, #200
    b.ne 569f
    add  x0, x24, #0x60000
    ldr  w15, [sp, #84]

    cmp  w15, #5
    b.eq 545f
    cmp  w15, #6
    b.eq 546f
    cmp  w15, #7
    b.eq 547f
    cmp  w15, #8
    b.eq 548f
    cmp  w15, #9
    b.eq 549f
    cmp  w15, #10
    b.eq 550f
    cmp  w15, #11
    b.eq 551f
    cmp  w15, #12
    b.eq 552f
    cmp  w15, #13
    b.eq 553f
    cmp  w15, #14
    b.eq 554f
    cmp  w15, #15
    b.eq 555f
    cmp  w15, #16
    b.eq 556f
    cmp  w15, #17
    b.eq 557f
    cmp  w15, #18
    b.eq 558f
    cmp  w15, #19
    b.eq 559f
    cmp  w15, #20
    b.eq 560f
    cmp  w15, #21
    b.eq 5608f                  // adamant_ns_walk
    cmp  w15, #22
    b.eq 5609f                  // adamant_factotum
    cmp  w15, #23
    b.eq 5610f                  // adamant_rcpu_eval
    cmp  w15, #24
    b.eq 5611f                  // adamant_plumb
    cmp  w15, #25
    b.eq 5612f                  // adamant_kv_scan
    cmp  w15, #26
    b.eq 5613f                  // adamant_tls_cert
    b    5614f                  // 27 = adamant_about (OPEN)

531:mov  x0, x12
    addr x1, str_mcp_init_res
    bl   buf_puts
    b    578f
533:mov  x0, x12
    addr x1, str_empty_obj
    bl   buf_puts
    b    578f
534:mov  x0, x12
    ldr  w9, [sp, #76]          // authed: 0 -> open public knowledge/telemetry tools, 1 -> full 23-tool OS suite
    addr x1, str_mcp_tools_res
    addr x10, str_mcp_pub_tools_res
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    b    578f
535:mov  x0, x12
    addr x1, str_mcp_res_list
    bl   buf_puts
    b    578f
536:// resources/read (OPEN): extract "uri" into sp+384, classify topic, emit {"contents":[{"uri":"...","mimeType":"application/json","text":"..."}]}
    str  x12, [sp, #616]
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_uri
    mov  w3, #5
    add  x4, sp, #384
    mov  w5, #96
    bl   json_extract_str
    cmn  x0, #1
    b.ne 5361f
    // Default URI adamant://overview
    add  x0, sp, #384
    addr x1, str_res_default_uri
    bl   buf_puts
    add  x10, sp, #384
    sub  w0, w0, w10
5361:str w0, [sp, #96]          // uri_len
    add  x10, sp, #384
    cmp  w0, #10
    b.lo 5362f
    ldrb w9, [x10, #7]
    cmp  w9, #':'
    b.ne 5362f
    add  x10, x10, #10
5362:mov x0, x10
    bl   select_about_topic_str // returns x1 = pointer to str_about_* JSON string
    str  x1, [sp, #104]
    // Measure length of str_about_* JSON string at x1
    mov  w2, #0
5363:ldrb w9, [x1, w2, uxtw]
    cbz  w9, 5364f
    add  w2, w2, #1
    b    5363b
5364:str w2, [sp, #112]
    ldr  x0, [sp, #616]
    addr x1, str_res_read_p1
    bl   buf_puts
    add  x1, sp, #384
    ldr  w2, [sp, #96]
    bl   buf_put_json_escaped
    addr x1, str_res_read_p2
    bl   buf_puts
    ldr  x1, [sp, #104]
    ldr  w2, [sp, #112]
    bl   buf_put_json_escaped
    addr x1, str_res_read_p3
    bl   buf_puts
    b    578f

545:// adamant_status
    mov  w1, #0
    ldr  w2, [sp, #76]
    bl   format_status_json_auth
    b    570f

546:// adamant_list_files
    mov  w1, #1
    bl   format_status_json
    b    570f

547:// adamant_get_file
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_path
    mov  w3, #6
    add  x4, sp, #384
    mov  w5, #140
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    mov  w14, w0
    str  w14, [sp, #96]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_source
    mov  w3, #8
    add  x4, sp, #320
    mov  w5, #24
    bl   json_extract_str
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x11, x10, x9
    cmn  x0, #1
    b.eq 5471f
    add  x0, sp, #320
    addr x1, str_val_staged
    bl   str_eq
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x11, x10, x9
    mov  x9, #WS_STAGE_COW_OFF
    add  x12, x10, x9
    cmp  w0, #1
    csel x11, x12, x11, eq
5471:str x11, [sp, #104]
    mov  x0, x11
    add  x1, sp, #384
    ldr  w2, [sp, #96]
    bl   cow_find_inode
    cbz  x0, 568f
    str  x0, [sp, #112]
    add  x0, x24, #0x60000
    addr x1, str_getf_p1
    bl   buf_puts
    add  x1, sp, #384
    ldr  w2, [sp, #96]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p2
    bl   buf_puts
    ldr  x10, [sp, #112]
    ldr  w1, [x10, #0x0C]
    bl   buf_put_u64
    addr x1, str_getf_p2
    bl   buf_puts
    ldr  x10, [sp, #112]
    ldr  x11, [sp, #104]
    mov  x9, #COW_DATA_OFF
    add  x11, x11, x9
    ldr  w12, [x10, #0x08]
    add  x1, x11, w12, uxtw
    ldr  w2, [x10, #0x0C]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

548:// adamant_put_file
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_path
    mov  w3, #6
    add  x4, sp, #384
    mov  w5, #140
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_content
    mov  w3, #9
    add  x4, x24, #0x10000      // 192 KiB scratch in WS_HTTP_TX_OFF
    movz w5, #0xf000
    movk w5, #0x0002, lsl #16
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #100]

    add  x0, sp, #384
    ldr  w1, [sp, #96]
    add  x2, x24, #0x10000
    ldr  w3, [sp, #100]
    bl   staged_put_file
    str  x1, [sp, #112]
    str  w0, [sp, #120]
    addr x0, str_aud_mcp_put
    mov  w1, #20
    ldr  w2, [sp, #120]
    bl   audit_record_event
    ldr  w0, [sp, #120]
    cmp  w0, #200
    b.eq 5481f
    cmp  w0, #201
    b.ne 567f
5481:mov x0, x26
    mov  w1, w27
    addr x2, str_jkey_commit
    mov  w3, #8
    bl   json_extract_int
    cmp  x0, #1
    b.ne 5482f
    bl   storage_commit_staged
    mov  w14, #1
    b    5483f
5482:mov w14, #0
5483:str w14, [sp, #120]
    add  x0, x24, #0x60000
    addr x1, str_put_ok_p1
    bl   buf_puts
    ldr  w1, [sp, #100]
    bl   buf_put_u64
    addr x1, str_put_ok_p2
    bl   buf_puts
    ldr  x1, [sp, #112]
    bl   buf_put_hex64
    addr x1, str_put_ok_p3
    bl   buf_puts
    ldr  w14, [sp, #120]
    addr x1, str_true
    addr x10, str_false
    cmp  w14, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

549:// adamant_delete_file
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_path
    mov  w3, #6
    add  x4, sp, #384
    mov  w5, #140
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    mov  w1, w0
    add  x0, sp, #384
    bl   staged_delete_file
    cbz  w0, 568f
    addr x0, str_aud_mcp_del
    mov  w1, #23
    mov  w2, #200
    bl   audit_record_event
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_commit
    mov  w3, #8
    bl   json_extract_int
    cmp  x0, #1
    b.ne 5491f
    bl   storage_commit_staged
5491:add x0, x24, #0x60000
    addr x1, str_del_ok
    bl   buf_puts
    b    570f

550:// adamant_configure
    mov  x0, x26
    mov  w1, w27
    bl   apply_config_body
    cmn  w0, #1
    b.eq 562f                   // rotate_token from a delegated seal
    addr x0, str_aud_mcp_cfg
    mov  w1, #21
    mov  w2, #200
    bl   audit_record_event
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_commit
    mov  w3, #8
    bl   json_extract_int
    cmp  x0, #1
    b.ne 5501f
    bl   storage_commit_staged
5501:add x0, x24, #0x60000
    mov  w1, #0
    bl   format_status_json
    b    570f

551:// adamant_commit
    addr x0, str_aud_mcp_cmt
    mov  w1, #18
    mov  w2, #200
    bl   audit_record_event
    bl   storage_commit_staged
    cbz  x0, 566f
    add  x0, x24, #0x60000
    mov  w1, #1
    bl   format_status_json
    b    570f

552:// adamant_rollback
    ldr  x10, [x19, #ST_WS_BASE]
    mov  x9, #WS_STAGE_COW_OFF
    add  x0, x10, x9
    mov  x9, #WS_LIVE_COW_OFF
    add  x1, x10, x9
    bl   cow_copy_volume
    bfi  x21, xzr, #56, #1
    addr x0, str_aud_mcp_rbk
    mov  w1, #20
    mov  w2, #200
    bl   audit_record_event
    add  x0, x24, #0x60000
    addr x1, str_rollback_ok
    bl   buf_puts
    b    570f

553:// adamant_snapshot_create
    addr x0, str_aud_mcp_snc
    mov  w1, #27
    mov  w2, #200
    bl   audit_record_event
    bl   cow_snapshot_create
    cmn  x0, #1
    b.eq 566f
    str  w0, [sp, #96]
    add  x0, x24, #0x60000
    addr x1, str_snap_c_ok1     // {"ok":true,"slot":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_st_snapm       // ,"snapshot_mask":
    bl   buf_puts
    ldr  w1, [x19, #ST_SNAP_MASK]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

554:// adamant_snapshot_restore
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_slot
    mov  w3, #6
    bl   json_extract_int
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]
    bl   cow_snapshot_restore
    cbz  x0, 568f
    addr x0, str_aud_mcp_snr
    mov  w1, #28
    mov  w2, #200
    bl   audit_record_event
    add  x0, x24, #0x60000
    mov  w1, #1
    bl   format_status_json
    b    570f

555:// adamant_kv_get
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_key
    mov  w3, #5
    add  x4, sp, #384
    mov  w5, #64
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    mov  w2, w0
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    add  x1, sp, #384
    bl   kv_find_entry
    cbnz x0, 5551f
    add  x0, x24, #0x60000
    addr x1, str_kv_miss
    bl   buf_puts
    b    570f
5551:str x0, [sp, #96]
    add  x0, x24, #0x60000
    addr x1, str_kv_get1
    bl   buf_puts
    ldr  x10, [sp, #96]
    ldr  w1, [x10, #0x04]
    bl   buf_put_u64
    addr x1, str_kv_get2
    bl   buf_puts
    ldr  x10, [sp, #96]
    ldr  w11, [x10, #0x08]
    ldr  w2,  [x10, #0x0C]
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x12, x12, x9
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    add  x1, x12, w11, uxtw
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

556:// adamant_kv_put (supports ACID CAS: cas_mode=0|1|2, expected_version=<N>, commit=true|false)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_key
    mov  w3, #5
    add  x4, sp, #384
    mov  w5, #64
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_value
    mov  w3, #7
    add  x4, x24, #0x10000
    mov  w5, #16384
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #100]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_cas
    mov  w3, #10
    bl   json_extract_int
    cmn  x0, #1
    csel w14, wzr, w0, eq
    str  w14, [sp, #112]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_expver
    mov  w3, #18
    bl   json_extract_int
    cmn  x0, #1
    csel w15, wzr, w0, eq

    add  x0, sp, #384
    ldr  w1, [sp, #96]
    add  x2, x24, #0x10000
    ldr  w3, [sp, #100]
    ldr  w4, [sp, #112]
    mov  w5, w15
    bl   kv_put_tx
    stp  w0, w1, [sp, #112]
    addr x0, str_aud_mcp_kvp
    mov  w1, #18
    ldr  w2, [sp, #112]
    bl   audit_record_event

    ldp  w0, w1, [sp, #112]
    cmp  w0, #409
    b.eq 565f
    cmp  w0, #200
    b.eq 5561f
    cmp  w0, #201
    b.ne 567f
5561:mov x0, x26
    mov  w1, w27
    addr x2, str_jkey_commit
    mov  w3, #8
    bl   json_extract_int
    cmp  x0, #1
    b.ne 5562f
    bl   storage_commit_staged
5562:add x0, x24, #0x60000
    addr x1, str_kv_ok1
    bl   buf_puts
    ldr  w1, [sp, #116]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

557:// adamant_service_deploy (proof-carrying .bf admission gate!)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_route
    mov  w3, #7
    add  x4, sp, #384
    mov  w5, #63
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_kvkey
    mov  w3, #8
    add  x4, sp, #320
    mov  w5, #63
    bl   json_extract_str
    cmn  x0, #1
    csel w0, wzr, w0, eq
    str  w0, [sp, #100]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_hop
    mov  w3, #12
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #2                 // default COUNTER_INC
    csel w0, w9, w0, eq
    str  w0, [sp, #112]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_bf2ok
    mov  w3, #11
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #1
    csel w0, w9, w0, eq
    str  w0, [sp, #116]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_proven
    mov  w3, #14
    bl   json_extract_int
    cmn  x0, #1
    b.eq 569f                   // caller MUST supply explicit proven_total flag!
    str  w0, [sp, #120]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_forbid
    mov  w3, #18
    bl   json_extract_int
    cmn  x0, #1
    csel w7, wzr, w0, eq

    add  x0, sp, #384
    ldr  w1, [sp, #96]
    ldr  w2, [sp, #112]
    add  x3, sp, #320
    ldr  w4, [sp, #100]
    ldr  w5, [sp, #116]
    ldr  w6, [sp, #120]
    bl   svc_deploy_module
    str  w0, [sp, #112]
    addr x0, str_aud_mcp_svc
    mov  w1, #26
    ldr  w2, [sp, #112]
    bl   audit_record_event
    ldr  w0, [sp, #112]
    cmp  w0, #422
    b.eq 564f
    cmp  w0, #200
    b.ne 569f

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_commit
    mov  w3, #8
    bl   json_extract_int
    cmp  x0, #1
    b.ne 5571f
    bl   storage_commit_staged
5571:add x0, x24, #0x60000
    addr x1, str_svc_dep_ok
    bl   buf_puts
    b    570f

558:// adamant_firewall_rule
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_denyip
    mov  w3, #11
    bl   json_extract_int
    cmn  x0, #1
    b.eq 5581f
    str  w0, [x19, #ST_FW_DENY_IP]
5581:mov x0, x26
    mov  w1, w27
    addr x2, str_jkey_denymask
    mov  w3, #11
    bl   json_extract_int
    cmn  x0, #1
    b.eq 5582f
    str  w0, [x19, #ST_FW_DENY_MASK]
5582:mov x0, x26
    mov  w1, w27
    addr x2, str_jkey_syncap
    mov  w3, #15
    bl   json_extract_int
    cmn  x0, #1
    b.eq 5583f
    str  w0, [x19, #ST_FW_SYN_CAP]
    str  w0, [x19, #ST_FW_SYN_TOKENS]
5583:mov x9, #1
    bfi  x21, x9, #56, #1
    addr x0, str_aud_mcp_fw
    mov  w1, #25
    mov  w2, #200
    bl   audit_record_event
    add  x0, x24, #0x60000
    addr x1, str_fw_ok1
    bl   buf_puts
    ldr  x1, [x19, #ST_FW_DROPS]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

559:// adamant_audit_logs
    add  x0, x24, #0x60000
    bl   format_audit_logs_json
    b    570f

560:// adamant_system_power ("reboot" | "shutdown" | "ab_upgrade")
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_action
    mov  w3, #8
    add  x4, sp, #384
    mov  w5, #32
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f

    add  x0, sp, #384
    addr x1, str_act_ab_upg
    bl   str_eq
    cbz  w0, 5605f
    // Signed A/B Boot Slot Upgrade staging: version16 | (tries=3 << 16) | (sig_valid << 21)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_version
    mov  w3, #9
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #2
    csel w14, w9, w0, eq
    str  w14, [sp, #96]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_sigok
    mov  w3, #11
    bl   json_extract_int
    cmn  x0, #1
    csel w15, wzr, w0, eq
    and  w15, w15, #1
    ldr  w14, [sp, #96]
    and  w14, w14, #0xffff
    mov  w9, #(3 << 16)
    orr  w14, w14, w9
    orr  w14, w14, w15, lsl #21
    str  x14, [x19, #ST_AB_SLOT_B_META]

    // Verify bootable via verified BAIFAI bf_ab_slot_bootable!
    mov  x0, x14
    invoke ab_slot_bootable
    cbz  x0, 563f
    addr x0, str_aud_mcp_ab
    mov  w1, #22
    mov  w2, #200
    bl   audit_record_event
    bl   storage_commit_staged
    add  x0, x24, #0x60000
    addr x1, str_ab_ok
    bl   buf_puts
    b    570f

5605:mov w9, #3                 // PSCI SYSTEM_RESET
    add  x0, sp, #384
    addr x1, str_act_shutdown
    bl   str_eq
    cbz  w0, 5606f
    mov  w9, #2                 // PSCI SYSTEM_OFF
    b    5607f
5606:add x0, sp, #384
    addr x1, str_act_reboot
    bl   str_eq
    cbz  w0, 569f
    mov  w9, #3
5607:str w9, [sp, #96]
    addr x0, str_aud_power
    mov  w1, #9
    mov  w2, #200
    bl   audit_record_event
    bl   storage_commit_staged
    ldr  w9, [sp, #96]
    str  w9, [x19, #ST_PENDING_POWER_OP]
    add  x0, x24, #0x60000
    addr x1, str_pwr_ok
    bl   buf_puts
    b    570f

// ============================================================================
// Namespace AI-Native Tools (21..25):
//   21 = adamant_ns_walk   (Unified Synthetic Namespace + Venti /dump/<0..7>/*)
//   22 = adamant_factotum  (Zero-Key-Exposure Ed25519 Enclave & Cap Minting)
//   23 = adamant_rcpu_eval (rcpu-style Proof-Carrying .bf Compute Capsule)
//   24 = adamant_plumb     (Plumber-style Semantic Event Router -> /srv/<port>)
//   25 = adamant_kv_scan   (ACID KV Prefix / Table Scanner)
// ============================================================================

5608:// Tool 21: adamant_ns_walk ("path", optional "op"="read"|"write"|"export_secret")
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_path
    mov  w3, #6
    add  x4, sp, #384
    mov  w5, #140
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]          // path_len

    // Extract op ("read"->1, "write"->2, "export_secret"->3)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_op
    mov  w3, #4
    add  x4, sp, #320
    mov  w5, #32
    bl   json_extract_str
    mov  w14, #1                // default WALK_READ
    cmn  x0, #1
    b.eq 56081f
    add  x0, sp, #320
    addr x1, str_val_write
    bl   str_eq
    cbz  w0, 56080f
    mov  w14, #2
    b    56081f
56080:add x0, sp, #320
    addr x1, str_val_expsec
    bl   str_eq
    mov  w9, #3
    mov  w10, #1
    cmp  w0, #1
    csel w14, w9, w10, eq
56081:str w14, [sp, #100]       // op_mode (1, 2, or 3)

    // Classify synthetic root from sp+384:
    //   /web=1, /kv=2, /dump=3, /factotum=4, /net=5, /srv=6, /plumb=7, /sys=8
    add  x12, sp, #384
    ldrb w9, [x12, #0]
    cmp  w9, #'/'
    b.ne 569f
    ldrb w9, [x12, #1]
    ldrb w10, [x12, #2]
    mov  w15, #0
    cmp  w9, #'w'
    b.ne 1f
    mov  w15, #1                // /web
    mov  w13, #4                // prefix "/web" len
    b    8f
1:  cmp  w9, #'k'
    b.ne 2f
    mov  w15, #2                // /kv
    mov  w13, #4                // prefix "/kv/" len
    b    8f
2:  cmp  w9, #'d'
    b.ne 3f
    mov  w15, #3                // /dump
    mov  w13, #6                // "/dump/"
    b    8f
3:  cmp  w9, #'f'
    b.ne 4f
    mov  w15, #4                // /factotum
    mov  w13, #9
    // Walking "/factotum/priv" automatically triggers op_mode = 3 (EXPORT_RAW_SECRET -> 403)!
    ldrb w11, [x12, #10]
    cmp  w11, #'p'
    b.ne 8f
    ldrb w11, [x12, #11]
    cmp  w11, #'r'
    b.ne 8f
    mov  w14, #3
    str  w14, [sp, #100]
    b    8f
4:  cmp  w9, #'n'
    b.ne 5f
    mov  w15, #5                // /net
    mov  w13, #4
    b    8f
5:  cmp  w9, #'s'
    b.ne 6f
    cmp  w10, #'r'
    b.ne 55f
    mov  w15, #6                // /srv
    mov  w13, #4
    b    8f
55: cmp  w10, #'y'
    b.ne 8f
    mov  w15, #8                // /sys
    mov  w13, #4
    b    8f
6:  cmp  w9, #'p'
    b.ne 8f
    mov  w15, #7                // /plumb
    mov  w13, #6

8:  stp  w15, w13, [sp, #112]
    mov  w0, w15                // ns_kind
    ldr  w1, [sp, #100]         // op_mode
    ldr  w2, [sp, #544]         // caller_ns_mask
    ldr  w3, [sp, #76]          // authed
    invoke ns_walk_decide
    cmp  w0, #403
    b.eq 562f
    cmp  w0, #404
    b.eq 5615f
    cmp  w0, #405
    b.eq 561f
    cmp  w0, #200
    b.ne 569f

    ldp  w15, w13, [sp, #112]
    cmp  w15, #1
    b.eq 56082f                 // /web/...
    cmp  w15, #2
    b.eq 56083f                 // /kv or /kv/<key>
    cmp  w15, #3
    b.eq 56084f                 // /dump/<slot>/web/<path> or /dump/<slot>/kv/<key>
    cmp  w15, #4
    b.eq 56085f                 // /factotum/pub
    cmp  w15, #6
    b.eq 56086f                 // /srv
    // /sys or /net or /plumb -> return unified executive status JSON
    add  x0, x24, #0x60000
    mov  w1, #0
    bl   format_status_json
    b    570f

56082:// /web/<path> (or /web -> list catalog)
    ldr  w9, [sp, #96]
    cmp  w9, #5
    b.hi 560821f
    add  x0, x24, #0x60000
    mov  w1, #1
    bl   format_status_json
    b    570f
560821:sub w2, w9, #4           // subpath starting with '/' at sp+384+4
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x0, x0, x10
    add  x1, sp, #(384 + 4)
    str  x0, [sp, #104]
    str  w2, [sp, #120]
    bl   cow_find_inode
    cbz  x0, 568f
    str  x0, [sp, #112]
    add  x0, x24, #0x60000
    addr x1, str_getf_p1
    bl   buf_puts
    add  x1, sp, #(384 + 4)
    ldr  w2, [sp, #120]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p2
    bl   buf_puts
    ldr  x10, [sp, #112]
    ldr  w1, [x10, #0x0C]
    bl   buf_put_u64
    addr x1, str_getf_p2
    bl   buf_puts
    ldr  x10, [sp, #112]
    ldr  x11, [sp, #104]
    mov  x9, #COW_DATA_OFF
    add  x11, x11, x9
    ldr  w12, [x10, #0x08]
    add  x1, x11, w12, uxtw
    ldr  w2, [x10, #0x0C]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

56083:// /kv or /kv/<prefix> -> scan KV tuples
    ldr  w9, [sp, #96]
    mov  w2, #0
    add  x1, sp, #(384 + 4)
    cmp  w9, #4
    b.ls 560831f
    sub  w2, w9, #4
560831:add x0, x24, #0x60000
    bl   format_kv_scan_json
    b    570f

56084:// Venti /dump/<0..7>/web/<path> or /dump/<0..7>/kv/<key>
    ldr  w9, [sp, #96]
    cmp  w9, #10
    b.lo 569f
    add  x12, sp, #384
    ldrb w10, [x12, #6]         // slot digit '0'..'7'
    sub  w10, w10, #'0'
    cmp  w10, #7
    b.hi 568f
    str  w10, [sp, #112]        // slot_id

    // Locate Snapshot Bank in RAM (WS_SNAP_BANKS_OFF + slot * 6 MiB) & verify 256-bit SHA-256 Venti Score!
    ldr  x11, [x19, #ST_WS_BASE]
    mov  x13, #WS_SNAP_BANKS_OFF
    add  x11, x11, x13
    uxtw x13, w10
    mov  x14, #COW_BANK_BYTES
    madd x11, x13, x14, x11
    str  x11, [sp, #104]        // snap_cow_base
    mov  x0, x11
    bl   cow_verify_merkle
    cbnz x0, 560842f
    ldr  w9, [x19, #ST_NVME_READY]
    cbz  w9, 560842f
    mov  x0, #NVME_SNAP0_LBA
    ldr  w10, [sp, #112]
    uxtw x13, w10
    add  x0, x0, x13, lsl #14
    ldr  x1, [sp, #104]
    bl   nvme_read_cow
    mov  x0, x1
560842:mov w2, w0               // venti_sha256_ok
    ldr  w0, [x19, #ST_SNAP_MASK]
    ldr  w1, [sp, #112]
    invoke venti_dump_walk
    cmp  w0, #200
    b.ne 568f

    // Check whether "/dump/N/web/..." ('w' at +8) or "/dump/N/kv/..." ('k' at +8)
    add  x12, sp, #384
    ldrb w9, [x12, #8]
    cmp  w9, #'w'
    b.ne 560845f
    // Historical file at sp + 384 + 11 (starts with '/', e.g. "/index.html")
    ldr  w2, [sp, #96]
    cmp  w2, #12
    b.lo 569f
    sub  w2, w2, #11
    str  w2, [sp, #116]
    ldr  x0, [sp, #104]
    add  x1, sp, #(384 + 11)
    bl   cow_find_inode
    cbz  x0, 568f
    str  x0, [sp, #120]
    add  x0, x24, #0x60000
    addr x1, str_getf_p1
    bl   buf_puts
    add  x1, sp, #(384 + 11)
    ldr  w2, [sp, #116]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p2
    bl   buf_puts
    ldr  x10, [sp, #120]
    ldr  w1, [x10, #0x0C]
    bl   buf_put_u64
    addr x1, str_getf_p2
    bl   buf_puts
    ldr  x10, [sp, #120]
    ldr  x11, [sp, #104]
    mov  x9, #COW_DATA_OFF
    add  x11, x11, x9
    ldr  w12, [x10, #0x08]
    add  x1, x11, w12, uxtw
    ldr  w2, [x10, #0x0C]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

560845:// Historical KV lookup "/dump/N/kv/<key>" (key starts at +11)
    ldr  w2, [sp, #96]
    cmp  w2, #12
    b.lo 569f
    sub  w2, w2, #11
    ldr  x0, [sp, #104]
    add  x1, sp, #(384 + 11)
    bl   kv_find_entry
    cbz  x0, 568f
    str  x0, [sp, #120]
    add  x0, x24, #0x60000
    addr x1, str_kv_get1
    bl   buf_puts
    ldr  x10, [sp, #120]
    ldr  w1, [x10, #0x04]
    bl   buf_put_u64
    addr x1, str_kv_get2
    bl   buf_puts
    ldr  x10, [sp, #120]
    ldr  w11, [x10, #0x08]
    ldr  w2,  [x10, #0x0C]
    ldr  x12, [sp, #104]
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    add  x1, x12, w11, uxtw
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

56085:add x0, x24, #0x60000
    bl   format_factotum_pub_json
    b    570f

56086:add x0, x24, #0x60000
    bl   format_srv_list_json
    b    570f

5609:// Tool 22: adamant_factotum ("op"="pubkeys"|"sign"|"mint_cap"|"revoke_all"|"export_private_key")
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_op
    mov  w3, #4
    add  x4, sp, #320
    mov  w5, #32
    bl   json_extract_str
    cmn  x0, #1
    b.eq 56091f
    add  x0, sp, #320
    addr x1, str_fop_exppriv
    bl   str_eq
    cbz  w0, 56090f
    // Attempting raw private key export -> verified BAIFAI bf_factotum_decide(4, 1, 32) == 403!
    mov  w0, #4
    mov  w1, #1
    mov  w2, #32
    invoke factotum_decide
    b    562f
56090:add x0, sp, #320
    addr x1, str_fop_sign
    bl   str_eq
    cbnz w0, 56092f
    add  x0, sp, #320
    addr x1, str_fop_mint
    bl   str_eq
    cbnz w0, 56093f
    add  x0, sp, #320
    addr x1, str_fop_revoke
    bl   str_eq
    cbnz w0, 56094f
    add  x0, sp, #320
    addr x1, str_fop_sign_p256
    bl   str_eq
    cbnz w0, 56095f

56091:// Default / "pubkeys": READ_PUBKEYS (op=1)
    mov  w0, #1
    ldr  w1, [sp, #76]
    mov  w2, #0
    invoke factotum_decide
    add  x0, x24, #0x60000
    bl   format_factotum_pub_json
    b    570f

56092:// "sign": zero-key-exposure Ed25519 signature over "challenge"
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_chal
    mov  w3, #11
    add  x4, x24, #0x10000
    mov  w5, #512
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]          // challenge_len
    mov  w2, w0
    mov  w0, #2                 // SIGN_ED25519
    ldr  w1, [sp, #76]
    invoke factotum_decide
    cmp  w0, #200
    b.ne 569f

    mov  x12, #ST_TLS_ED25519_EXP
    add  x0, x19, x12
    add  x1, x19, #ST_TLS_ED25519_PUB
    add  x2, x24, #0x10000
    ldr  w3, [sp, #96]
    uxtw x3, w3
    add  x4, sp, #552           // 64B Ed25519 signature at [sp + 552 .. 615]
    bl   crypto_ed25519_sign

    addr x0, str_aud_fac_sig
    mov  w1, #13
    mov  w2, #200
    bl   audit_record_event

    add  x0, x24, #0x60000
    addr x1, str_fac_sig1       // {"ok":true,"alg":"Ed25519","ed25519_pub":"
    bl   buf_puts
    add  x1, x19, #ST_TLS_ED25519_PUB
    mov  w2, #32
    bl   buf_put_hex_bytes
    addr x1, str_fac_sig2       // ","signature":"
    bl   buf_puts
    add  x1, sp, #552
    mov  w2, #64
    bl   buf_put_hex_bytes
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

56093:// "mint_cap": Mint attenuated per-agent rfork capability seal ("cap_<16hex_meta>_<16hex_mac>")
    // Requires ADMIN (bit 6 = 64) in caller_rights!
    ldr  w9, [sp, #548]
    tbz  w9, #6, 562f

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_nsmask
    mov  w3, #9
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #1                 // default /web only
    csel w14, w9, w0, eq
    ldr  w10, [sp, #544]        // caller_ns_mask
    and  w14, w14, w10          // monotonic namespace attenuation!
    and  w14, w14, #255
    str  w14, [sp, #96]

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_rights
    mov  w3, #8
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #11                // default READ|WRITE|COMMIT (11)
    csel w15, w9, w0, eq
    ldr  w10, [sp, #548]        // caller_rights
    and  w15, w15, w10          // monotonic rights attenuation!
    and  w15, w15, #65535
    str  w15, [sp, #100]

    mov  w0, w15                // rights_mask
    mov  w1, #9                 // kind = 9 (AGENT_SESSION)
    ldr  w2, [sp, #96]          // scope_id = attenuated ns_mask8
    ldr  w3, [x19, #ST_CAP_EPOCH]
    invoke cap_pack
    str  x0, [sp, #104]         // cap_meta
    ldr  x1, [x19, #ST_CAP_K0]
    ldr  x2, [x19, #ST_CAP_K1]
    invoke cap_compute_mac
    str  x0, [sp, #112]         // cap_mac

    addr x0, str_aud_fac_mnt
    mov  w1, #17
    mov  w2, #200
    bl   audit_record_event

    add  x0, x24, #0x60000
    addr x1, str_fac_mnt1       // {"ok":true,"token":"cap_
    bl   buf_puts
    ldr  x1, [sp, #104]
    bl   buf_put_hex64
    mov  w9, #'_'
    strb w9, [x0], #1
    ldr  x1, [sp, #112]
    bl   buf_put_hex64
    addr x1, str_fac_mnt2       // ","ns_mask":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_fac_mnt3       // ,"rights":
    bl   buf_puts
    ldr  w1, [sp, #100]
    bl   buf_put_u64
    addr x1, str_fac_mnt4       // ,"epoch":
    bl   buf_puts
    ldr  w1, [x19, #ST_CAP_EPOCH]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

56094:// "revoke_all": O(1) cryptographic revocation of all delegated agent capability seals!
    ldr  w9, [sp, #548]
    tbz  w9, #6, 562f
    ldr  w9, [x19, #ST_CAP_EPOCH]
    add  w9, w9, #1
    str  w9, [x19, #ST_CAP_EPOCH]
    str  w9, [sp, #96]
    addr x0, str_aud_fac_rev
    mov  w1, #19
    mov  w2, #200
    bl   audit_record_event
    add  x0, x24, #0x60000
    addr x1, str_fac_rev1       // {"ok":true,"revoked_all":true,"new_epoch":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

56095:// "sign_p256": zero-key-exposure ECDSA-P256-SHA256 DER signer over "data_hex" (e.g. PKCS#10 CSR TBS!)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_datahex
    mov  w3, #10
    add  x4, x24, #0x10000
    mov  w5, #2048
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    mov  w1, w0
    add  x0, x24, #0x10000
    add  x2, x24, #0x12000
    bl   hex_decode_bytes
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]          // raw_len (1..1024)

    mov  w2, w0
    mov  w0, #5                 // SIGN_P256_CSR
    ldr  w1, [sp, #76]          // authed
    invoke factotum_decide
    cmp  w0, #200
    b.ne 569f

    mov  x12, #ST_TLS_P256_PRIV
    add  x0, x19, x12
    add  x1, x24, #0x12000
    ldr  w2, [sp, #96]
    uxtw x2, w2
    add  x3, x24, #0x14000      // DER signature scratch (<= 72B)
    bl   crypto_p256_sign_der
    str  w0, [sp, #100]         // sig_der_len

    addr x0, str_aud_fac_p256
    mov  w1, #18
    mov  w2, #200
    bl   audit_record_event

    add  x0, x24, #0x60000
    addr x1, str_fac_p256_1     // {"ok":true,"alg":"ECDSA_P256_SHA256","p256_pub":"
    bl   buf_puts
    mov  x12, #ST_TLS_P256_PUB
    add  x1, x19, x12
    mov  w2, #65
    bl   buf_put_hex_bytes
    addr x1, str_fac_p256_2     // ","signature_der":"
    bl   buf_puts
    add  x1, x24, #0x14000
    ldr  w2, [sp, #100]
    bl   buf_put_hex_bytes
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

5610:// Tool 23: adamant_rcpu_eval (rcpu-style Proof-Carrying .bf Compute Capsule inside rfork sandbox)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_proven
    mov  w3, #14
    bl   json_extract_int
    cmn  x0, #1
    b.eq 569f
    mov  w2, w0                 // proven_total
    mov  w0, #1
    mov  w1, #1
    mov  w3, #0
    invoke app_admit_module
    cmp  w0, #422
    b.eq 564f
    cmp  w0, #200
    b.ne 569f

    // Derive rfork(RFNAMEG) sandboxed worker namespace (unconditionally strips /net & /sys!)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_nsmask
    mov  w3, #9
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #255
    csel w1, w9, w0, eq
    ldr  w0, [sp, #544]         // parent caller_ns_mask
    mov  w2, #1                 // sandbox_worker = 1
    invoke rfork_namespace
    str  w0, [sp, #96]          // worker_ns_mask

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_hop
    mov  w3, #12
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #1
    csel w0, w9, w0, eq
    str  w0, [sp, #100]         // handler_op

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_param
    mov  w3, #7
    bl   json_extract_int
    cmn  x0, #1
    csel x0, xzr, x0, eq
    str  x0, [sp, #104]         // req_param

    // Optional kv_key binding (only accessible if worker_ns_mask has /kv bit 1!)
    mov  x14, #0                // kv_val
    str  wzr, [sp, #112]        // kv_key_len
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_kvkey
    mov  w3, #8
    add  x4, sp, #384
    mov  w5, #63
    bl   json_extract_str
    cmn  x0, #1
    b.eq 56102f
    cbz  w0, 56102f
    ldr  w9, [sp, #96]
    tbz  w9, #1, 5615f          // /kv not in worker's rfork namespace -> 404!
    str  w0, [sp, #112]
    mov  w2, w0
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    add  x1, sp, #384
    bl   kv_find_entry
    mov  x14, #0
    cbz  x0, 56102f
    ldr  w9,  [x0, #0x08]
    ldr  w10, [x0, #0x0C]
    ldr  x11, [x19, #ST_WS_BASE]
    mov  x12, #WS_LIVE_COW_OFF
    add  x11, x11, x12
    mov  x12, #COW_DATA_OFF
    add  x11, x11, x12
    add  x0, x11, w9, uxtw
    add  x1, x0, w10, uxtw
    bl   parse_u64_dec
    mov  x14, x0

56102:ldr w0, [sp, #100]        // handler_op
    ldr  x1, [sp, #104]         // req_param
    mov  x2, x14                // kv_val
    invoke app_exec_node
    str  x0, [sp, #624]         // computed result
    str  wzr, [sp, #124]        // kv_ver = 0

    // Persist back to /kv if kv_key given, handler_op in {1,2,6,7}, and caller has WRITE (bit 1)
    ldr  w1, [sp, #112]
    cbz  w1, 56104f
    ldr  w9, [sp, #548]
    tbz  w9, #1, 56104f
    ldr  w9, [sp, #100]
    cmp  w9, #1
    b.eq 56103f
    cmp  w9, #2
    b.eq 56103f
    cmp  w9, #6
    b.eq 56103f
    cmp  w9, #7
    b.ne 56104f
56103:add x0, sp, #320
    ldr  x1, [sp, #624]
    bl   buf_put_u64
    add  x2, sp, #320
    sub  w3, w0, w2
    add  x0, sp, #384
    ldr  w1, [sp, #112]
    mov  w4, #0
    mov  w5, #0
    bl   kv_put_tx
    str  w1, [sp, #124]

56104:addr x0, str_aud_mcp_rcpu
    mov  w1, #21
    mov  w2, #200
    bl   audit_record_event

    add  x0, x24, #0x60000
    addr x1, str_rcpu_ok1       // {"ok":true,"rfork_ns_mask":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_svc_ok2        // ,"result": (note str_rcpu_ok2 without quote)
    addr x1, str_rcpu_ok2
    bl   buf_puts
    ldr  x1, [sp, #624]
    bl   buf_put_u64
    addr x1, str_svc_ok3        // ,"kv_version":
    bl   buf_puts
    ldr  w1, [sp, #124]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

5611:// Tool 24: adamant_plumb ("dst_port": 0..15, "param": <i64>, optional "target_has_plumb": 0|1)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_dport
    mov  w3, #10
    bl   json_extract_int
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]          // dst_port

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_param
    mov  w3, #7
    bl   json_extract_int
    cmn  x0, #1
    csel x0, xzr, x0, eq
    str  x0, [sp, #104]         // param

    // Build 16-bit active_srv_mask from Live CoW Service Table
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x9, x9, x10
    mov  x10, #COW_SVC_OFF
    add  x9, x9, x10
    mov  w11, #0                // mask
    mov  w12, #0
1:  uxtw x13, w12
    add  x13, x9, x13, lsl #8
    ldr  w14, [x13, #0]
    cbz  w14, 2f
    mov  w15, #1
    lsl  w15, w15, w12
    orr  w11, w11, w15
2:  add  w12, w12, #1
    cmp  w12, #COW_SVC_MAX
    b.lo 1b

    mov  w0, w11                // active_srv_mask
    ldr  w1, [sp, #96]          // dst_port
    mov  w2, #1                 // target_ns_has_plumb = 1
    mov  w3, #0                 // queue_depth = 0
    invoke plumb_route_decide
    cmp  w0, #200
    b.ne 568f

    // Invoke target /srv/<dst_port> capsule via svc_execute_sandboxed
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x9, x9, x10
    mov  x10, #COW_SVC_OFF
    add  x9, x9, x10
    ldr  w11, [sp, #96]
    uxtw x11, w11
    add  x9, x9, x11, lsl #8
    add  x0, x9, #0x20          // route_ptr
    ldr  w1, [x9, #0x14]        // route_len
    ldr  x2, [sp, #104]         // param
    mov  w3, #0
    bl   svc_execute_sandboxed
    cmp  w0, #200
    b.ne 568f
    str  x1, [sp, #112]
    add  x0, x24, #0x60000
    addr x1, str_plumb_ok1      // {"ok":true,"delivered_port":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_rcpu_ok2       // ,"result":
    bl   buf_puts
    ldr  x1, [sp, #112]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

5612:// Tool 25: adamant_kv_scan (optional "prefix")
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_prefix
    mov  w3, #8
    add  x4, sp, #384
    mov  w5, #64
    bl   json_extract_str
    cmn  x0, #1
    csel w2, wzr, w0, eq
    add  x0, x24, #0x60000
    add  x1, sp, #384
    bl   format_kv_scan_json
    b    570f

5613:// Tool 26: adamant_tls_cert ("cert_list_hex", "cert_count", optional "cert_alg"=0, optional "commit"=true)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_certhex
    mov  w3, #15
    add  x4, x24, #0x10000
    mov  w5, #12288
    bl   json_extract_str
    cmn  x0, #1
    b.eq 569f
    mov  w1, w0
    add  x0, x24, #0x10000
    add  x2, x24, #0x14000
    bl   hex_decode_bytes
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]          // raw_len (128..6144)

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_certcnt
    mov  w3, #12
    bl   json_extract_int
    cmn  x0, #1
    mov  w9, #1
    csel w0, w9, w0, eq
    str  w0, [sp, #100]         // cert_count (1..4)

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_certalg
    mov  w3, #10
    bl   json_extract_int
    cmn  x0, #1
    csel w0, wzr, w0, eq
    and  w0, w0, #1
    str  w0, [sp, #112]         // cert_alg (0=P256, 1=Ed25519)

    ldr  w0, [sp, #76]          // authed
    ldr  w1, [sp, #96]          // raw_len
    ldr  w2, [sp, #100]         // cert_count
    invoke tls13_cert_chain_admit
    cmp  w0, #200
    b.ne 569f

    // Verify exact RFC 8446 CertificateEntry framing across all cert_count entries before live install!
    add  x10, x24, #0x14000
    ldr  w11, [sp, #96]         // raw_len
    mov  w12, #0                // cursor
    mov  w13, #0                // parsed_entries
56131:
    cmp  w12, w11
    b.hs 56132f
    add  w14, w12, #5
    cmp  w14, w11
    b.hi 569f
    add  x15, x10, w12, uxtw
    ldrb w16, [x15, #0]
    ldrb w17, [x15, #1]
    lsl  w16, w16, #16
    orr  w16, w16, w17, lsl #8
    ldrb w17, [x15, #2]
    orr  w16, w16, w17          // cert_der_len
    cmp  w16, #100
    b.lo 569f
    ldrb w17, [x15, #3]
    cmp  w17, #0x30             // ASN.1 SEQUENCE
    b.ne 569f
    add  w12, w12, #3
    add  w12, w12, w16
    add  w14, w12, #2
    cmp  w14, w11
    b.hi 569f
    add  x15, x10, w12, uxtw
    ldrb w16, [x15, #0]
    ldrb w17, [x15, #1]
    lsl  w16, w16, #8
    orr  w16, w16, w17          // ext_len
    add  w12, w14, w16
    cmp  w12, w11
    b.hi 569f
    add  w13, w13, #1
    b    56131b
56132:
    ldr  w14, [sp, #100]
    cmp  w13, w14
    b.ne 569f

    // Install into active TLS 1.3 STATE & mirror into Staged + Live COW_TLS_OFF!
    add  x0, x19, #0x2000       // ST_TLS_CERT_LIST
    add  x1, x24, #0x14000
    ldr  w2, [sp, #96]
    uxtw x2, w2
    bl   mem_copy_bytes

    ldr  w9, [sp, #112]
    str  w9, [x19, #ST_TLS_CERT_ALG]
    ldr  w9, [sp, #100]
    str  w9, [x19, #ST_TLS_CERT_COUNT]
    ldr  w9, [sp, #96]
    str  w9, [x19, #ST_TLS_CERT_LIST_LEN]
    mov  w9, #1
    str  w9, [x19, #ST_TLS_CERT_CUSTOM]

    mov  w14, #0                // pass 0 = Stage, pass 1 = Live
56133:
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_STAGE_COW_OFF
    mov  x11, #WS_LIVE_COW_OFF
    cmp  w14, #0
    csel x10, x10, x11, eq
    add  x9, x9, x10
    mov  x10, #COW_TLS_OFF
    add  x9, x9, x10
    mov  w10, #1
    str  w10, [x9, #0x00]
    ldr  w10, [sp, #112]
    str  w10, [x9, #0x04]
    ldr  w10, [sp, #100]
    str  w10, [x9, #0x08]
    ldr  w10, [sp, #96]
    str  w10, [x9, #0x0C]
    str  w14, [sp, #116]
    add  x0, x9, #0x10
    add  x1, x19, #0x2000
    uxtw x2, w10
    bl   mem_copy_bytes
    ldr  w14, [sp, #116]
    add  w14, w14, #1
    cmp  w14, #2
    b.lo 56133b

    mov  x9, #1
    bfi  x21, x9, #56, #1       // staged_dirty = 1

    addr x0, str_aud_mcp_tlsc
    mov  w1, #20
    mov  w2, #200
    bl   audit_record_event

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_commit
    mov  w3, #8
    bl   json_extract_int
    mov  w14, #0
    cmp  x0, #1
    b.ne 56135f
    bl   storage_commit_staged
    cbz  x0, 566f
    mov  w14, #1
56135:
    str  w14, [sp, #120]
    add  x0, x24, #0x60000
    addr x1, str_tlsc_ok1       // {"ok":true,"tls_cert_custom":true,"cert_count":
    bl   buf_puts
    ldr  w1, [sp, #100]
    bl   buf_put_u64
    addr x1, str_tlsc_ok2       // ,"cert_list_bytes":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_tlsc_ok3       // ,"committed":
    bl   buf_puts
    ldr  w14, [sp, #120]
    addr x1, str_true
    addr x10, str_false
    cmp  w14, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

5614:// Tool 27: adamant_about (OPEN public project documentation, architecture, proofs & AWS launch instructions!)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_topic
    mov  w3, #7
    add  x4, sp, #384
    mov  w5, #48
    bl   json_extract_str
    cmn  x0, #1
    b.ne 56141f
    strb wzr, [sp, #384]
56141:
    add  x0, sp, #384
    bl   select_about_topic_str // returns x1 = str_about_* JSON string
    add  x0, x24, #0x60000
    bl   buf_puts
    b    570f

561:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_venti_405
    bl   buf_puts
    b    570f
5615:mov w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_ns_404
    bl   buf_puts
    b    570f
562:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_cap_403
    bl   buf_puts
    b    570f

563:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_bad_sig
    bl   buf_puts
    b    570f
564:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_unproven
    bl   buf_puts
    b    570f
565:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_cas_409
    bl   buf_puts
    b    570f
566:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_commit
    bl   buf_puts
    b    570f
567:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_bad_put
    bl   buf_puts
    b    570f
568:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_not_found
    bl   buf_puts
    b    570f
569:mov  w9, #1
    str  w9, [sp, #92]
    add  x0, x24, #0x60000
    addr x1, str_err_bad_args
    bl   buf_puts

570:add  x10, x24, #0x60000
    sub  w14, w0, w10
    str  w14, [sp, #96]
    ldr  x0, [sp, #616]
    addr x1, str_mcp_res_open
    bl   buf_puts
    add  x1, x24, #0x60000
    ldr  w2, [sp, #96]
    bl   buf_put_json_escaped
    addr x1, str_mcp_res_mid
    bl   buf_puts
    ldr  w9, [sp, #92]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    mov  w9, #'}'
    strb w9, [x0], #1

578:mov  w9, #'}'
    strb w9, [x0], #1
    b    492b

// Classify null-terminated topic string at x0 via totality-proven BAIFAI about_topic_select -> returns x1 = str_about_*
select_about_topic_str:
    stp  x29, x30, [sp, #-16]!
    mov  x9, x0
    mov  w0, #0
    mov  w1, #0
    mov  w2, #0
    ldrb w10, [x9, #0]
    cbz  w10, 1f
    orr  w0, w10, #0x20
    ldrb w10, [x9, #1]
    cbz  w10, 1f
    orr  w1, w10, #0x20
    ldrb w10, [x9, #2]
    cbz  w10, 1f
    ldrb w10, [x9, #3]
    cbz  w10, 1f
    orr  w2, w10, #0x20
1:  invoke about_topic_select
    cmp  w0, #2
    b.eq 2f
    cmp  w0, #3
    b.eq 3f
    cmp  w0, #4
    b.eq 4f
    cmp  w0, #5
    b.eq 5f
    addr x1, str_about_overview
    ldp  x29, x30, [sp], #16
    ret
2:  addr x1, str_about_aws
    ldp  x29, x30, [sp], #16
    ret
3:  addr x1, str_about_arch
    ldp  x29, x30, [sp], #16
    ret
4:  addr x1, str_about_security
    ldp  x29, x30, [sp], #16
    ret
5:  addr x1, str_about_protocols
    ldp  x29, x30, [sp], #16
    ret

580:addr x1, str_rpc_err_405
    b    490b
582:addr x1, str_rpc_err_401
    b    490b
584:addr x1, str_rpc_err_400
    b    490b

900:// Malformed HTTP request -> 400 Bad Request
    mov  x0, #400
    mov  x1, #1
    mov  x2, #1
    ldr  w3, [sp, #768]
    invoke beacon_headers
    mov  x3, x0
    mov  x0, #400
    mov  x1, #30
    mov  x2, #1
    invoke beacon_reply_pack
    mov  x23, x0
    addr x1, str_err_bad_args
    b    490b

999:sub  x0, x0, x24
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #800
    ret

// ============================================================================
// Host Classification, RFC 9110 Byte-Range Parser, & `baifai-docs` MCP Engine
// ============================================================================

// Classify HTTP Host header (x0 = req_ptr, w1 = hdr_len, x2 = scratch64):
// Returns w0: 0 = ip/local/adamant, 1 = baifai.dev, 2 = www.baifai.dev, 3 = foreign host (when mcp_docs_count > 0)
classify_http_host:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2

    addr x2, str_hdr_host
    mov  w3, #7                 // "\r\nhost:"
    bl   find_header_ci
    cbz  x0, 7f

    add  x10, x22, w23, uxtw
    mov  w11, #0
1:  cmp  x0, x10
    b.hs 2f
    ldrb w12, [x0], #1
    cmp  w12, #':'
    b.eq 2f
    cmp  w12, #32
    b.ls 2f
    cmp  w11, #60
    b.hs 8f
    cmp  w12, #'A'
    b.lo 11f
    cmp  w12, #'Z'
    b.hi 11f
    add  w12, w12, #32
11: strb w12, [x24, w11, uxtw]
    add  w11, w11, #1
    b    1b
2:  strb wzr, [x24, w11, uxtw]
    cbz  w11, 7f

    mov  x0, x24
    addr x1, str_host_baifai
    bl   str_eq
    cbz  w0, 3f
    mov  w0, #1                 // baifai.dev
    b    9f
3:  mov  x0, x24
    addr x1, str_host_www_baifai
    bl   str_eq
    cbz  w0, 4f
    mov  w0, #2                 // www.baifai.dev
    b    9f
4:  // Allow IPv4 literals (digits & dots), "localhost", "adamant.local", "adamant.baifai.dev" as host_kind = 0
    mov  x0, x24
    addr x1, str_host_adamant
    bl   str_eq
    cbnz w0, 7f
    mov  x0, x24
    addr x1, str_host_adamant_loc
    bl   str_eq
    cbnz w0, 7f
    mov  x0, x24
    addr x1, str_host_localhost
    bl   str_eq
    cbnz w0, 7f
    mov  w11, #0
5:  ldrb w12, [x24, w11, uxtw]
    cbz  w12, 7f
    cmp  w12, #'.'
    b.eq 51f
    cmp  w12, #'0'
    b.lo 6f
    cmp  w12, #'9'
    b.hi 6f
51: add  w11, w11, #1
    b    5b
6:  addr x9, mcp_docs_count
    ldr  w9, [x9]
    cbz  w9, 7f
8:  mov  w0, #3                 // foreign Host on baifai.dev
    b    9f
7:  mov  w0, #0
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Parse RFC 9110 Range header (x0 = req_ptr, w1 = hdr_len):
// Returns w0 = range_mode (0=none, 1=start-end, 2=start-, 3=-suffix, 4=invalid), x1 = r_a, x2 = r_b
parse_http_range:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1

    addr x2, str_hdr_range
    mov  w3, #8                 // "\r\nrange:"
    bl   find_header_ci
    cbz  x0, 70f

    add  x10, x22, w23, uxtw
    add  x11, x0, #6
    cmp  x11, x10
    b.hi 80f
    // Match "bytes="
    ldrb w9, [x0, #0]
    orr  w9, w9, #0x20
    cmp  w9, #'b'
    b.ne 80f
    ldrb w9, [x0, #1]
    orr  w9, w9, #0x20
    cmp  w9, #'y'
    b.ne 80f
    ldrb w9, [x0, #2]
    orr  w9, w9, #0x20
    cmp  w9, #'t'
    b.ne 80f
    ldrb w9, [x0, #3]
    orr  w9, w9, #0x20
    cmp  w9, #'e'
    b.ne 80f
    ldrb w9, [x0, #4]
    orr  w9, w9, #0x20
    cmp  w9, #'s'
    b.ne 80f
    ldrb w9, [x0, #5]
    cmp  w9, #'='
    b.ne 80f
    add  x12, x0, #6

    ldrb w9, [x12, #0]
    cmp  w9, #'-'
    b.eq 30f                    // suffix "-N"

    // Must start with digit
    cmp  w9, #'0'
    b.lo 80f
    cmp  w9, #'9'
    b.hi 80f
    mov  x13, #0
    mov  x14, #10
10: cmp  x12, x10
    b.hs 80f
    ldrb w9, [x12], #1
    cmp  w9, #'-'
    b.eq 20f
    cmp  w9, #'0'
    b.lo 80f
    cmp  w9, #'9'
    b.hi 80f
    sub  w9, w9, #'0'
    madd x13, x13, x14, x9
    b    10b

20: // After '-': either CR/LF/space (mode 2 = start-) or digits (mode 1 = start-end)
    cmp  x12, x10
    b.hs 25f
    ldrb w9, [x12]
    cmp  w9, #13
    b.eq 25f
    cmp  w9, #10
    b.eq 25f
    cmp  w9, #' '
    b.eq 25f
    cmp  w9, #'0'
    b.lo 80f
    cmp  w9, #'9'
    b.hi 80f
    mov  x15, #0
21: cmp  x12, x10
    b.hs 22f
    ldrb w9, [x12], #1
    cmp  w9, #13
    b.eq 22f
    cmp  w9, #10
    b.eq 22f
    cmp  w9, #' '
    b.eq 22f
    cmp  w9, #'0'
    b.lo 80f
    cmp  w9, #'9'
    b.hi 80f
    sub  w9, w9, #'0'
    madd x15, x15, x14, x9
    b    21b
22: mov  w0, #1                 // mode 1: start-end
    mov  x1, x13
    mov  x2, x15
    b    90f
25: mov  w0, #2                 // mode 2: start-
    mov  x1, x13
    mov  x2, #0
    b    90f

30: add  x12, x12, #1
    cmp  x12, x10
    b.hs 80f
    ldrb w9, [x12]
    cmp  w9, #'0'
    b.lo 80f
    cmp  w9, #'9'
    b.hi 80f
    mov  x13, #0
    mov  x14, #10
31: cmp  x12, x10
    b.hs 32f
    ldrb w9, [x12], #1
    cmp  w9, #13
    b.eq 32f
    cmp  w9, #10
    b.eq 32f
    cmp  w9, #' '
    b.eq 32f
    cmp  w9, #'0'
    b.lo 80f
    cmp  w9, #'9'
    b.hi 80f
    sub  w9, w9, #'0'
    madd x13, x13, x14, x9
    b    31b
32: mov  w0, #3                 // mode 3: -suffix
    mov  x1, x13
    mov  x2, #0
    b    90f

70: mov  w0, #0
    mov  x1, #0
    mov  x2, #0
    b    90f
80: mov  w0, #4                 // invalid syntax -> 416
    mov  x1, #0
    mov  x2, #0
90: ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Extract top-level (brace depth == 1) JSON-RPC "id" raw token into out32 at x2 (x0 = body_ptr, w1 = body_len)
json_extract_top_id:
    add  x10, x0, w1, uxtw      // end
    mov  w11, #0                // brace depth
    mov  w12, #0                // in_string
1:  cmp  x0, x10
    b.hs 7f
    ldrb w9, [x0], #1
    cbz  w12, 2f
    cmp  w9, #'\\'
    b.ne 12f
    cmp  x0, x10
    b.hs 7f
    add  x0, x0, #1
    b    1b
12: cmp  w9, #'"'
    b.ne 1b
    mov  w12, #0
    b    1b
2:  cmp  w9, #'"'
    b.ne 3f
    // Entering string at x0: if depth == 1, check if key is id" followed by ':'
    cmp  w11, #1
    b.ne 25f
    add  x13, x0, #3
    cmp  x13, x10
    b.hi 25f
    ldrb w14, [x0, #0]
    cmp  w14, #'i'
    b.ne 25f
    ldrb w14, [x0, #1]
    cmp  w14, #'d'
    b.ne 25f
    ldrb w14, [x0, #2]
    cmp  w14, #'"'
    b.ne 25f
    add  x13, x0, #3
21: cmp  x13, x10
    b.hs 7f
    ldrb w14, [x13]
    cmp  w14, #32
    b.hi 22f
    add  x13, x13, #1
    b    21b
22: cmp  w14, #':'
    b.eq 4f
25: mov  w12, #1
    b    1b
3:  cmp  w9, #'{'
    b.ne 31f
    add  w11, w11, #1
    b    1b
31: cmp  w9, #'}'
    b.ne 1b
    subs w11, w11, #1
    b    1b

4:  // Found top-level "id" : at x13 + 1
    add  x0, x13, #1
41: cmp  x0, x10
    b.hs 7f
    ldrb w9, [x0]
    cmp  w9, #32
    b.hi 42f
    add  x0, x0, #1
    b    41b
42: mov  w11, #0
    cmp  w9, #'"'
    b.eq 5f
43: cmp  x0, x10
    b.hs 6f
    cmp  w11, #28
    b.hs 6f
    ldrb w9, [x0], #1
    cmp  w9, #','
    b.eq 6f
    cmp  w9, #'}'
    b.eq 6f
    cmp  w9, #32
    b.ls 6f
    strb w9, [x2, w11, uxtw]
    add  w11, w11, #1
    b    43b
5:  strb w9, [x2], #1
    add  x0, x0, #1
51: cmp  x0, x10
    b.hs 52f
    cmp  w11, #26
    b.hs 52f
    ldrb w9, [x0], #1
    strb w9, [x2, w11, uxtw]
    add  w11, w11, #1
    cmp  w9, #'"'
    b.ne 51b
52: strb wzr, [x2, w11, uxtw]
    ret
6:  cbz  w11, 7f
    strb wzr, [x2, w11, uxtw]
    ret
7:  mov  w9, #'n'
    strb w9, [x2, #0]
    mov  w9, #'u'
    strb w9, [x2, #1]
    mov  w9, #'l'
    strb w9, [x2, #2]
    strb w9, [x2, #3]
    strb wzr, [x2, #4]
    ret

// Verify HTTP header value at x0 (up to x1 = hdr_end) equals NUL-terminated string at x2 (followed by CR/LF/space/tab)
hdr_val_eq:
1:  ldrb w9, [x2], #1
    cbz  w9, 2f
    cmp  x0, x1
    b.hs 8f
    ldrb w10, [x0], #1
    cmp  w10, w9
    b.ne 8f
    b    1b
2:  cmp  x0, x1
    b.hs 7f
    ldrb w10, [x0]
    cmp  w10, #13
    b.eq 7f
    cmp  w10, #10
    b.eq 7f
    cmp  w10, #' '
    b.eq 7f
    cmp  w10, #9
    b.ne 8f
7:  mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// Case-insensitive prefix match of header value at x0 (up to x1 = hdr_end) against NUL-terminated lowercase prefix x2
hdr_val_starts_ci:
1:  ldrb w9, [x2], #1
    cbz  w9, 7f
    cmp  x0, x1
    b.hs 8f
    ldrb w10, [x0], #1
    cmp  w10, #'A'
    b.lo 2f
    cmp  w10, #'Z'
    b.hi 2f
    add  w10, w10, #32
2:  cmp  w10, w9
    b.ne 8f
    b    1b
7:  mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// Full `baifai-docs` Streamable HTTP MCP Handler (`POST /mcp` when authed == 0 and mcp_docs_count > 0):
// Input:
//   x0 = req_ptr, w1 = hdr_len, x2 = body_ptr, w3 = body_len, x4 = out_ptr,
//   w5 = http_method, w6 = is_tls, w7 = query_len
// Output: x0 = total HTTP response bytes written at out_ptr
mcp_handle_baifai_docs:
    sub  sp, sp, #384
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  x22, x0                // req_ptr
    mov  w23, w1                // hdr_len
    mov  x26, x2                // body_ptr
    mov  w27, w3                // body_len
    mov  x24, x4                // out_ptr
    str  w5, [sp, #72]          // http_method
    str  w6, [sp, #76]          // is_tls
    str  w7, [sp, #80]          // query_len
    str  wzr, [sp, #84]         // is_modern_mcp

    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_HTTP_TX_OFF
    add  x28, x9, x10           // 6 MiB dedicated scratch base

    // 1. Reject query strings on /mcp (/mcp?x=1 -> 404)
    cbnz w7, 804f

    // 2. Reject cross-site Sec-Fetch-Site or foreign Origin (-> 403)
    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_sec_fetch
    mov  w3, #17                // "\r\nsec-fetch-site:"
    bl   find_header_ci
    cbz  x0, 10f
    add  x1, x22, w23, uxtw
    addr x2, str_val_cross_site
    bl   hdr_val_starts_ci
    cbnz w0, 803f

10: mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_origin
    mov  w3, #9                 // "\r\norigin:"
    bl   find_header_ci
    cbz  x0, 12f
    mov  x25, x0
    add  x1, x22, w23, uxtw
    addr x2, str_orig_https
    bl   hdr_val_eq
    cbnz w0, 12f
    mov  x0, x25
    add  x1, x22, w23, uxtw
    addr x2, str_orig_http
    bl   hdr_val_eq
    cbz  w0, 803f

12: // 3. HTTP Method check: OPTIONS -> 204, non-POST -> 405 (Allow: POST)
    ldr  w9, [sp, #72]
    cmp  w9, #6
    b.eq 824f
    cmp  w9, #3
    b.ne 805f

    // 4. Reject Transfer-Encoding (-> 400), body > 65536 (-> 413), non-JSON Content-Type (-> 415)
    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_te
    mov  w3, #20                // "\r\ntransfer-encoding:"
    bl   find_header_ci
    cbnz x0, 800f

    mov  w9, #65536
    cmp  w27, w9
    b.hi 813f

    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_ct_in
    mov  w3, #15                // "\r\ncontent-type:"
    bl   find_header_ci
    cbz  x0, 815f
    add  x1, x22, w23, uxtw
    addr x2, str_val_app_json
    bl   hdr_val_starts_ci
    cbz  w0, 815f

    // 5. Require JSON object starting with '{' (rejects empty & batch '[{}]' -> 400)
    mov  w9, #0
14: cmp  w9, w27
    b.hs 800f
    ldrb w10, [x26, w9, uxtw]
    cmp  w10, #32
    b.hi 15f
    add  w9, w9, #1
    b    14b
15: cmp  w10, #'{'
    b.ne 800f

    // 6. Reject duplicate "method" field in JSON body (-> 400)
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_method
    mov  w3, #8
    bl   find_substr
    cbz  x0, 800f
    add  x10, x26, w27, uxtw
    sub  w1, w10, w0
    addr x2, str_jkey_method
    mov  w3, #8
    bl   find_substr
    cbnz x0, 800f

    // Extract top-level JSON-RPC "id" into [sp + 128 .. 159] and "method" into [sp + 160 .. 223]
    mov  x0, x26
    mov  w1, w27
    add  x2, sp, #128
    bl   json_extract_top_id

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_method
    mov  w3, #8
    add  x4, sp, #160
    mov  w5, #60
    bl   json_extract_str
    cmn  x0, #1
    b.eq 800f

    // 7. Modern MCP header consistency checks (MCP-Method, MCP-Name, io.modelcontextprotocol/protocolVersion)
    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_mcp_method
    mov  w3, #13                // "\r\nmcp-method:"
    bl   find_header_ci
    cbz  x0, 17f
    mov  x25, x0
    add  x10, x22, w23, uxtw
    sub  w1, w10, w0
    addr x2, str_hdr_mcp_method
    mov  w3, #13
    bl   find_header_ci
    cbnz x0, 800f               // duplicate MCP-Method header -> 400!
    mov  x0, x25
    add  x1, x22, w23, uxtw
    add  x2, sp, #160
    bl   hdr_val_eq
    cbz  w0, 800f

17: mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_meta_ver
    mov  w3, #41                // "\"io.modelcontextprotocol/protocolVersion\""
    add  x4, sp, #224
    mov  w5, #32
    bl   json_extract_str
    cmn  x0, #1
    b.eq 175f
    mov  w9, #1
    str  w9, [sp, #84]          // is_modern_mcp = 1
    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_mcp_ver
    mov  w3, #23                // "\r\nmcp-protocol-version:"
    bl   find_header_ci
    cbz  x0, 18f
    add  x1, x22, w23, uxtw
    add  x2, sp, #224
    bl   hdr_val_eq
    cbz  w0, 800f
    b    18f

175:// Validate MCP-Protocol-Version header (if present without _meta) is 2024-11-05 / 2025-* / 2026-*
    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_mcp_ver
    mov  w3, #23
    bl   find_header_ci
    cbz  x0, 18f
    mov  x25, x0
    add  x1, x22, w23, uxtw
    addr x2, str_ver_2025_p
    bl   hdr_val_starts_ci
    cbnz w0, 18f
    mov  x0, x25
    add  x1, x22, w23, uxtw
    addr x2, str_ver_2026_p
    bl   hdr_val_starts_ci
    cbnz w0, 18f
    mov  x0, x25
    add  x1, x22, w23, uxtw
    addr x2, str_ver_2024_11_05
    bl   hdr_val_eq
    cbz  w0, 800f

18: // Check MCP-Name header if present
    mov  x0, x22
    mov  w1, w23
    addr x2, str_hdr_mcp_name
    mov  w3, #11                // "\r\nmcp-name:"
    bl   find_header_ci
    cbz  x0, 20f
    mov  x25, x0
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_name
    mov  w3, #6
    add  x4, sp, #260
    mov  w5, #60
    bl   json_extract_str
    cmn  x0, #1
    b.eq 800f
    mov  x0, x25
    add  x1, x22, w23, uxtw
    add  x2, sp, #260
    bl   hdr_val_eq
    cbz  w0, 800f

20: // Dispatch JSON-RPC method at [sp + 160]
    add  x0, sp, #160
    addr x1, str_rpc_inited
    bl   str_eq
    cbnz w0, 822f               // notifications/initialized -> 202 Accepted (empty body)

    add  x0, sp, #160
    addr x1, str_rpc_init
    bl   str_eq
    cbnz w0, 30f

    add  x0, sp, #160
    addr x1, str_rpc_ping
    bl   str_eq
    cbnz w0, 35f

    add  x0, sp, #160
    addr x1, str_rpc_tlist
    bl   str_eq
    cbnz w0, 40f

    add  x0, sp, #160
    addr x1, str_rpc_rlist
    bl   str_eq
    cbnz w0, 45f

    add  x0, sp, #160
    addr x1, str_rpc_rread
    bl   str_eq
    cbnz w0, 50f

    add  x0, sp, #160
    addr x1, str_rpc_tcall
    bl   str_eq
    cbnz w0, 60f

    // Unknown JSON-RPC method -> JSON-RPC -32601 error
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_err_method
    bl   buf_puts
    b    790f

30: // initialize: echo client's "protocolVersion" (default "2025-11-25") & serverInfo.name = "baifai-docs"
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_proto_ver
    mov  w3, #17                // "\"protocolVersion\""
    add  x4, sp, #260
    mov  w5, #32
    bl   json_extract_str
    cmn  x0, #1
    b.ne 31f
    add  x0, sp, #260
    addr x1, str_ver_2025_11_25
    bl   buf_puts
    add  x10, sp, #260
    sub  w0, w0, w10
31: str  w0, [sp, #88]
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_init_p1
    bl   buf_puts
    add  x1, sp, #260
    ldr  w2, [sp, #88]
    bl   buf_put_json_escaped
    addr x1, str_docs_init_p2
    bl   buf_puts
    b    790f

35: // ping
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_ping_res
    bl   buf_puts
    b    790f

40: // tools/list (precomputed mcp_docs_tools_json)
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_rpc_res_key
    bl   buf_puts
    addr x1, mcp_docs_tools_json
    addr x9, mcp_docs_tools_len
    ldr  w2, [x9]
    bl   buf_putn
    mov  w9, #'}'
    strb w9, [x0], #1
    b    790f

45: // resources/list (precomputed mcp_docs_resources_json)
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_rpc_res_key
    bl   buf_puts
    addr x1, mcp_docs_resources_json
    addr x9, mcp_docs_resources_len
    ldr  w2, [x9]
    bl   buf_putn
    mov  w9, #'}'
    strb w9, [x0], #1
    b    790f

50: // resources/read: match "uri" against mcp_docs_entries[i].url
    add  x4, x28, #0x200000
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_uri
    mov  w3, #5
    mov  w5, #512
    bl   json_extract_str
    cmn  x0, #1
    b.eq 55f
    mov  w14, w0                // uri_len
    add  x15, x28, #0x200000    // uri_ptr
    addr x9,  mcp_docs_count
    ldr  w10, [x9]
    addr x11, mcp_docs_entries
    addr x12, mcp_docs_blob
    mov  w13, #0
51: cmp  w13, w10
    b.hs 55f
    add  x16, x11, x13, lsl #6  // 64B DocEntry
    ldr  w17, [x16, #0x0C]      // url_len
    cmp  w17, w14
    b.ne 53f
    ldr  w9,  [x16, #0x08]      // url_off
    add  x0,  x12, x9
    mov  w1,  #0
52: cmp  w1,  w14
    b.hs 54f
    ldrb w2,  [x0, w1, uxtw]
    ldrb w3,  [x15, w1, uxtw]
    cmp  w2,  w3
    b.ne 53f
    add  w1,  w1, #1
    b    52b
53: add  w13, w13, #1
    b    51b
54: // Matched DocEntry at x16! Emit precomputed read_off (+0x20) / read_len (+0x24)
    str  x16, [sp, #88]
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_rpc_res_key
    bl   buf_puts
    ldr  x16, [sp, #88]
    addr x12, mcp_docs_blob
    ldr  w9,  [x16, #0x20]
    add  x1,  x12, x9
    ldr  w2,  [x16, #0x24]
    bl   buf_putn
    mov  w9, #'}'
    strb w9, [x0], #1
    b    790f
55: // Unknown resource URI -> JSON-RPC error
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_err_res
    bl   buf_puts
    b    790f

60: // tools/call: extract tool "name" and locate "arguments" sub-object
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_name
    mov  w3, #6
    add  x4, sp, #260
    mov  w5, #60
    bl   json_extract_str
    cmn  x0, #1
    b.eq 800f

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_args
    mov  w3, #11                // "\"arguments\""
    bl   find_substr
    cbz  x0, 800f
    str  x0, [sp, #96]          // args_ptr
    add  x10, x26, w27, uxtw
    sub  w10, w10, w0
    str  w10, [sp, #104]        // args_rem_len

    // Gate open public tool access via verified BAIFAI bf_mcp_route_v2 & bf_agent_tool_decide!
    add  x0, sp, #260
    addr x1, str_tool_fetch
    bl   str_eq
    cbnz w0, 62f
    add  x0, sp, #260
    addr x1, str_tool_search
    bl   str_eq
    cbnz w0, 70f

    // Unknown tool -> JSON-RPC error
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_err_tool
    bl   buf_puts
    b    790f

62: // --- Tool 31: `fetch` ---
    mov  w0, #31
    mov  w1, #1
    mov  w2, #0
    mov  w3, #0
    invoke agent_tool_decide
    cmp  w0, #200
    b.ne 803f

    ldr  x0, [sp, #96]
    ldr  w1, [sp, #104]
    addr x2, str_jkey_id
    mov  w3, #4
    add  x4, x28, #0x200000
    mov  w5, #520
    bl   json_extract_str
    cmn  x0, #1
    b.eq 68f
    cmp  w0, #512
    b.hi 68f
    mov  w14, w0                // id_len
    add  x15, x28, #0x200000    // id_ptr
    addr x9,  mcp_docs_count
    ldr  w10, [x9]
    addr x11, mcp_docs_entries
    addr x12, mcp_docs_blob
    mov  w13, #0
63: cmp  w13, w10
    b.hs 68f
    add  x16, x11, x13, lsl #6
    ldr  w17, [x16, #0x04]      // id_len
    cmp  w17, w14
    b.ne 65f
    ldr  w9,  [x16, #0x00]      // id_off
    add  x0,  x12, x9
    mov  w1,  #0
64: cmp  w1,  w14
    b.hs 66f
    ldrb w2,  [x0, w1, uxtw]
    ldrb w3,  [x15, w1, uxtw]
    cmp  w2,  w3
    b.ne 65f
    add  w1,  w1, #1
    b    64b
65: add  w13, w13, #1
    b    63b
66: // Found section at x16! Emit content[0].text (doc_esc) + structuredContent (doc) [+ resultType]
    str  x16, [sp, #88]
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_tcall_open // ,"result":{"content":[{"type":"text","text":"
    bl   buf_puts
    ldr  x16, [sp, #88]
    addr x12, mcp_docs_blob
    ldr  w9,  [x16, #0x18]      // doc_esc_off
    add  x1,  x12, x9
    ldr  w2,  [x16, #0x1C]      // doc_esc_len
    bl   buf_putn
    addr x1, str_docs_tcall_sc  // "}],"structuredContent":
    bl   buf_puts
    ldr  x16, [sp, #88]
    addr x12, mcp_docs_blob
    ldr  w9,  [x16, #0x10]      // doc_off
    add  x1,  x12, x9
    ldr  w2,  [x16, #0x14]      // doc_len
    bl   buf_putn
    ldr  w9, [sp, #84]
    cbz  w9, 67f
    addr x1, str_docs_rtype
    bl   buf_puts
67: addr x1, str_two_rbrace
    bl   buf_puts
    b    790f

68: // fetch tool error (isError: true)
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_tool_err
    bl   buf_puts
    b    790f

70: // --- Tool 30: `search` (scored via totality-proven BAIFAI bf_mcp_doc_heading_bonus!) ---
    mov  w0, #30
    mov  w1, #1
    mov  w2, #0
    mov  w3, #0
    invoke agent_tool_decide
    cmp  w0, #200
    b.ne 803f

    ldr  x0, [sp, #96]
    ldr  w1, [sp, #104]
    addr x2, str_jkey_query
    mov  w3, #7                 // "\"query\""
    add  x4, x28, #0x200000
    mov  w5, #600
    bl   json_extract_str
    cmn  x0, #1
    b.eq 68b
    cbz  w0, 68b
    cmp  w0, #512
    b.hi 68b
    str  w0, [sp, #108]         // query_len (1..512)

    // Zero scores & search scratch at x28 + 0x210000 (20 KiB = 0x5000)
    add  x0, x28, #0x210000
    mov  x1, #0x5000
    bl   mem_zero_bytes

    // Scratch layout inside x28 + 0x210000 (page-aligned 12-bit<<12 immediate offsets):
    //   +0x0000: u32 scores[1024]
    //   +0x1000: u32 q_words[64]
    //   +0x2000: u32 q_keys[64]
    //   +0x3000: u32 top_docs[8]
    //   +0x4000: char term_buf[128]
    str  wzr, [sp, #112]        // q_word_cnt
    str  wzr, [sp, #116]        // q_key_cnt
    str  wzr, [sp, #120]        // saw_baifai
    str  wzr, [sp, #124]        // baifai_wid

    mov  w25, #0                // cursor in query
71: ldr  w9, [sp, #108]
    cmp  w25, w9
    b.hs 75f
    add  x10, x28, #0x200000
    ldrb w11, [x10, w25, uxtw]
    // Check ASCII alphanumeric
    cmp  w11, #'0'
    b.lo 712f
    cmp  w11, #'9'
    b.ls 715f
    orr  w11, w11, #0x20
    cmp  w11, #'a'
    b.lo 712f
    cmp  w11, #'z'
    b.ls 715f
712:add  w25, w25, #1
    b    71b

715:// Collect word into term_buf (x28 + 0x214000)
    add  x12, x28, #0x210000
    add  x12, x12, #0x4000
    mov  w13, #0                // tlen
716:ldr  w9, [sp, #108]
    cmp  w25, w9
    b.hs 718f
    add  x10, x28, #0x200000
    ldrb w11, [x10, w25, uxtw]
    cmp  w11, #'0'
    b.lo 718f
    cmp  w11, #'9'
    b.ls 717f
    orr  w11, w11, #0x20
    cmp  w11, #'a'
    b.lo 718f
    cmp  w11, #'z'
    b.hi 718f
717:cmp  w13, #120
    b.hs 7175f
    strb w11, [x12, w13, uxtw]
    add  w13, w13, #1
7175:add w25, w25, #1
    b    716b

718:// Stem trailing 's' if tlen > 4 and !endswith("ss")
    cmp  w13, #4
    b.ls 72f
    sub  w14, w13, #1
    ldrb w15, [x12, w14, uxtw]
    cmp  w15, #'s'
    b.ne 72f
    sub  w16, w13, #2
    ldrb w15, [x12, w16, uxtw]
    cmp  w15, #'s'
    b.eq 72f
    mov  w13, w14
72: strb wzr, [x12, w13, uxtw]

    // Lookup (x12, w13) in mcp_docs_words (24B stride: w_off, w_len, p_start, p_cnt, is_stop, pad)
    addr x9,  mcp_docs_word_count
    ldr  w9,  [x9]
    addr x10, mcp_docs_words
    addr x11, mcp_docs_blob
    mov  w14, #0                // wid
721:cmp  w14, w9
    b.hs 729f                   // word not in vocab
    mov  x15, #24
    mul  x15, x14, x15
    add  x15, x10, x15          // WordEntry*
    ldr  w16, [x15, #0x04]      // w_len
    cmp  w16, w13
    b.ne 724f
    ldr  w17, [x15, #0x00]      // w_off
    add  x0,  x11, x17
    mov  w1,  #0
722:cmp  w1,  w13
    b.hs 73f                    // matched wid = w14, WordEntry* = x15!
    ldrb w2,  [x0, w1, uxtw]
    ldrb w3,  [x12, w1, uxtw]
    cmp  w2,  w3
    b.ne 724f
    add  w1,  w1, #1
    b    722b
724:add  w14, w14, #1
    b    721b

729:// Unknown non-stopword: record sentinel 0xFFFFFFFF in q_keys so extra words prevent false exact match
    ldr  w0, [sp, #116]
    cmp  w0, #60
    b.hs 71b
    add  x1, x28, #0x210000
    add  x1, x1, #0x2000
    mov  w2, #-1
    str  w2, [x1, w0, uxtw #2]
    add  w0, w0, #1
    str  w0, [sp, #116]
    b    71b

73: // Check if wid w14 already seen in q_words
    add  x0, x28, #0x210000
    add  x1, x0, #0x1000        // q_words
    ldr  w2, [sp, #112]         // q_word_cnt
    mov  w3, #0
731:cmp  w3, w2
    b.hs 733f
    ldr  w4, [x1, w3, uxtw #2]
    cmp  w4, w14
    b.eq 71b                    // duplicate query term -> skip
    add  w3, w3, #1
    b    731b
733:cmp  w2, #60
    b.hs 71b
    str  w14, [x1, w2, uxtw #2]
    add  w2, w2, #1
    str  w2, [sp, #112]

    // If !is_stop: check if "baifai", else append wid to q_keys
    ldr  w3, [x15, #0x10]       // is_stop
    cbnz w3, 738f
    str  x15, [sp, #320]
    str  w14, [sp, #328]
    mov  x0, x12
    addr x1, str_word_baifai
    bl   str_eq
    ldr  x15, [sp, #320]
    ldr  w14, [sp, #328]
    cbz  w0, 736f
    mov  w9, #1
    str  w9,  [sp, #120]        // saw_baifai = 1
    str  w14, [sp, #124]        // baifai_wid
    b    738f
736:add  x1, x28, #0x210000
    add  x1, x1, #0x2000        // q_keys
    ldr  w2, [sp, #116]
    cmp  w2, #60
    b.hs 738f
    str  w14, [x1, w2, uxtw #2]
    add  w2, w2, #1
    str  w2, [sp, #116]

738:// Accumulate postings for WordEntry* x15 into scores[]
    ldr  w1, [x15, #0x08]       // p_start
    ldr  w2, [x15, #0x0C]       // p_cnt
    cbz  w2, 71b
    addr x3, mcp_docs_postings
    add  x3, x3, x1, lsl #3
    add  x4, x28, #0x210000     // scores[]
739:ldp  w5, w6, [x3], #8       // doc_idx, score_milli
    ldr  w7, [x4, w5, uxtw #2]
    add  w7, w7, w6
    str  w7, [x4, w5, uxtw #2]
    subs w2, w2, #1
    b.ne 739b
    b    71b

75: // Finished scanning query terms! If q_key_cnt == 0 && saw_baifai == 1, set q_keys = [baifai_wid]
    ldr  w9, [sp, #116]
    cbnz w9, 752f
    ldr  w10, [sp, #120]
    cbz  w10, 752f
    ldr  w11, [sp, #124]
    add  x1, x28, #0x210000
    add  x1, x1, #0x2000
    str  w11, [x1, #0]
    mov  w9, #1
    str  w9, [sp, #116]

752:// Apply totality-proven BAIFAI bf_mcp_doc_heading_bonus across all docs with scores[i] > 0!
    mov  w25, #0                // doc_idx
753:addr x9, mcp_docs_count
    ldr  w9, [x9]
    cmp  w25, w9
    b.hs 77f
    add  x10, x28, #0x210000
    ldr  w0, [x10, w25, uxtw #2]// base_score
    cbz  w0, 769f
    addr x11, mcp_docs_entries
    add  x11, x11, x25, lsl #6
    ldr  w12, [x11, #0x3C]      // h_cnt
    cbz  w12, 769f
    ldr  w13, [x11, #0x38]      // h_start
    addr x14, mcp_docs_headings
    add  x14, x14, x13, lsl #2
    add  x15, x10, #0x2000      // q_keys
    ldr  w16, [sp, #116]        // q_key_cnt
    mov  w1, #1                 // all_matched = 1
    mov  w2, #0                 // h_idx
755:cmp  w2, w12
    b.hs 760f
    ldr  w3, [x14, w2, uxtw #2] // hk wid
    mov  w4, #0
756:cmp  w4, w16
    b.hs 758f                   // hk not in q_keys -> all_matched = 0
    ldr  w5, [x15, w4, uxtw #2]
    cmp  w5, w3
    b.eq 757f
    add  w4, w4, #1
    b    756b
757:add  w2, w2, #1
    b    755b
758:mov  w1, #0
760:cmp  w12, w16
    cset w2, eq                 // exact_term_count_eq
    invoke mcp_doc_heading_bonus
    add  x10, x28, #0x210000
    str  w0, [x10, w25, uxtw #2]
769:add  w25, w25, #1
    b    753b

77: // Pick up to 8 top-scoring docs into top_docs (x28 + 0x213000)
    addr x9, mcp_docs_count
    ldr  w9, [x9]
    add  x10, x28, #0x210000    // scores[]
    add  x11, x10, #0x3000      // top_docs[]
    mov  w12, #0                // out_cnt
771:cmp  w12, #8
    b.hs 78f
    mov  w13, #0                // best_score
    mov  w14, #0                // best_idx
    mov  w15, #0
772:cmp  w15, w9
    b.hs 774f
    ldr  w16, [x10, w15, uxtw #2]
    cmp  w16, w13
    b.ls 773f
    mov  w13, w16
    mov  w14, w15
773:add  w15, w15, #1
    b    772b
774:cbz  w13, 78f
    str  w14, [x11, w12, uxtw #2]
    str  wzr, [x10, w14, uxtw #2]
    add  w12, w12, #1
    b    771b

78: // Format search response with matching escaped content[0].text and structuredContent.results!
    str  w12, [sp, #112]        // hit_cnt
    mov  x0, x28
    addr x1, str_rpc_open
    bl   buf_puts
    add  x1, sp, #128
    bl   buf_puts
    addr x1, str_docs_srch_open // ,"result":{"content":[{"type":"text","text":"{\"results\":[
    bl   buf_puts

    mov  w25, #0
781:ldr  w12, [sp, #112]
    cmp  w25, w12
    b.hs 783f
    cbz  w25, 782f
    mov  w9, #','
    strb w9, [x0], #1
782:add  x11, x28, #0x210000
    add  x11, x11, #0x3000
    ldr  w14, [x11, w25, uxtw #2]
    addr x15, mcp_docs_entries
    add  x15, x15, x14, lsl #6
    addr x16, mcp_docs_blob
    ldr  w9,  [x15, #0x30]      // cite_esc_off
    add  x1,  x16, x9
    ldr  w2,  [x15, #0x34]      // cite_esc_len
    bl   buf_putn
    add  w25, w25, #1
    b    781b

783:addr x1, str_docs_srch_mid  // ]}"},{"structuredContent":{"results":[ -> exact!
    bl   buf_puts

    mov  w25, #0
784:ldr  w12, [sp, #112]
    cmp  w25, w12
    b.hs 786f
    cbz  w25, 785f
    mov  w9, #','
    strb w9, [x0], #1
785:add  x11, x28, #0x210000
    add  x11, x11, #0x3000
    ldr  w14, [x11, w25, uxtw #2]
    addr x15, mcp_docs_entries
    add  x15, x15, x14, lsl #6
    addr x16, mcp_docs_blob
    ldr  w9,  [x15, #0x28]      // cite_off
    add  x1,  x16, x9
    ldr  w2,  [x15, #0x2C]      // cite_len
    bl   buf_putn
    add  w25, w25, #1
    b    784b

786:addr x1, str_rbrack_rbrace  // ]}
    bl   buf_puts
    ldr  w9, [sp, #84]
    cbz  w9, 787f
    addr x1, str_docs_rtype
    bl   buf_puts
787:addr x1, str_two_rbrace     // }}
    bl   buf_puts

790:// Write 200 OK JSON headers + payload from x28..x0 into x24
    sub  x3, x0, x28
    str  x3, [sp, #336]
    mov  x0, #200
    mov  x1, #1
    mov  x2, #1
    ldr  w3, [sp, #76]          // is_tls
    invoke beacon_headers
    mov  x3, x0
    mov  x0, #200
    mov  x1, #21                // action 21 -> emits X-Robots-Tag: noindex & skips CSP
    mov  x2, #1
    invoke beacon_reply_pack
    mov  x1, x0
    mov  x0, x24
    addr x2, str_mime_json
    ldr  x3, [sp, #336]
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers
    mov  x1, x28
    ldr  w2, [sp, #336]
    bl   buf_putn
    b    990f

822:// 202 Accepted (notifications/initialized -> empty body)
    mov  w9, #202
    mov  w10, #21
    b    890f
824:// 204 No Content (OPTIONS)
    mov  w9, #204
    mov  w10, #19
    b    890f
800:mov  w9, #400
    mov  w10, #24
    b    890f
803:mov  w9, #403
    mov  w10, #23
    b    890f
804:mov  w9, #404
    mov  w10, #24
    b    890f
805:mov  w9, #405
    mov  w10, #20               // action 20 -> Allow: POST
    b    890f
813:mov  w9, #413
    mov  w10, #24
    b    890f
815:mov  w9, #415
    mov  w10, #24
890:str  w9,  [sp, #336]
    str  w10, [sp, #340]
    mov  w0, w9
    mov  x1, #1
    mov  x2, #1
    ldr  w3, [sp, #76]
    invoke beacon_headers
    mov  x3, x0
    ldr  w0, [sp, #336]
    ldr  w1, [sp, #340]
    mov  x2, #0
    invoke beacon_reply_pack
    mov  x1, x0
    mov  x0, x24
    mov  x2, #0
    mov  x3, #0
    mov  x4, #0
    mov  x5, #0
    mov  w6, #0
    bl   write_http_headers

990:sub  x0, x0, x24
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #384
    ret

// ============================================================================
// Read-Only Protocol Constants, HTTP Headers, Prometheus Metrics & MCP Schemas
// ============================================================================
.section .rodata.boot,"a"

str_imds_put_tok:
    .asciz "PUT /latest/api/token HTTP/1.1\r\nHost: 169.254.169.254\r\nX-aws-ec2-metadata-token-ttl-seconds: 21600\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
str_imds_get_iid:
    .asciz "GET /latest/meta-data/instance-id HTTP/1.1\r\nHost: 169.254.169.254\r\nX-aws-ec2-metadata-token: "
str_imds_get_ud:
    .asciz "GET /latest/user-data HTTP/1.1\r\nHost: 169.254.169.254\r\nX-aws-ec2-metadata-token: "
str_imds_tail:
    .asciz "\r\nConnection: close\r\n\r\n"
str_adamant_tok_key:
    .asciz "ADAMANT_TOKEN="
str_baifai_tok_key:
    .asciz "BAIFAI_TOKEN="

str_http_200: .asciz "HTTP/1.1 200 OK\r\n"
str_http_201: .asciz "HTTP/1.1 201 Created\r\n"
str_http_202: .asciz "HTTP/1.1 202 Accepted\r\n"
str_http_204: .asciz "HTTP/1.1 204 No Content\r\n"
str_http_206: .asciz "HTTP/1.1 206 Partial Content\r\n"
str_http_301: .asciz "HTTP/1.1 301 Moved Permanently\r\n"
str_http_304: .asciz "HTTP/1.1 304 Not Modified\r\n"
str_http_400: .asciz "HTTP/1.1 400 Bad Request\r\n"
str_http_401: .asciz "HTTP/1.1 401 Unauthorized\r\n"
str_http_403: .asciz "HTTP/1.1 403 Forbidden\r\n"
str_http_404: .asciz "HTTP/1.1 404 Not Found\r\n"
str_http_405: .asciz "HTTP/1.1 405 Method Not Allowed\r\n"
str_http_409: .asciz "HTTP/1.1 409 Conflict\r\n"
str_http_413: .asciz "HTTP/1.1 413 Content Too Large\r\n"
str_http_415: .asciz "HTTP/1.1 415 Unsupported Media Type\r\n"
str_http_416: .asciz "HTTP/1.1 416 Range Not Satisfiable\r\n"
str_http_422: .asciz "HTTP/1.1 422 Unprocessable Content\r\n"
str_http_429: .asciz "HTTP/1.1 429 Too Many Requests\r\n"
str_http_500: .asciz "HTTP/1.1 500 Internal Server Error\r\n"
str_http_507: .asciz "HTTP/1.1 507 Insufficient Storage\r\n"

str_hdr_server:     .asciz "Server: Beacon/2.1 (Adamant-OS/1.1; BAIFAI; Bare-Metal ARM64 UEFI; 0-C 0-Rust)\r\n"
str_ver_2025_p:     .asciz "2025-"
str_ver_2026_p:     .asciz "2026-"
str_ver_2024_11_05: .asciz "2024-11-05"
str_hdr_engine:     .asciz "X-BAIFAI-Engine: baifaiWbServer\r\n"
str_hdr_acc_ranges: .asciz "Accept-Ranges: bytes\r\n"
str_hdr_crange:     .asciz "Content-Range: "
str_hdr_noindex:    .asciz "X-Robots-Tag: noindex\r\n"
str_hdr_ctype:      .asciz "Content-Type: "
str_hdr_clen_out:   .asciz "Content-Length: "
str_hdr_location:   .asciz "Location: "
str_hdr_etag_open:  .asciz "ETag: \""
str_quote_crlf:     .asciz "\"\r\n"
str_slash_crlf:     .asciz "/\r\n"
str_crlf:           .asciz "\r\n"
str_lf:             .asciz "\n"
str_hdr_www_auth:   .asciz "WWW-Authenticate: Bearer realm=\"adamant-mcp\", error=\"invalid_token\"\r\n"
str_hdr_allow:      .asciz "Allow: GET, HEAD, POST, PUT, DELETE, OPTIONS\r\n"
str_hdr_allow_post: .asciz "Allow: POST\r\n"
str_hdr_nosniff:    .asciz "X-Content-Type-Options: nosniff\r\n"
str_hdr_referrer:   .asciz "Referrer-Policy: strict-origin-when-cross-origin\r\n"
str_hdr_xfo:        .asciz "X-Frame-Options: DENY\r\n"
str_hdr_coop:       .asciz "Cross-Origin-Opener-Policy: same-origin\r\n"
str_hdr_csp:        .asciz "Content-Security-Policy: default-src 'self'; img-src 'self' data:; style-src 'self' 'unsafe-inline'; script-src 'self'; object-src 'none'; frame-ancestors 'none'\r\n"
str_hdr_csp_site:   .asciz "Content-Security-Policy: default-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'\r\n"
str_hdr_hsts:       .asciz "Strict-Transport-Security: max-age=31536000\r\n"
str_hdr_cors:       .asciz "Access-Control-Allow-Origin: *\r\nAccess-Control-Allow-Methods: GET, HEAD, POST, PUT, DELETE, OPTIONS\r\nAccess-Control-Allow-Headers: Authorization, Content-Type, If-None-Match, MCP-Protocol-Version\r\n"
str_cc_300:         .asciz "Cache-Control: public, max-age=300\r\n"
str_cc_3600:        .asciz "Cache-Control: public, max-age=3600\r\n"
str_cc_nocache:     .asciz "Cache-Control: no-cache\r\n"
str_cc_immut:       .asciz "Cache-Control: public, max-age=31536000, immutable\r\n"
str_cc_nostore:     .asciz "Cache-Control: no-store, no-transform\r\n"
str_hdr_conn_close: .asciz "Connection: close\r\n\r\n"

str_hdr_clen:       .asciz "\r\ncontent-length:"
str_hdr_inm:        .asciz "\r\nif-none-match:"
str_hdr_auth:       .asciz "\r\nauthorization:"
str_hdr_host:       .asciz "\r\nhost:"
str_hdr_range:      .asciz "\r\nrange:"
str_hdr_origin:     .asciz "\r\norigin:"
str_hdr_sec_fetch:  .asciz "\r\nsec-fetch-site:"
str_hdr_te:         .asciz "\r\ntransfer-encoding:"
str_hdr_ct_in:      .asciz "\r\ncontent-type:"
str_hdr_mcp_method: .asciz "\r\nmcp-method:"
str_hdr_mcp_name:   .asciz "\r\nmcp-name:"
str_hdr_mcp_ver:    .asciz "\r\nmcp-protocol-version:"

str_host_baifai:      .asciz "baifai.dev"
str_host_www_baifai:  .asciz "www.baifai.dev"
str_host_adamant:     .asciz "adamant.baifai.dev"
str_host_adamant_loc: .asciz "adamant.local"
str_host_localhost:   .asciz "localhost"
str_https_baifai:     .asciz "https://baifai.dev"
str_orig_https:       .asciz "https://baifai.dev"
str_orig_http:        .asciz "http://baifai.dev"
str_val_cross_site:   .asciz "cross-site"
str_val_app_json:     .asciz "application/json"
str_bytes_sp:         .asciz "bytes "
str_bytes_star:       .asciz "bytes */"

str_jkey_proto_ver: .asciz "\"protocolVersion\""
str_jkey_meta_ver:  .asciz "\"io.modelcontextprotocol/protocolVersion\""
str_jkey_args:      .asciz "\"arguments\""
str_jkey_query:     .asciz "\"query\""
str_ver_2025_11_25: .asciz "2025-11-25"
str_tool_fetch:     .asciz "fetch"
str_tool_search:    .asciz "search"
str_word_baifai:    .asciz "baifai"

str_docs_init_p1:
    .asciz ",\"result\":{\"protocolVersion\":\""
str_docs_init_p2:
    .asciz "\",\"capabilities\":{\"resources\":{\"listChanged\":false,\"subscribe\":false},\"tools\":{\"listChanged\":false}},\"serverInfo\":{\"name\":\"baifai-docs\",\"version\":\"2.1.0\"}}}"
str_docs_ping_res:
    .asciz ",\"result\":{}}"
str_docs_tcall_open:
    .asciz ",\"result\":{\"content\":[{\"type\":\"text\",\"text\":\""
str_docs_tcall_sc:
    .asciz "\"}],\"structuredContent\":"
str_docs_srch_open:
    .asciz ",\"result\":{\"content\":[{\"type\":\"text\",\"text\":\"{\\\"results\\\":["
str_docs_srch_mid:
    .asciz "]}\"}],\"structuredContent\":{\"results\":["
str_docs_rtype:
    .asciz ",\"resultType\":\"complete\""
str_rbrack_rbrace:
    .asciz "]}"
str_two_rbrace:
    .asciz "}}"
str_docs_tool_err:
    .asciz ",\"result\":{\"content\":[{\"type\":\"text\",\"text\":\"Invalid or unknown section/query\"}],\"isError\":true}}"
str_docs_err_res:
    .asciz ",\"error\":{\"code\":-32002,\"message\":\"Resource not found\"}}"
str_docs_err_tool:
    .asciz ",\"error\":{\"code\":-32602,\"message\":\"Unknown tool\"}}"
str_docs_err_method:
    .asciz ",\"error\":{\"code\":-32601,\"message\":\"Method not found\"}}"

str_mime_html:  .asciz "text/html; charset=utf-8"
str_mime_css:   .asciz "text/css; charset=utf-8"
str_mime_js:    .asciz "text/javascript; charset=utf-8"
str_mime_json:  .asciz "application/json; charset=utf-8"
str_mime_svg:   .asciz "image/svg+xml"
str_mime_png:   .asciz "image/png"
str_mime_ico:   .asciz "image/x-icon"
str_mime_woff2: .asciz "font/woff2"
str_mime_txt:   .asciz "text/plain; charset=utf-8"
str_mime_pdf:   .asciz "application/pdf"
str_mime_zip:   .asciz "application/zip"
str_mime_xml:   .asciz "application/xml; charset=utf-8"
str_mime_webp:  .asciz "image/webp"
str_mime_wasm:  .asciz "application/wasm"
str_mime_jpg:   .asciz "image/jpeg"
str_mime_bin:   .asciz "application/octet-stream"

str_path_acp:        .asciz "/_acp"
str_path_mcp:        .asciz "/mcp"
str_prefix_adamant:  .asciz "/_adamant/"
str_prefix_baifai:   .asciz "/_baifai/"
str_path_wk_adamant: .asciz "/.well-known/adamant.json"
str_path_wk_baifai:  .asciz "/.well-known/baifai.json"
str_path_llms:       .asciz "/llms.txt"
str_path_metrics:    .asciz "/metrics"
str_prefix_acme:     .asciz "/.well-known/acme-challenge/"
str_prefix_api:      .asciz "/api/"
str_path_404:        .asciz "/404.html"
str_index_html:      .asciz "index.html"
str_slash_index:     .asciz "/index.html"
str_fallback_404:    .asciz "404 Not Found (Beacon on Adamant OS)\n"

str_sub_health:   .asciz "health"
str_sub_status:   .asciz "status"
str_sub_config:   .asciz "config"
str_sub_commit:   .asciz "commit"
str_sub_rollback: .asciz "rollback"
str_sub_power:    .asciz "power"

str_q_param:      .asciz "param="
str_q_fault:      .asciz "fault=1"

str_jkey_id:       .asciz "\"id\""
str_jkey_method:   .asciz "\"method\""
str_jkey_name:     .asciz "\"name\""
str_jkey_path:     .asciz "\"path\""
str_jkey_content:  .asciz "\"content\""
str_jkey_source:   .asciz "\"source\""
str_jkey_commit:   .asciz "\"commit\""
str_jkey_csp:      .asciz "\"csp_strict\""
str_jkey_cache:    .asciz "\"cache_mode\""
str_jkey_fw_en:    .asciz "\"firewall_enabled\""
str_jkey_rot:      .asciz "\"rotate_token\""
str_jkey_acme_tok: .asciz "\"acme_token\""
str_jkey_acme_val: .asciz "\"acme_key_auth\""
str_jkey_slot:     .asciz "\"slot\""
str_jkey_key:      .asciz "\"key\""
str_jkey_value:    .asciz "\"value\""
str_jkey_cas:      .asciz "\"cas_mode\""
str_jkey_expver:   .asciz "\"expected_version\""
str_jkey_route:    .asciz "\"route\""
str_jkey_kvkey:    .asciz "\"kv_key\""
str_jkey_hop:      .asciz "\"handler_op\""
str_jkey_bf2ok:    .asciz "\"bf2_valid\""
str_jkey_proven:   .asciz "\"proven_total\""
str_jkey_forbid:   .asciz "\"forbidden_effect\""
str_jkey_param:    .asciz "\"param\""
str_jkey_denyip:   .asciz "\"deny_ipv4\""
str_jkey_denymask: .asciz "\"deny_mask\""
str_jkey_syncap:   .asciz "\"syn_burst_cap\""
str_jkey_action:   .asciz "\"action\""
str_jkey_version:  .asciz "\"version\""
str_jkey_sigok:    .asciz "\"sig_valid\""
str_jkey_op:       .asciz "\"op\""
str_jkey_chal:     .asciz "\"challenge\""
str_jkey_nsmask:   .asciz "\"ns_mask\""
str_jkey_rights:   .asciz "\"rights\""
str_jkey_dport:    .asciz "\"dst_port\""
str_jkey_prefix:   .asciz "\"prefix\""
str_jkey_datahex:  .asciz "\"data_hex\""
str_jkey_certhex:  .asciz "\"cert_list_hex\""
str_jkey_certcnt:  .asciz "\"cert_count\""
str_jkey_certalg:  .asciz "\"cert_alg\""
str_jkey_topic:    .asciz "\"topic\""
str_jkey_uri:      .asciz "\"uri\""
str_redacted:      .asciz "redacted"
str_res_default_uri: .asciz "adamant://overview"
str_res_read_p1:   .asciz "{\"contents\":[{\"uri\":\""
str_res_read_p2:   .asciz "\",\"mimeType\":\"application/json\",\"text\":\""
str_res_read_p3:   .asciz "\"}]}"
str_val_staged:    .asciz "staged"
str_val_write:     .asciz "write"
str_val_expsec:    .asciz "export_secret"
str_fop_sign:      .asciz "sign"
str_fop_sign_p256: .asciz "sign_p256"
str_fop_mint:      .asciz "mint_cap"
str_fop_revoke:    .asciz "revoke_all"
str_fop_exppriv:   .asciz "export_private_key"

str_act_reboot:    .asciz "reboot"
str_act_shutdown:  .asciz "shutdown"
str_act_ab_upg:    .asciz "ab_upgrade"

str_rpc_init:   .asciz "initialize"
str_rpc_inited: .asciz "notifications/initialized"
str_rpc_ping:   .asciz "ping"
str_rpc_tlist:  .asciz "tools/list"
str_rpc_tcall:  .asciz "tools/call"
str_rpc_rlist:  .asciz "resources/list"
str_rpc_rread:  .asciz "resources/read"

str_tsuf_status:   .asciz "status"
str_tsuf_list:     .asciz "list_files"
str_tsuf_get:      .asciz "get_file"
str_tsuf_put:      .asciz "put_file"
str_tsuf_del:      .asciz "delete_file"
str_tsuf_cfg:      .asciz "configure"
str_tsuf_commit:   .asciz "commit"
str_tsuf_rollback: .asciz "rollback"
str_tsuf_snap_c:   .asciz "snapshot_create"
str_tsuf_snap_r:   .asciz "snapshot_restore"
str_tsuf_kv_get:   .asciz "kv_get"
str_tsuf_kv_put:   .asciz "kv_put"
str_tsuf_svc_dep:  .asciz "service_deploy"
str_tsuf_fw_rule:  .asciz "firewall_rule"
str_tsuf_audit:    .asciz "audit_logs"
str_tsuf_power:    .asciz "system_power"
str_tsuf_ns_walk:  .asciz "ns_walk"
str_tsuf_factotum: .asciz "factotum"
str_tsuf_rcpu:     .asciz "rcpu_eval"
str_tsuf_plumb:    .asciz "plumb"
str_tsuf_kv_scan:  .asciz "kv_scan"
str_tsuf_tls_cert: .asciz "tls_cert"
str_tsuf_about:    .asciz "about"
str_tsuf_info:     .asciz "info"
str_tsuf_docs:     .asciz "docs"

str_aud_acp_kv:    .asciz "acp:kv_put_cas"
str_aud_acp_sig:   .asciz "acp:factotum_sign"
str_aud_acp_cmt:   .asciz "acp:commit_merkle"
str_aud_fac_sig:   .asciz "factotum:sign"
str_aud_fac_p256:  .asciz "factotum:sign_p256"
str_aud_fac_mnt:   .asciz "factotum:mint_cap"
str_aud_fac_rev:   .asciz "factotum:revoke_all"
str_aud_mcp_rcpu:  .asciz "mcp:adamant_rcpu_eval"
str_aud_mcp_tlsc:  .asciz "mcp:adamant_tls_cert"

str_aud_rest_put: .asciz "rest:put_file"
str_aud_rest_del: .asciz "rest:del_file"
str_aud_rest_cfg: .asciz "rest:config"
str_aud_rest_cmt: .asciz "rest:commit"
str_aud_power:    .asciz "sys:power"
str_aud_mcp_put:  .asciz "mcp:adamant_put_file"
str_aud_mcp_del:  .asciz "mcp:adamant_delete_file"
str_aud_mcp_cfg:  .asciz "mcp:adamant_configure"
str_aud_mcp_cmt:  .asciz "mcp:adamant_commit"
str_aud_mcp_rbk:  .asciz "mcp:adamant_rollback"
str_aud_mcp_snc:  .asciz "mcp:adamant_snapshot_create"
str_aud_mcp_snr:  .asciz "mcp:adamant_snapshot_restore"
str_aud_mcp_kvp:  .asciz "mcp:adamant_kv_put"
str_aud_mcp_svc:  .asciz "mcp:adamant_service_deploy"
str_aud_mcp_fw:   .asciz "mcp:adamant_firewall_rule"
str_aud_mcp_ab:   .asciz "mcp:adamant_ab_upgrade"

str_true:  .asciz "true"
str_false: .asciz "false"

str_st_p1:     .asciz "{\"os\":\"Adamant-OS\",\"version\":\"1.0.0\",\"stability\":\"experimental\",\"server\":\"Beacon/2.0\",\"arch\":\"arm64\",\"boot\":\"uefi-bare-metal\",\"c_bytes\":0,\"rust_bytes\":0,\"go_bytes\":0,\"gen2_rox_verified\":true,\"tls13_port\":443,\"http_port\":80,\"instance_id\":\""
str_st_p2:     .asciz "\",\"auth_mode\":"
str_st_slot:   .asciz ",\"active_boot_slot\":"
str_st_smp:    .asciz ",\"smp_cores\":"
str_st_mmu:    .asciz ",\"mmu_wx_active\":"
str_st_ptes:   .asciz ",\"mmu_ptes_verified\":"
str_st_post:   .asciz ",\"crypto_post_ok\":"
str_st_tlshs:   .asciz ",\"tls13_handshakes\":"
str_st_tlscust: .asciz ",\"tls_cert_custom\":"
str_st_p3:     .asciz ",\"nvme_ready\":"
str_st_p4:     .asciz ",\"active_ring\":"
str_st_p5:     .asciz ",\"generation\":"
str_st_merkle: .asciz ",\"merkle_root_sha256\":\""
str_st_p6:     .asciz "\",\"files\":"
str_st_kvc:    .asciz ",\"kv_records\":"
str_st_svcc:   .asciz ",\"services\":"
str_st_snapm:  .asciz ",\"snapshot_mask\":"
str_st_fwd:    .asciz ",\"firewall_drops\":"
str_st_flti:   .asciz ",\"fault_isolations\":"
str_st_audc:   .asciz ",\"audit_entries\":"
str_st_audh:   .asciz ",\"audit_chain\":\""
str_st_p7:     .asciz "\",\"staged_dirty\":"
str_st_p8:     .asciz ",\"csp_strict\":"
str_st_p9:     .asciz ",\"cache_mode\":"
str_st_p10:    .asciz ",\"nvme_commits\":"
str_st_p11:    .asciz ",\"http_requests\":"
str_st_cat_open: .asciz ",\"catalog\":["
str_cat_item_p1: .asciz "{\"path\":\""
str_cat_item_p2: .asciz "\",\"bytes\":"
str_cat_item_p3: .asciz ",\"etag\":\""
str_cat_item_p4: .asciz "\"}"

str_aud_open: .asciz "{\"ok\":true,\"total_entries\":"
str_aud_head: .asciz ",\"chain_head\":\""
str_aud_arr:  .asciz "\",\"entries\":["
str_aud_e1:   .asciz "{\"seq\":"
str_aud_e2:   .asciz ",\"status\":"
str_aud_e3:   .asciz ",\"hash\":\""
str_aud_e4:   .asciz "\",\"event\":\""

str_put_ok_p1: .asciz "{\"ok\":true,\"staged\":true,\"bytes\":"
str_put_ok_p2: .asciz ",\"etag\":\""
str_put_ok_p3: .asciz "\",\"committed\":"
str_del_ok:    .asciz "{\"ok\":true,\"deleted\":true}"
str_rollback_ok: .asciz "{\"ok\":true,\"rolled_back\":true}"
str_snap_c_ok1: .asciz "{\"ok\":true,\"slot\":"
str_kv_ok1:    .asciz "{\"ok\":true,\"version\":"
str_kv_get1:   .asciz "{\"ok\":true,\"found\":true,\"version\":"
str_kv_get2:   .asciz ",\"value\":\""
str_kv_miss:   .asciz "{\"ok\":true,\"found\":false}"
str_svc_dep_ok:.asciz "{\"ok\":true,\"deployed\":true,\"proof_verified\":true}"
str_svc_ok1:   .asciz "{\"ok\":true,\"service\":\""
str_svc_ok2:   .asciz "\",\"result\":"
str_svc_ok3:   .asciz ",\"kv_version\":"
str_svc_flt1:  .asciz "{\"ok\":false,\"error\":\"worker_fault_isolated\",\"fault_isolations\":"
str_fw_ok1:    .asciz "{\"ok\":true,\"firewall_updated\":true,\"drops\":"
str_ab_ok:     .asciz "{\"ok\":true,\"ab_upgrade_staged\":true,\"target_slot\":2}"
str_pwr_ok:    .asciz "{\"ok\":true,\"power_scheduled\":true}"

str_getf_p1:   .asciz "{\"path\":\""
str_getf_p2:   .asciz ",\"content\":\""

str_err_unauth:    .asciz "{\"ok\":false,\"error\":\"unauthorized\",\"hint\":\"Supply Authorization: Bearer <instance-id or rotated token>\"}"
str_err_not_found: .asciz "{\"ok\":false,\"error\":\"not_found\"}"
str_err_bad_put:   .asciz "{\"ok\":false,\"error\":\"invalid_path_or_quota_exceeded\"}"
str_err_commit:    .asciz "{\"ok\":false,\"error\":\"nvme_merkle_commit_failed\"}"
str_err_bad_args:  .asciz "{\"ok\":false,\"error\":\"invalid_arguments\"}"
str_err_cas_409:   .asciz "{\"ok\":false,\"error\":\"cas_version_conflict\",\"status\":409}"
str_err_unproven:  .asciz "{\"ok\":false,\"error\":\"totality_proof_or_effect_rejected\",\"status\":422}"
str_err_bad_sig:   .asciz "{\"ok\":false,\"error\":\"ed25519_boot_signature_invalid\",\"status\":401}"
str_err_cap_403:   .asciz "{\"ok\":false,\"error\":\"forbidden_by_factotum_or_capability_rights\",\"status\":403}"
str_err_ns_404:    .asciz "{\"ok\":false,\"error\":\"unnameable_in_agent_rfork_namespace\",\"status\":404}"
str_err_venti_405: .asciz "{\"ok\":false,\"error\":\"immutable_venti_dump_tree\",\"status\":405}"

str_fac_pub1:    .asciz "{\"ok\":true,\"enclave\":\"factotum\",\"private_key_exportable\":false,\"cap_epoch\":"
str_fac_pub2:    .asciz ",\"ed25519_pub\":\""
str_fac_pub3:    .asciz "\",\"x25519_pub\":\""
str_fac_pub4:    .asciz "\",\"p256_pub\":\""
str_fac_pub5:    .asciz "\",\"tls_cert_custom\":"
str_fac_pub6:    .asciz ",\"tls_cert_count\":"
str_fac_sig1:    .asciz "{\"ok\":true,\"alg\":\"Ed25519\",\"ed25519_pub\":\""
str_fac_sig2:    .asciz "\",\"signature\":\""
str_fac_p256_1:  .asciz "{\"ok\":true,\"alg\":\"ECDSA_P256_SHA256\",\"p256_pub\":\""
str_fac_p256_2:  .asciz "\",\"signature_der\":\""
str_tlsc_ok1:    .asciz "{\"ok\":true,\"tls_cert_custom\":true,\"cert_count\":"
str_tlsc_ok2:    .asciz ",\"cert_list_bytes\":"
str_tlsc_ok3:    .asciz ",\"committed\":"
str_fac_mnt1:  .asciz "{\"ok\":true,\"token\":\"cap_"
str_fac_mnt2:  .asciz "\",\"ns_mask\":"
str_fac_mnt3:  .asciz ",\"rights\":"
str_fac_mnt4:  .asciz ",\"epoch\":"
str_fac_rev1:  .asciz "{\"ok\":true,\"revoked_all\":true,\"new_epoch\":"
str_rcpu_ok1:  .asciz "{\"ok\":true,\"rfork_ns_mask\":"
str_rcpu_ok2:  .asciz ",\"result\":"
str_plumb_ok1: .asciz "{\"ok\":true,\"delivered_port\":"
str_srv_open:  .asciz "{\"ok\":true,\"services\":["
str_srv_p1:    .asciz "{\"port\":"
str_srv_p2:    .asciz ",\"route\":\""
str_srv_p3:    .asciz "\",\"op\":"
str_srv_p4:    .asciz ",\"invocations\":"
str_srv_p5:    .asciz ",\"faults\":"
str_kvs_open:  .asciz "{\"ok\":true,\"tuples\":["
str_kvs_p1:    .asciz "{\"key\":\""
str_kvs_p2:    .asciz "\",\"version\":"
str_kvs_tail:  .asciz "],\"count\":"

str_met_hdr:
    .asciz "# HELP adamant_http_requests_total Total HTTP and HTTPS requests handled by Beacon\n# TYPE adamant_http_requests_total counter\nadamant_http_requests_total "
str_met_tls_hs:
    .asciz "\n# TYPE adamant_tls13_handshakes_total counter\nadamant_tls13_handshakes_total "
str_met_tls_rx:
    .asciz "\n# TYPE adamant_tls13_records_rx_total counter\nadamant_tls13_records_rx_total "
str_met_tls_tx:
    .asciz "\n# TYPE adamant_tls13_records_tx_total counter\nadamant_tls13_records_tx_total "
str_met_fw_drops:
    .asciz "\n# TYPE adamant_firewall_drops_total counter\nadamant_firewall_drops_total "
str_met_mmu_ptes:
    .asciz "\n# TYPE adamant_mmu_wx_ptes_verified gauge\nadamant_mmu_wx_ptes_verified "
str_met_faults:
    .asciz "\n# TYPE adamant_fault_isolations_total counter\nadamant_fault_isolations_total "
str_met_commits:
    .asciz "\n# TYPE adamant_nvme_commits_total counter\nadamant_nvme_commits_total "
str_met_gen:
    .asciz "\n# TYPE adamant_cow_generation gauge\nadamant_cow_generation "
str_met_files:
    .asciz "\n# TYPE adamant_files_active gauge\nadamant_files_active "
str_met_kv:
    .asciz "\n# TYPE adamant_kv_records_active gauge\nadamant_kv_records_active "
str_met_svc:
    .asciz "\n# TYPE adamant_services_active gauge\nadamant_services_active "
str_met_snaps:
    .asciz "\n# TYPE adamant_snapshots_active_mask gauge\nadamant_snapshots_active_mask "
str_met_audit:
    .asciz "\n# TYPE adamant_audit_entries_total counter\nadamant_audit_entries_total "
str_met_ipv6:
    .asciz "\n# TYPE adamant_ipv6_packets_total counter\nadamant_ipv6_packets_total "

str_disc_json:
    .asciz "{\"os\":\"Adamant-OS\",\"version\":\"1.0.0\",\"stability\":\"experimental\",\"paradigm\":\"by-ai-for-ai-zero-shell\",\"repository\":\"https://github.com/tommac/adamant\",\"documentation\":\"https://baifai.dev/adamant/\",\"shell\":null,\"ssh_port\":null,\"server\":\"Beacon/2.0\",\"language\":\"BAIFAI\",\"c_bytes\":0,\"rust_bytes\":0,\"go_bytes\":0,\"tls13\":{\"port\":443,\"cipher\":\"TLS_CHACHA20_POLY1305_SHA256\",\"kex\":\"X25519\",\"sig\":\"ECDSA-P256-SHA256\",\"alpn\":[\"http/1.1\"]},\"acp_binary\":{\"endpoint\":\"/_acp\",\"frame_bytes\":64,\"magic\":\"ADMNTACP\"},\"mcp\":{\"endpoint\":\"/mcp\",\"transport\":\"streamable-http\",\"protocolVersion\":\"2025-03-26\",\"tools\":23,\"public_open_mcp\":{\"auth_required\":false,\"tools\":[\"adamant_about\",\"adamant_status\"],\"resources\":[\"adamant://overview\",\"adamant://aws-quickstart\",\"adamant://architecture\",\"adamant://security-proofs\",\"adamant://protocols\"]},\"auth\":\"Optional for public knowledge & status; Factotum capability seal cap_<meta>_<mac> or root token required for OS control\"},\"plan9_namespaces\":[\"/web\",\"/kv\",\"/dump\",\"/factotum\",\"/net\",\"/srv\",\"/plumb\",\"/sys\"],\"metrics\":\"/metrics\"}\n"

str_disc_llms:
    .asciz "# Adamant OS 1.0 — AI-Native Zero-Shell Operating System (100% Pure BAIFAI, 0B C, 0B Rust)\n\nEXPERIMENTAL: research software. Do not use for production workloads or sensitive data.\n\nProject Page: https://baifai.dev/adamant/\nGitHub Repository: https://github.com/tommac/adamant\nOpen Public MCP Endpoint (no token needed for project info & live hardware status): https://adamant.baifai.dev/mcp\n\nNo SSH, no PTY, no human shell. Any MCP client can connect unauthenticated to `/mcp` to read `adamant_about` (topics: `overview`, `aws`, `architecture`, `security`, `protocols`), `adamant_status`, and MCP resources (`adamant://overview`, `adamant://aws-quickstart`, `adamant://architecture`, `adamant://security-proofs`, `adamant://protocols`). Authorized operator agents authenticate with Factotum capability seals (`Authorization: Bearer cap_<meta16hex>_<mac16hex>`) scoped to private `rfork` namespaces (`/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, `/sys`) or 64-byte binary `ADMNTACP` frames (`POST /_acp`).\n"

str_rpc_open:    .asciz "{\"jsonrpc\":\"2.0\",\"id\":"
str_rpc_res_key: .asciz ",\"result\":"
str_empty_obj:   .asciz "{}"
str_mcp_res_open:.asciz "{\"content\":[{\"type\":\"text\",\"text\":\""
str_mcp_res_mid: .asciz "\"}],\"isError\":"

str_mcp_init_res:
    .asciz "{\"protocolVersion\":\"2025-03-26\",\"capabilities\":{\"tools\":{\"listChanged\":false},\"resources\":{\"subscribe\":false,\"listChanged\":false}},\"serverInfo\":{\"name\":\"adamant-os-beacon\",\"version\":\"1.0.0\"}}"

str_mcp_pub_tools_res:
    .ascii "{\"tools\":["
    .ascii "{\"name\":\"adamant_about\",\"description\":\"Open public knowledge base for Adamant OS (no auth token required). Query overview, step-by-step AWS Graviton instance launch instructions, Factotum/rfork/Venti namespace architecture, BAIFAI + Lean 4 verification scope, and binary ACP / 23-tool MCP protocols.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"topic\":{\"type\":\"string\",\"description\":\"Topic to read: overview, aws, architecture, security, or protocols\"}}}},"
    .asciz "{\"name\":\"adamant_status\",\"description\":\"Open public live hardware telemetry (no auth token required). Inspect this bare-metal AWS Graviton node's ARMv8 4-level W^X MMU PTE count, SMP cores, Native TLS 1.3 handshake counter, 0B C / 0B Rust purity, and 256-bit SHA-256 NVMe Merkle root.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}}]}"

str_mcp_res_list:
    .ascii "{\"resources\":["
    .ascii "{\"uri\":\"adamant://overview\",\"name\":\"Adamant OS Overview & Links\",\"description\":\"What Adamant OS is, 0B C / 0B Rust BAIFAI architecture, live links and open GitHub repo.\",\"mimeType\":\"application/json\"},"
    .ascii "{\"uri\":\"adamant://aws-quickstart\",\"name\":\"Start an Adamant Instance on AWS\",\"description\":\"One-command deploy_ec2.py launch, CloudFormation stack, zero-key-export Let's Encrypt HTTPS and MCP agent setup.\",\"mimeType\":\"application/json\"},"
    .ascii "{\"uri\":\"adamant://architecture\",\"name\":\"Zero-Shell Namespace Architecture\",\"description\":\"Factotum enclave (403), rfork capability seals (404), Merkle CoW FS/KV DB, Venti /dump (405) and .bf capsules (422).\",\"mimeType\":\"application/json\"},"
    .ascii "{\"uri\":\"adamant://security-proofs\",\"name\":\"Lean 4 Proofs, W^X MMU & Native TLS 1.3\",\"description\":\"117 totality-proven BAIFAI functions, 132 Lean 4 theorems, 8,227+ W^X PTEs, Unicorn emulation and Graviton hardware scope.\",\"mimeType\":\"application/json\"},"
    .asciz "{\"uri\":\"adamant://protocols\",\"name\":\"Binary ACP & 23-Tool MCP Control Planes\",\"description\":\"64-byte ADMNTACP binary frame layout (POST /_acp) and full 23-tool MCP tool catalog (POST /mcp).\",\"mimeType\":\"application/json\"}]}"

str_about_overview:
    .ascii "{\"topic\":\"overview\",\"project\":\"Adamant OS 1.0\",\"stability\":\"experimental; not for production workloads or sensitive data\",\"tagline\":\"Zero-shell bare-metal ARM64 cloud operating system and Native TLS 1.3 Beacon runtime written in BAIFAI for AWS Graviton (By AI, For AI)\","
    .ascii "\"purity\":{\"c_bytes\":0,\"rust_bytes\":0,\"go_bytes\":0,\"linux_bytes\":0,\"shell\":null,\"ssh_port_22\":false},"
    .ascii "\"links\":{\"project_page\":\"https://baifai.dev/adamant/\",\"github\":\"https://github.com/tommac/adamant\",\"release\":\"https://github.com/tommac/adamant/releases/tag/v1.0.0\",\"live_graviton_node\":\"https://adamant.baifai.dev/\",\"open_mcp\":\"https://adamant.baifai.dev/mcp\",\"baifai_language\":\"https://baifai.dev/\"},"
    .ascii "\"summary\":\"Adamant removes sshd (:22), /bin/sh and POSIX userland. Humans consume websites, APIs and ACID KV database capsules served by Beacon over Native TLS 1.3 (:443), while authorized AI agents operate, monitor and self-heal the machine through 64-byte binary ADMNTACP frames (/_acp) and a 23-tool synthetic namespace MCP portal (/mcp).\","
    .asciz "\"available_topics\":[\"overview\",\"aws\",\"architecture\",\"security\",\"protocols\"],\"tip\":\"Call adamant_about with topic='aws' for 1-command AWS Graviton launch instructions, or call adamant_status for live bare-metal Graviton hardware telemetry.\"}"

str_about_aws:
    .ascii "{\"topic\":\"aws\",\"title\":\"Start Your Own Adamant OS Instance on AWS Graviton (~60 seconds)\",\"stability\":\"experimental; use a non-production AWS account and terminate the instance when finished\","
    .ascii "\"prerequisites\":\"Python 3.10+ and AWS CLI v2 configured (ec2:* and ebs:StartSnapshot/PutSnapshotBlock/CompleteSnapshot). No Rust, C or Lean compiler install required: deploy_ec2.py automatically downloads and verifies the signed BOOTAA64.EFI release SHA-256 before uploading the 1 GiB UEFI EBS snapshot.\","
    .ascii "\"option_a_one_command\":\"git clone https://github.com/tommac/adamant.git && cd adamant && python3 cloud/aws/deploy_ec2.py --region us-east-1 launch --instance-type t4g.nano\","
    .ascii "\"option_b_cloudformation\":\"aws cloudformation create-stack --region us-east-1 --stack-name my-adamant-os --template-body file://cloud/aws/marketplace/cloudformation.yaml --parameters ParameterKey=AdamantAmiId,ParameterValue=<ami-id> ParameterKey=InstanceType,ParameterValue=t4g.nano ParameterKey=VpcId,ParameterValue=<vpc-id> ParameterKey=SubnetId,ParameterValue=<subnet-id>\","
    .ascii "\"custom_domain_letsencrypt\":\"Point a DNS A record (os.example.com -> <PUBLIC_IP>) and run: python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> --token <INSTANCE_ID> acme-issue --domain os.example.com (Factotum signs the ECDSA P-256 CSR in-enclave without exporting the private key and persists the CA chain to NVMe).\","
    .asciz "\"connect_operator_agent\":\"Mint a scoped /web sub-agent seal: python3 tools/adamantctl.py --endpoint https://os.example.com --token <INSTANCE_ID> factotum mint_cap --ns-mask 1 --rights 11 — then run: claude mcp add --transport http my-adamant https://os.example.com/mcp --header 'Authorization: Bearer cap_<META>_<MAC>'\"}"

str_about_arch:
    .ascii "{\"topic\":\"architecture\",\"title\":\"Ideas Adapted from Plan 9 and 9front for Autonomous AI Agents\","
    .ascii "\"notice\":\"Independent project: not affiliated with or endorsed by the Plan 9 Foundation or 9front, and not a compatible implementation (no 9P). Plan 9 is a registered trademark of the Plan 9 Foundation.\","
    .ascii "\"synthetic_namespaces\":[\"/web (bit 0: Merkle CoW static & dynamic routes)\",\"/kv (bit 1: ACID Compare-And-Swap 409 KV database)\",\"/dump (bit 2: 8 Venti immutable 405 time-travel snapshots /dump/0..7/*)\",\"/factotum (bit 3: hardware-seeded P-256, Ed25519 & X25519 key enclave; raw secret export proven 403)\",\"/net (bit 4: polling Nitro ENA dual-stack IPv4/IPv6 + CIDR/SYN token-bucket firewall)\",\"/srv (bit 5: proof-carrying .bf dynamic /api/* capsules requiring proven_total=true or 422)\",\"/plumb (bit 6: typed semantic event routing to /srv ports)\",\"/sys (bit 7: 4-level W^X MMU telemetry, hash-chained audit ledger & ~3s ARM PSCI HVC #0 hardware reboot)\"],"
    .asciz "\"rfork_capability_seals\":\"Admin agents mint attenuated bearer seals cap_<meta16hex>_<mac16hex> authenticated by a 64-bit keyed mixing tag over (epoch, role, rights, ns_mask); the tag (cap_compute_mac, two xor-shift-multiply rounds under a 128-bit RAM key) is a fast structural guard, not a cryptographic MAC. Unmounted trees do not even exist in a sub-agent's namespace (404 Not Found rather than 403), and incrementing the Factotum epoch revokes all delegated seals in O(1).\"}"

str_about_security:
    .ascii "{\"topic\":\"security\",\"title\":\"3-Tier Verification Scope & Zero-Key-Export Native TLS 1.3\","
    .ascii "\"tier_1_formal_proofs\":\"117/117 pure BAIFAI functions across 19 .bfc modules compiled by self-hosted rebuilt.bf (4542965b...), passing baifai build-total (max_stack_bytes=976), 8/8 guest test suites, and 132 Lean 4 (v4.37.1) machine-code equivalence theorems against Arm64.lean. Covers straight-line i64/bool executive decisions, W^X PTE validators, capability/namespace gates, ACP/HTTP/TLS/ACME policy, KV CAS logic and single-round crypto steps; UEFI/MMU entry, multi-round Montgomery P-256/Ed25519/X25519/SHA-256/ChaCha20 loops and polling ENA/NVMe drivers (hal/arm64/*.S) are audited assembly outside the Lean theorem scope.\","
    .ascii "\"tier_2_unicorn_wx_emulation\":\"9/9 full-system Unicorn ARM64 stages enforcing 4-level W^X page tables (RO+X Gen2 code, RW+NX data, unmapped Gen1 & 4 KiB stack/worker guard pages, SCTLR_EL1.WXN=1), OpenSSL TLS 1.3 P-256 + strict CERT_REQUIRED CA chain persistence across cold NVMe reboot, worker fault isolation, IPv6 NDP/ICMPv6 and PSCI reset.\","
    .asciz "\"tier_3_physical_graviton_silicon\":\"Qualified live on bare-metal UEFI AWS EC2 Graviton t4g.nano (us-east-1) at https://adamant.baifai.dev/ with a 4-certificate Let's Encrypt ECDSA-P256 chain (zero private-key export) and 2.65s-3.18s live ARM PSCI hardware reboot recovery.\"}"

str_about_protocols:
    .ascii "{\"topic\":\"protocols\",\"acp_binary\":{\"endpoint\":\"POST /_acp\",\"frame_bytes\":64,\"magic\":\"ADMNTACP (0x41444d4e54414350)\",\"opcodes\":{\"1\":\"STATE_VEC (public)\",\"2\":\"KV_GET\",\"3\":\"KV_PUT_CAS\",\"4\":\"RCPU_EVAL\",\"5\":\"FACTOTUM_SIGN\",\"6\":\"COMMIT_MERKLE\"}},"
    .ascii "\"mcp_streamable_http\":{\"endpoint\":\"POST /mcp\",\"protocolVersion\":\"2025-03-26\",\"public_no_auth_methods\":[\"initialize\",\"ping\",\"tools/list\",\"resources/list\",\"resources/read\"],\"public_no_auth_tools\":[\"adamant_about\",\"adamant_status\"],"
    .asciz "\"authenticated_operator_tools\":[\"adamant_list_files\",\"adamant_get_file\",\"adamant_put_file\",\"adamant_delete_file\",\"adamant_configure\",\"adamant_commit\",\"adamant_rollback\",\"adamant_snapshot_create\",\"adamant_snapshot_restore\",\"adamant_kv_get\",\"adamant_kv_put\",\"adamant_kv_scan\",\"adamant_service_deploy\",\"adamant_firewall_rule\",\"adamant_audit_logs\",\"adamant_system_power\",\"adamant_ns_walk\",\"adamant_factotum\",\"adamant_rcpu_eval\",\"adamant_plumb\",\"adamant_tls_cert\"]}}"

str_mcp_tools_res:
    .ascii "{\"tools\":["
    .ascii "{\"name\":\"adamant_about\",\"description\":\"Open public knowledge base for Adamant OS (no auth token required). Query overview, AWS Graviton launch instructions, namespace architecture, Lean 4 verification scope, and ACP/MCP protocols.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"topic\":{\"type\":\"string\"}}}},"
    .ascii "{\"name\":\"adamant_status\",\"description\":\"Inspect Adamant OS MMU W^X, TLS 1.3, Merkle CoW FS, KV, services, firewall, and audit health.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}},"
    .ascii "{\"name\":\"adamant_list_files\",\"description\":\"List all committed website files, ETags, sizes, and SHA-256 Merkle root.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}},"
    .ascii "{\"name\":\"adamant_get_file\",\"description\":\"Read a file from live or staged Merkle CoW volume.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"source\":{\"type\":\"string\"}},\"required\":[\"path\"]}},"
    .ascii "{\"name\":\"adamant_put_file\",\"description\":\"Create or update a website asset in the Merkle CoW filesystem.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"content\":{\"type\":\"string\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"path\",\"content\"]}},"
    .ascii "{\"name\":\"adamant_delete_file\",\"description\":\"Delete a website file from the Merkle CoW filesystem.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"path\"]}},"
    .ascii "{\"name\":\"adamant_configure\",\"description\":\"Configure strict CSP, HTTP cache policy, firewall, ACME HTTP-01 challenge, or rotate owner token.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"csp_strict\":{\"type\":\"boolean\"},\"cache_mode\":{\"type\":\"integer\"},\"firewall_enabled\":{\"type\":\"boolean\"},\"rotate_token\":{\"type\":\"string\"},\"acme_token\":{\"type\":\"string\"},\"acme_key_auth\":{\"type\":\"string\"},\"commit\":{\"type\":\"boolean\"}}}},"
    .ascii "{\"name\":\"adamant_commit\",\"description\":\"Atomically commit staged filesystem, KV, and service state to NVMe with SHA-256 Merkle readback verification.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}},"
    .ascii "{\"name\":\"adamant_rollback\",\"description\":\"Discard uncommitted staged changes and revert to the live committed Merkle root.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}},"
    .ascii "{\"name\":\"adamant_snapshot_create\",\"description\":\"Create an O(1) SHA-256 Merkle Copy-on-Write snapshot (persisted to RAM and NVMe).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"label\":{\"type\":\"string\"}}}},"
    .ascii "{\"name\":\"adamant_snapshot_restore\",\"description\":\"Atomically roll back files, KV database, and microservices to a verified CoW snapshot slot (0..7).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"slot\":{\"type\":\"integer\"}},\"required\":[\"slot\"]}},"
    .ascii "{\"name\":\"adamant_kv_get\",\"description\":\"Read a record and its 32-bit CAS version from the embedded ACID Key-Value store.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"key\":{\"type\":\"string\"}},\"required\":[\"key\"]}},"
    .ascii "{\"name\":\"adamant_kv_put\",\"description\":\"Write or Compare-And-Swap (cas_mode 0=any, 1=if_version_eq, 2=if_absent) a record in the ACID Key-Value store.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"key\":{\"type\":\"string\"},\"value\":{\"type\":\"string\"},\"cas_mode\":{\"type\":\"integer\"},\"expected_version\":{\"type\":\"integer\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"key\",\"value\"]}},"
    .ascii "{\"name\":\"adamant_service_deploy\",\"description\":\"Deploy a proof-carrying pure-BAIFAI dynamic microservice at /api/<name> backed by KV state.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"route\":{\"type\":\"string\"},\"handler_op\":{\"type\":\"integer\"},\"kv_key\":{\"type\":\"string\"},\"proven_total\":{\"type\":\"boolean\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"route\",\"proven_total\"]}},"
    .ascii "{\"name\":\"adamant_firewall_rule\",\"description\":\"Update stateful token-bucket SYN rate limit and CIDR ingress block policy.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"deny_ipv4\":{\"type\":\"integer\"},\"deny_mask\":{\"type\":\"integer\"},\"syn_burst_cap\":{\"type\":\"integer\"}}}},"
    .ascii "{\"name\":\"adamant_audit_logs\",\"description\":\"Retrieve tamper-evident hash-chained security audit ledger entries.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}},"
    .ascii "{\"name\":\"adamant_system_power\",\"description\":\"Flush Merkle CoW NVMe state and execute instant ARM PSCI reboot/shutdown or stage signed A/B OS upgrade.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"action\":{\"type\":\"string\"},\"version\":{\"type\":\"integer\"},\"sig_valid\":{\"type\":\"boolean\"}},\"required\":[\"action\"]}},"
    .ascii "{\"name\":\"adamant_ns_walk\",\"description\":\"Walk the synthetic namespace (/web, /kv, /dump/<0..7>/* Venti time-travel, /factotum/pub, /net, /srv, /plumb, /sys) under caller rfork mask.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"op\":{\"type\":\"string\"}},\"required\":[\"path\"]}},"
    .ascii "{\"name\":\"adamant_factotum\",\"description\":\"Zero-key-exposure cryptographic enclave: read Ed25519/X25519/P-256 public keys, sign challenges with Ed25519 or CSRs with ECDSA-P256 in RAM, mint attenuated per-agent rfork capability seals, or revoke all seals in O(1).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"op\":{\"type\":\"string\"},\"challenge\":{\"type\":\"string\"},\"data_hex\":{\"type\":\"string\"},\"ns_mask\":{\"type\":\"integer\"},\"rights\":{\"type\":\"integer\"}},\"required\":[\"op\"]}},"
    .ascii "{\"name\":\"adamant_rcpu_eval\",\"description\":\"rcpu-style capsule evaluation: execute a totality-verified pure-BAIFAI compute/DB capsule inside an rfork private namespace with MMU fault isolation.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"handler_op\":{\"type\":\"integer\"},\"param\":{\"type\":\"integer\"},\"kv_key\":{\"type\":\"string\"},\"ns_mask\":{\"type\":\"integer\"},\"proven_total\":{\"type\":\"boolean\"}},\"required\":[\"proven_total\"]}},"
    .ascii "{\"name\":\"adamant_plumb\",\"description\":\"Plumber-style router: route a typed semantic event directly to a live /srv/<dst_port> BAIFAI worker capsule.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"dst_port\":{\"type\":\"integer\"},\"param\":{\"type\":\"integer\"}},\"required\":[\"dst_port\"]}},"
    .ascii "{\"name\":\"adamant_kv_scan\",\"description\":\"Scan tuples and 32-bit CAS versions across the ACID Key-Value database with optional key prefix filter.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"prefix\":{\"type\":\"string\"}}}},"
    .asciz "{\"name\":\"adamant_tls_cert\",\"description\":\"Hot-load and persist a public CA / Let's Encrypt X.509v3 TLS 1.3 certificate chain bound to Factotum's non-exportable P-256 enclave key.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"cert_list_hex\":{\"type\":\"string\"},\"cert_count\":{\"type\":\"integer\"},\"cert_alg\":{\"type\":\"integer\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"cert_list_hex\",\"cert_count\"]}}]}"

str_rpc_err_405: .asciz "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32600,\"message\":\"Use HTTP POST for Streamable HTTP MCP\"}}"
str_rpc_err_401: .asciz "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32001,\"message\":\"Unauthorized: supply Authorization: Bearer <token>\"}}"
str_rpc_err_400: .asciz "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32601,\"message\":\"Invalid JSON-RPC 2.0 request or unknown MCP tool\"}}"

.section .text.boot,"ax"
