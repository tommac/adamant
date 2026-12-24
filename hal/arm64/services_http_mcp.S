// ============================================================================
// Adamant OS 1.0 — Beacon v2 HTTP/HTTPS (:80 & :443), HSTS, ACME, Prometheus
// /metrics, Dynamic Sandboxed /api/* Services, /_adamant/* REST & 16-Tool MCP v2
// ============================================================================

// One member of the JSON object x26 (w27 bytes up to the end of the body), read by \reader. A string goes to x4, at most w5.
.macro arg reader, key, klen
    mov  x0, x26
    mov  w1, w27
    addr x2, \key
    mov  w3, #\klen
    bl   \reader
.endm
// The same for an optional unsigned integer: x0 = value, or \dflt when it is absent; anything else goes to \bad.
.macro arg_uint key, klen, dflt, bad
    arg  json_member_uint, \key, \klen
    cmp  w1, #2
    b.eq \bad
    mov  x9, #\dflt
    cmp  w1, #0
    csel x0, x9, x0, eq
.endm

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

// Bounded form of buf_put_json_escaped: x3 = end, the first address that must stay untouched.
// Output: x0 = next write address, or 0 when the escaped text does not fit. Nothing at or past x3 is written.
buf_put_json_escaped_lim:
    cbz  w2, 9f
1:  add  x10, x0, #2            // one step writes one or two bytes
    cmp  x10, x3
    b.hi 7f
    ldrb w9, [x1], #1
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
7:  mov  x0, #0
    ret

// Bytes buf_put_json_escaped adds to a text: one for each '"', '\\', LF, CR and TAB.
// Input: x0 = src, w1 = len. Output: x0 = added bytes. Clobbers x1, x9, x10.
json_escape_extra:
    mov  x10, #0
    cbz  w1, 3f
1:  ldrb w9, [x0], #1
    cmp  w9, #'"'
    b.eq 2f
    cmp  w9, #'\\'
    b.eq 2f
    cmp  w9, #10
    b.eq 2f
    cmp  w9, #13
    b.eq 2f
    cmp  w9, #9
    b.ne 21f
2:  add  x10, x10, #1
21: subs w1, w1, #1
    b.ne 1b
3:  mov  x0, x10
    ret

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

// ---------------------------------------------------------------------------------------------------------------------
// HTTP/1.1 head: one strict parser for :80 and :443. Nothing here repairs or guesses (bf_http_head_admit decides).
// ---------------------------------------------------------------------------------------------------------------------
.equ HTTP_HEAD_MAX,         16384
.equ HTTP_RX_MAX,           (0x20000 - 16)  // longest request a slot can hold

// Is the name at x0 (w1 bytes) the lower-case NUL-terminated name at x2, ignoring case? -> w0. Clobbers w9-w12.
http_name_is:
    mov  w9, #0
1:  ldrb w10, [x2, w9, uxtw]
    cmp  w9, w1
    b.hs 3f
    cbz  w10, 8f
    ldrb w11, [x0, w9, uxtw]
    sub  w12, w11, #'A'
    cmp  w12, #25
    add  w12, w11, #32
    csel w11, w12, w11, ls
    cmp  w11, w10
    b.ne 8f
    add  w9, w9, #1
    b    1b
3:  cbnz w10, 8f
    mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// Is the text at x0 (w1 bytes) a Host value: a name or IPv4 address, or [IPv6], with an optional port 1..65535? -> w0
http_host_valid:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    mov  w24, #0                // position
    cbz  w23, 80f
    ldrb w9, [x22]
    cmp  w9, #'['
    b.eq 20f

    mov  w25, #'.'              // previous character: a name does not start with a dot
1:  cmp  w24, w23
    b.hs 5f
    ldrb w0, [x22, w24, uxtw]
    cmp  w0, #':'
    b.eq 5f
    cmp  w0, #'.'
    b.ne 2f
    cmp  w25, #'.'
    b.eq 80f
2:  mov  w25, w0
    invoke http_host_char
    cbz  x0, 80f
    add  w24, w24, #1
    b    1b
5:  cbz  w24, 80f
    cmp  w24, #253
    b.hi 80f
    b    40f

20: mov  w24, #1
21: cmp  w24, w23
    b.hs 80f
    ldrb w0, [x22, w24, uxtw]
    add  w24, w24, #1
    cmp  w0, #']'
    b.eq 25f
    invoke http_ip6_char
    cbz  x0, 80f
    b    21b
25: cmp  w24, #4                // "[::]"
    b.lo 80f
    cmp  w24, #47
    b.hi 80f

40: cmp  w24, w23               // port
    b.eq 70f
    ldrb w9, [x22, w24, uxtw]
    cmp  w9, #':'
    b.ne 80f
    add  w24, w24, #1
    cmp  w24, w23
    b.hs 80f
    mov  x0, #0
41: ldrb w1, [x22, w24, uxtw]
    invoke http_dec_step
    add  w24, w24, #1
    cmp  w24, w23
    b.lo 41b
    sub  x0, x0, #1
    mov  x9, #65534
    cmp  x0, x9
    b.hi 80f
70: mov  w0, #1
    b    90f
80: mov  w0, #0
90: ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Parse the head of the request at x0 (w1 bytes received) into SVP_HEAD. Returns w0 = HD_STATUS.
http_parse_head:
    sub  sp, sp, #96
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0
    mov  x24, #SVP_HEAD
    add  x24, x19, x24
    stp  xzr, xzr, [x24, #0]
    stp  xzr, xzr, [x24, #16]
    stp  xzr, xzr, [x24, #32]
    stp  xzr, xzr, [x24, #48]

    // 1. Where does it end? A NUL, or a CR or LF that is not part of a CRLF, is refused as soon as it arrives.
    mov  w9, #HTTP_HEAD_MAX
    cmp  w1, w9
    csel w23, w1, w9, ls
    mov  w10, #0                // position
    mov  w12, #0                // start of the line
1:  cmp  w10, w23
    b.hs 3f
    ldrb w11, [x22, w10, uxtw]
    cbz  w11, 80f
    cmp  w11, #10
    b.eq 80f
    cmp  w11, #13
    b.eq 2f
    add  w10, w10, #1
    b    1b
2:  add  w13, w10, #1
    cmp  w13, w23
    b.hs 3f
    ldrb w11, [x22, w13, uxtw]
    cmp  w11, #10
    b.ne 80f
    add  w13, w13, #1
    cmp  w10, w12
    mov  w10, w13
    mov  w12, w13
    b.ne 1b
    mov  w23, w13               // the empty line
    str  w23, [x24, #HD_LEN]
    b    4f
3:  mov  w9, #HTTP_HEAD_MAX
    cmp  w23, w9
    b.lo 90f                    // status 0: more bytes needed
    mov  w9, #431
    b    89f

4:  // 2. Request line: method SP target SP HTTP/1.1 CRLF
    mov  w28, #0                // facts
    mov  w25, #0                // position
5:  ldrb w0, [x22, w25, uxtw]
    cmp  w0, #' '
    b.eq 6f
    invoke http_name_char
    cbz  x0, 80f
    add  w25, w25, #1
    b    5b
6:  cbz  w25, 80f
    addr x26, tbl_http_methods
    mov  w27, #1
7:  mov  x0, x22
    mov  w1, w25
    mov  x2, x26
    bl   str_eq_n
    cbnz w0, 8f
    add  x26, x26, #8
    add  w27, w27, #1
    cmp  w27, #6
    b.ls 7b
    mov  w27, #0
8:  str  w27, [x24, #HD_METHOD]
    add  w25, w25, #1
    str  w25, [x24, #HD_TARGET]
    ldrb w9, [x22, w25, uxtw]
    cmp  w9, #'/'
    b.ne 9f
    orr  w28, w28, #4
9:  ldrb w0, [x22, w25, uxtw]
    cmp  w0, #' '
    b.eq 10f
    invoke http_target_char
    cbz  x0, 80f
    add  w25, w25, #1
    b    9b
10: ldr  w9, [x24, #HD_TARGET]
    subs w9, w25, w9
    b.eq 80f
    str  w9, [x24, #HD_TARGET_LEN]
    add  w25, w25, #1
    add  x9, x22, w25, uxtw     // "HTTP/d.d\r\n": the CRLF is the first one, so the bytes exist
    ldrb w10, [x9, #0]
    cmp  w10, #'H'
    b.ne 80f
    ldrb w10, [x9, #1]
    cmp  w10, #'T'
    b.ne 80f
    ldrb w10, [x9, #2]
    cmp  w10, #'T'
    b.ne 80f
    ldrb w10, [x9, #3]
    cmp  w10, #'P'
    b.ne 80f
    ldrb w10, [x9, #4]
    cmp  w10, #'/'
    b.ne 80f
    ldrb w10, [x9, #5]
    sub  w11, w10, #'0'
    cmp  w11, #9
    b.hi 80f
    ldrb w12, [x9, #6]
    cmp  w12, #'.'
    b.ne 80f
    ldrb w12, [x9, #7]
    sub  w13, w12, #'0'
    cmp  w13, #9
    b.hi 80f
    ldrb w14, [x9, #8]
    cmp  w14, #13
    b.ne 80f
    orr  w28, w28, #1
    cmp  w11, #1
    ccmp w13, #1, #0, eq
    b.ne 11f
    orr  w28, w28, #2
11: add  w25, w25, #10
    orr  w28, w28, #8           // field lines: well-formed until one is not

    // 3. Fields: name ":" OWS value OWS CRLF
12: ldrb w9, [x22, w25, uxtw]
    cmp  w9, #13
    b.eq 60f                    // the empty line
    mov  w26, w25               // name
13: ldrb w0, [x22, w25, uxtw]
    cmp  w0, #':'
    b.eq 14f
    invoke http_name_char
    cbz  x0, 80f                // also a folded line, or a space before the colon
    add  w25, w25, #1
    b    13b
14: sub  w27, w25, w26
    cbz  w27, 80f
    str  w27, [sp, #72]         // name length
    add  w25, w25, #1
15: ldrb w9, [x22, w25, uxtw]
    cmp  w9, #' '
    b.eq 16f
    cmp  w9, #9
    b.ne 17f
16: add  w25, w25, #1
    b    15b
17: mov  w27, w25               // value
    str  w25, [sp, #76]         // end of the value without trailing white space
18: ldrb w0, [x22, w25, uxtw]
    cmp  w0, #13
    b.eq 20f
    add  w25, w25, #1
    cmp  w0, #' '
    b.eq 18b
    cmp  w0, #9
    b.eq 18b
    str  w25, [sp, #76]
    invoke http_value_char
    cbnz x0, 18b
    b    80f
20: add  w25, w25, #2
    add  x0, x22, w26, uxtw
    ldr  w1, [sp, #72]
    ldr  w9, [sp, #76]
    sub  w9, w9, w27
    str  w9, [sp, #80]          // value length

    addr x2, str_field_host
    bl   http_name_is
    cbz  w0, 30f
    mov  w0, #0
    bl   http_count_field
    ldr  w1, [sp, #80]
    str  w27, [x24, #HD_HOST]
    str  w1, [x24, #HD_HOST_LEN]
    add  x0, x22, w27, uxtw
    bl   http_host_valid
    bfi  w28, w0, #4, #1
    b    12b
30: add  x0, x22, w26, uxtw
    ldr  w1, [sp, #72]
    addr x2, str_field_clen
    bl   http_name_is
    cbz  w0, 40f
    mov  w0, #8
    bl   http_count_field
    ldr  w26, [sp, #80]
    mov  x0, #-1
    cbz  w26, 32f
    mov  x0, #0
31: ldrb w1, [x22, w27, uxtw]
    invoke http_dec_step
    add  w27, w27, #1
    subs w26, w26, #1
    b.ne 31b
32: str  x0, [x24, #HD_CLEN]
    b    12b
40: add  x0, x22, w26, uxtw
    ldr  w1, [sp, #72]
    addr x2, str_field_auth
    bl   http_name_is
    cbz  w0, 50f
    mov  w0, #16
    bl   http_count_field
    ldr  w1, [sp, #80]
    str  w27, [x24, #HD_AUTH]
    str  w1, [x24, #HD_AUTH_LEN]
    b    12b
50: add  x0, x22, w26, uxtw
    ldr  w1, [sp, #72]
    addr x2, str_field_te
    bl   http_name_is
    bfi  w9, w0, #5, #1
    and  w9, w9, #32
    orr  w28, w28, w9
    b    12b

60: str  w28, [x24, #HD_FACTS]
    uxtw x0, w28
    ldr  w1, [x24, #HD_COUNTS]
    ldr  x2, [x24, #HD_CLEN]
    mov  w3, #HTTP_RX_MAX
    sub  w3, w3, w23
    invoke http_head_admit
    str  w0, [x24, #HD_STATUS]
    b    90f

80: mov  w9, #400
89: str  w9, [x24, #HD_STATUS]
90: ldr  w0, [x24, #HD_STATUS]
    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #96
    ret

// Count one more field in the byte of HD_COUNTS at bit w0; stays at 255. Clobbers w9-w11.
http_count_field:
    ldr  w9, [x24, #HD_COUNTS]
    lsr  w10, w9, w0
    and  w10, w10, #255
    cmp  w10, #255
    b.eq 1f
    mov  w11, #1
    lsl  w11, w11, w0
    add  w9, w9, w11
    str  w9, [x24, #HD_COUNTS]
1:  ret

// Do w1 bytes at x0 equal the NUL-terminated text at x2? -> w0. Clobbers w9-w11.
str_eq_n:
    mov  w9, #0
1:  ldrb w10, [x2, w9, uxtw]
    cmp  w9, w1
    b.hs 3f
    ldrb w11, [x0, w9, uxtw]
    cmp  w10, w11
    b.ne 8f
    cbz  w10, 8f
    add  w9, w9, #1
    b    1b
3:  cbnz w10, 8f
    mov  w0, #1
    ret
8:  mov  w0, #0
    ret

.pushsection .rodata.boot,"a"
.balign 8
tbl_http_methods:
    .ascii "GET\0\0\0\0\0HEAD\0\0\0\0POST\0\0\0\0PUT\0\0\0\0\0DELETE\0\0OPTIONS\0"
str_field_host: .asciz "host"
str_field_clen: .asciz "content-length"
str_field_auth: .asciz "authorization"
str_field_te:   .asciz "transfer-encoding"
.popsection
.balign 4

// The TCP slot whose receive buffer holds the request at x0 -> x0 = slot entry, or 0. Clobbers x9, x10.
http_slot_of:
    ldr  x9, [x19, #ST_WS_BASE]
    sub  x9, x0, x9
    mov  x10, #WS_TCP_RX_OFF
    sub  x9, x9, x10
    lsr  x9, x9, #17
    cmp  x9, #TCP_MAX_SLOTS
    mov  x0, #0
    b.hs 1f
    mov  x10, #ST_TCP_TABLE
    add  x10, x19, x10
    add  x0, x10, x9, lsl #6
1:  ret

// Does the parsed request (head at SVP_HEAD) have to be refused because it came in cleartext?
// x0 = request, w1 = 1 over TLS -> w0 = 1 refuse (bf_http_cleartext_refused)
http_cleartext_gate:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  w25, w1
    mov  x24, #SVP_HEAD
    add  x24, x19, x24
    ldr  w9, [x24, #HD_TARGET]
    add  x22, x0, w9, uxtw
    ldr  w23, [x24, #HD_TARGET_LEN]
    addr x10, tbl_tls_paths
1:  ldrb w11, [x10], #1         // length, then text; 0 ends the table
    cbz  w11, 4f
    mov  w12, #0
2:  cmp  w12, w23
    b.hs 3f
    ldrb w13, [x22, w12, uxtw]
    ldrb w14, [x10, w12, uxtw]
    cmp  w13, w14
    b.ne 3f
    add  w12, w12, #1
    cmp  w12, w11
    b.lo 2b
    mov  x0, #1
    b    5f
3:  add  x10, x10, w11, uxtw
    b    1b
4:  mov  x0, #0
5:  ldr  w1, [x24, #HD_COUNTS]
    lsr  w1, w1, #16
    uxtw x2, w25
    invoke http_cleartext_refused
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret
.pushsection .rodata.boot,"a"
.balign 8
tbl_tls_paths:
    .byte 5
    .ascii "/_acp"
    .byte 9
    .ascii "/_adamant"
    .byte 8
    .ascii "/_baifai"
    .byte 0
.popsection
.balign 4

// Can the request received so far be answered? x0 = start of the slot's receive buffer, w1 = bytes in it. x0 = 1/0.
// A request that will be refused is answered from its head alone: its body is neither awaited nor read.
http_check_complete:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    bl   http_parse_head
    cbz  w0, 9f
    cmp  w0, #200
    b.ne 7f
    mov  x0, x22
    bl   http_slot_of
    mov  w1, #0
    cbz  x0, 1f
    ldrb w1, [x0, #TCS_IS_TLS]
    cmp  w1, #0
    cset w1, ne
1:  mov  x0, x22
    bl   http_cleartext_gate
    cbnz w0, 7f
    mov  x9, #SVP_HEAD
    add  x9, x19, x9
    ldr  x0, [x9, #HD_CLEN]
    ldr  w10, [x9, #HD_LEN]
    sub  w1, w23, w10
    invoke http_body_state
    cbz  x0, 9f
7:  mov  x0, #1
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
    mov  x3, #0
// The same among the drafts of principal x3
cow_find_owned:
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
    ldr  x13, [x11, #INO_PRINCIPAL]
    cmp  x13, x3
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

// Remove the file with inode x1 from volume x0; the extents of the others move together (keys keep their offsets right too)
cow_drop_inode:
    stp  x29, x30, [sp, #-32]!
    ldp  w9, w10, [x1, #0x08]   // offset, length
    add  w10, w10, #7
    bic  w10, w10, #7
    str  x0, [sp, #16]
    stp  w9, w10, [sp, #24]
    mov  x0, x1
    mov  x1, #COW_INODE_STRIDE
    bl   mem_zero_bytes
    ldr  x0, [sp, #16]
    ldp  w1, w2, [sp, #24]
    bl   cow_excise_extent
    ldp  x29, x30, [sp], #32
    ret

// Store or replace a website file in a volume, as bf_cow_inode_admit allows it.
// Input: x0 = path, w1 = length, x2 = bytes (not in this volume), w3 = length, x4 = volume, x5 = principal of a draft or 0
// Output: w0 = HTTP status (200, 201, 400, 413, 507), x1 = etag_fnv, x2 = inode
cow_put_file:
    stp  x29, x30, [sp, #-96]!
    stp  x4, x5, [sp, #72]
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

    ldp  x27, x3, [sp, #72]
    mov  x0, x27
    mov  x1, x22
    mov  w2, w23
    bl   cow_find_owned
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
    // A full table counts as 255 for bf_cow_inode_admit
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
    mov  x0, x27
    mov  x1, x22
    mov  w2, w23
    ldr  x3, [sp, #80]
    bl   cow_find_owned
    mov  x1, x0
    mov  x0, x27
    bl   cow_drop_inode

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

    ldr  x9, [sp, #80]
    str  x9, [x28, #INO_PRINCIPAL]
    mov  w0, w26
    mov  x1, x14
    mov  x2, x28

9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #96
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
    addr x1, str_http_431
    cmp  w9, #431
    b.eq 1f
    addr x1, str_http_501
    cmp  w9, #501
    b.eq 1f
    addr x1, str_http_503
    cmp  w9, #503
    b.eq 1f
    addr x1, str_http_505
    cmp  w9, #505
    b.eq 1f
    addr x1, str_http_507
    cmp  w9, #507
    b.eq 1f
    addr x1, str_http_500       // also for a status without a line of its own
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

// ---------------------------------------------------------------------------------------------------------------------
// JSON: json_check admits a whole body or none of it; the readers below only ever see admitted bodies.
// ---------------------------------------------------------------------------------------------------------------------
.equ JSON_DEPTH,            16
.equ JSON_KEYS,             256             // member names of all objects that are open at one point
.equ JSON_KEYS_OBJ,         64              // member names of one object

// Can x0[0..w1) be shown in JSON without a change: UTF-8, and no control character but TAB, LF and CR? -> w0 = 1/0.
text_check:
    add  x9, x0, w1, uxtw
    mov  x10, x0
    mov32 x11, 0xFFFFD9FF
1:  cmp  x10, x9
    b.hs utf8_check
    ldrb w12, [x10], #1
    cmp  w12, #32
    b.hs 1b
    lsr  w12, w11, w12
    tbz  w12, #0, 1b
    mov  w0, #0
    ret

// Is x0[0..w1) well-formed UTF-8 (no overlong form, no surrogate, nothing above U+10FFFF)? -> w0 = 1/0. Clobbers w9-w14.
utf8_check:
    add  x9, x0, w1, uxtw
1:  cmp  x0, x9
    b.hs 7f
    ldrb w10, [x0], #1
    tbz  w10, #7, 1b
    mov  w12, #0x80             // range of the next byte
    mov  w13, #0xBF
    mov  w11, #1                // bytes to follow
    sub  w14, w10, #0xC2
    cmp  w14, #(0xDF - 0xC2)
    b.ls 3f
    mov  w11, #2
    and  w14, w10, #0xF0
    cmp  w14, #0xE0
    b.ne 2f
    cmp  w10, #0xE0
    mov  w14, #0xA0
    csel w12, w14, w12, eq
    cmp  w10, #0xED
    mov  w14, #0x9F
    csel w13, w14, w13, eq
    b    3f
2:  mov  w11, #3
    sub  w14, w10, #0xF0
    cmp  w14, #4
    b.hi 8f
    mov  w14, #0x90
    cmp  w10, #0xF0
    csel w12, w14, w12, eq
    cmp  w10, #0xF4
    mov  w14, #0x8F
    csel w13, w14, w13, eq
3:  cmp  x0, x9
    b.hs 8f
    ldrb w10, [x0], #1
    cmp  w10, w12
    b.lo 8f
    cmp  w10, w13
    b.hi 8f
    mov  w12, #0x80
    mov  w13, #0xBF
    subs w11, w11, #1
    b.ne 3b
    b    1b
7:  mov  w0, #1
    ret
8:  mov  w0, #0
    ret

// Is x0[0..w1) exactly one RFC 8259 object, with nothing but white space around it? -> w0 = 1/0
// Also refused, because two readers could take it differently: a member name used twice in one object, an escape in a
// member name, \u0000, half of a surrogate pair, and more nesting or members than the limits above.
json_check:
    sub  sp, sp, #(64 + JSON_DEPTH * 4 + JSON_KEYS * 8)
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    // [sp + 64] first name of each open level, [sp + 128] names: u32 offset, u32 length
    mov  x22, x0                // next byte
    add  x23, x0, w1, uxtw      // end
    mov  x24, x0
    mov  w25, #0                // open levels
    mov  w26, #0                // bit per level: 1 = object
    mov  w27, #0                // names on the stack
    bl   utf8_check
    cbz  w0, 80f
    bl   json_ws
    cmp  w9, #'{'
    b.ne 80f

10: // value; w9 = its first byte
    cmp  w9, #'{'
    b.eq 20f
    cmp  w9, #'['
    b.eq 21f
    cmp  w9, #'"'
    b.eq 30f
    cmp  w9, #'t'
    b.eq 40f
    cmp  w9, #'f'
    b.eq 41f
    cmp  w9, #'n'
    b.eq 42f
    b    50f

20: cmp  w25, #JSON_DEPTH
    b.hs 80f
    add  x10, sp, #64
    str  w27, [x10, w25, uxtw #2]
    lsl  w26, w26, #1
    orr  w26, w26, #1
    add  w25, w25, #1
    add  x22, x22, #1
    bl   json_ws
    cmp  w9, #'}'
    b.eq 26f
    b    23f
21: cmp  w25, #JSON_DEPTH
    b.hs 80f
    lsl  w26, w26, #1
    add  w25, w25, #1
    add  x22, x22, #1
    bl   json_ws
    cmp  w9, #']'
    b.eq 27f
    b    10b

23: // member name, then ':' and its value
    cmp  w9, #'"'
    b.ne 80f
    add  x22, x22, #1
    sub  x10, x22, x24          // offset
    mov  w11, #0                // length
24: cmp  x22, x23
    b.hs 80f
    ldrb w9, [x22], #1
    cmp  w9, #'"'
    b.eq 25f
    cmp  w9, #'\\'
    b.eq 80f
    cmp  w9, #32
    b.lo 80f
    add  w11, w11, #1
    b    24b
25: cmp  w27, #JSON_KEYS
    b.hs 80f
    add  x12, sp, #64
    sub  w13, w25, #1
    ldr  w13, [x12, w13, uxtw #2]   // first name of this object
    sub  w14, w27, w13
    cmp  w14, #JSON_KEYS_OBJ
    b.hs 80f
    add  x12, sp, #128
251:cmp  w13, w27
    b.hs 254f
    add  x14, x12, w13, uxtw #3
    ldp  w15, w16, [x14]
    add  w13, w13, #1
    cmp  w16, w11
    b.ne 251b
    add  x15, x24, w15, uxtw
    add  x16, x24, x10
    mov  w17, #0
252:cmp  w17, w11
    b.hs 80f                    // the same name again
    ldrb w14, [x15, w17, uxtw]
    ldrb w9, [x16, w17, uxtw]
    add  w17, w17, #1
    cmp  w14, w9
    b.eq 252b
    b    251b
254:add  x14, x12, w27, uxtw #3
    stp  w10, w11, [x14]
    add  w27, w27, #1
    bl   json_ws
    cmp  w9, #':'
    b.ne 80f
    add  x22, x22, #1
    bl   json_ws
    b    10b

26: add  x10, sp, #64           // '}' drops the names of the object
    sub  w11, w25, #1
    ldr  w27, [x10, w11, uxtw #2]
27: add  x22, x22, #1
    lsr  w26, w26, #1
    sub  w25, w25, #1

28: // after a value
    bl   json_ws
    cbz  w25, 70f
    tbz  w26, #0, 29f
    cmp  w9, #'}'
    b.eq 26b
    cmp  w9, #','
    b.ne 80f
    add  x22, x22, #1
    bl   json_ws
    b    23b
29: cmp  w9, #']'
    b.eq 27b
    cmp  w9, #','
    b.ne 80f
    add  x22, x22, #1
    bl   json_ws
    b    10b

30: // string
    add  x22, x22, #1
31: cmp  x22, x23
    b.hs 80f
    ldrb w9, [x22], #1
    cmp  w9, #'"'
    b.eq 28b
    cmp  w9, #32
    b.lo 80f
    cmp  w9, #'\\'
    b.ne 31b
    cmp  x22, x23
    b.hs 80f
    ldrb w9, [x22], #1
    cmp  w9, #'u'
    b.eq 33f
    addr x10, str_json_escapes
32: ldrb w11, [x10], #1
    cbz  w11, 80f
    cmp  w11, w9
    b.ne 32b
    b    31b
33: bl   json_hex4
    cbz  w9, 80f                // not four digits, or U+0000
    lsr  w10, w9, #10
    cmp  w10, #(0xDC00 >> 10)
    b.eq 80f
    cmp  w10, #(0xD800 >> 10)
    b.ne 31b
    add  x10, x22, #2
    cmp  x10, x23
    b.hi 80f
    ldrb w9, [x22], #1
    cmp  w9, #'\\'
    b.ne 80f
    ldrb w9, [x22], #1
    cmp  w9, #'u'
    b.ne 80f
    bl   json_hex4
    lsr  w10, w9, #10
    cmp  w10, #(0xDC00 >> 10)
    b.eq 31b
    b    80f

40: addr x10, str_json_true
    b    43f
41: addr x10, str_json_false
    b    43f
42: addr x10, str_json_null
43: ldrb w11, [x10], #1
    cbz  w11, 28b
    cmp  x22, x23
    b.hs 80f
    ldrb w9, [x22], #1
    cmp  w9, w11
    b.eq 43b
    b    80f

50: // number: -? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?
    cmp  w9, #'-'
    b.ne 51f
    add  x22, x22, #1
51: bl   json_digit
    cbz  w10, 80f
    cmp  w9, #'0'
    b.ne 52f
    bl   json_digit             // no digit may follow a leading zero
    cbnz w10, 80f
    b    53f
52: bl   json_digit
    cbnz w10, 52b
53: cmp  x22, x23
    b.hs 80f                    // the object is still open
    ldrb w9, [x22]
    cmp  w9, #'.'
    b.ne 55f
    add  x22, x22, #1
    bl   json_digit
    cbz  w10, 80f
54: bl   json_digit
    cbnz w10, 54b
    cmp  x22, x23
    b.hs 80f
    ldrb w9, [x22]
55: orr  w9, w9, #0x20
    cmp  w9, #'e'
    b.ne 28b
    add  x22, x22, #1
    cmp  x22, x23
    b.hs 80f
    ldrb w9, [x22]
    cmp  w9, #'+'
    b.eq 56f
    cmp  w9, #'-'
    b.ne 57f
56: add  x22, x22, #1
57: bl   json_digit
    cbz  w10, 80f
58: bl   json_digit
    cbnz w10, 58b
    b    28b

70: cmp  x22, x23               // white space was skipped: this has to be the end
    cset w0, eq
    b    90f
80: mov  w0, #0
90: ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #(64 + JSON_DEPTH * 4 + JSON_KEYS * 8)
    ret

// Helpers of json_check on x22 = next byte, x23 = end.
json_ws:                        // skip white space; w9 = the byte behind it (not consumed), 0 at the end
1:  mov  w9, #0
    cmp  x22, x23
    b.hs 2f
    ldrb w9, [x22]
    cmp  w9, #' '
    b.eq 3f
    cmp  w9, #10
    b.eq 3f
    cmp  w9, #13
    b.eq 3f
    cmp  w9, #9
    b.eq 3f
2:  ret
3:  add  x22, x22, #1
    b    1b
json_digit:                     // consume one digit: w9 = it, w10 = 1; w10 = 0 if there is none
    mov  w10, #0
    cmp  x22, x23
    b.hs 1f
    ldrb w9, [x22]
    sub  w11, w9, #'0'
    cmp  w11, #9
    b.hi 1f
    add  x22, x22, #1
    mov  w10, #1
1:  ret
json_hex4:                      // consume four hexadecimal digits: w9 = value; 0 = not there
    sub  x10, x23, x22
    cmp  x10, #4
    b.lo 8f
    mov  w9, #0
    mov  w10, #4
1:  ldrb w11, [x22], #1
    sub  w12, w11, #'0'
    cmp  w12, #9
    b.ls 2f
    orr  w12, w11, #0x20
    sub  w12, w12, #'a'
    cmp  w12, #5
    b.hi 8f
    add  w12, w12, #10
2:  orr  w9, w12, w9, lsl #4
    subs w10, w10, #1
    b.ne 1b
    ret
8:  mov  w9, #0
    ret

.pushsection .rodata.boot,"a"
.balign 8
str_json_escapes: .asciz "\"\\/bfnrt"
str_json_true:    .asciz "true"
str_json_false:   .asciz "false"
str_json_null:    .asciz "null"
.popsection
.balign 4

// Find a member of one object: not of an object inside it, and not text in a string.
// Input: x0 = the object of an admitted body, or the ':' or white space before it, w1 = bytes up to the end of the body,
// x2 = name with its quotes, w3 = length of that. Output: x0 = pointer after the name, or 0. Clobbers w9-w14.
find_json_key:
    add  x10, x0, w1, uxtw      // end
1:  cmp  x0, x10
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #':'
    b.eq 1b
    cmp  w9, #32
    b.ls 1b
    cmp  w9, #'{'
    b.ne 8f

2:  cmp  x0, x10                // next member
    b.hs 8f
    ldrb w9, [x0]
    cmp  w9, #'"'
    b.eq 3f
    cmp  w9, #'}'
    b.eq 8f
    add  x0, x0, #1
    b    2b
3:  mov  w11, #0
4:  cmp  w11, w3
    b.hs 7f
    add  x12, x0, w11, uxtw
    cmp  x12, x10
    b.hs 8f
    ldrb w9, [x12]
    ldrb w12, [x2, w11, uxtw]
    add  w11, w11, #1
    cmp  w9, w12
    b.eq 4b
    mov  w13, #0                // skip the name, then the value: strings whole, brackets counted
    mov  w14, #0                // 1 after ':'
5:  cmp  x0, x10
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #'"'
    b.eq 6f
    orr  w11, w9, #0x20         // '[' -> '{', ']' -> '}'
    cmp  w11, #'{'
    cinc w13, w13, eq
    cmp  w11, #'}'
    b.ne 51f
    cbz  w13, 8f                // end of the object itself
    sub  w13, w13, #1
51: cmp  w9, #','
    ccmp w13, #0, #0, eq
    b.ne 5b
    b    2b
6:  cmp  x0, x10
    b.hs 8f
    ldrb w9, [x0], #1
    cmp  w9, #'"'
    b.eq 5b
    cmp  w9, #'\\'
    b.ne 6b
    add  x0, x0, #1
    b    6b
7:  add  x0, x0, w3, uxtw
    ret
8:  mov  x0, #0
    ret

// How many members has the object x0 (w1 bytes up to the end of the admitted body) itself? -> w0. Clobbers w9-w12.
json_count_members:
    add  x10, x0, w1, uxtw
    mov  w11, #0                // depth
    mov  w12, #0
1:  cmp  x0, x10
    b.hs 9f
    ldrb w9, [x0], #1
    cmp  w9, #'"'
    b.eq 3f
    cmp  w9, #':'
    ccmp w11, #1, #0, eq
    cinc w12, w12, eq
    orr  w9, w9, #0x20          // '[' -> '{', ']' -> '}'
    cmp  w9, #'{'
    cinc w11, w11, eq
    cmp  w9, #'}'
    b.ne 1b
    subs w11, w11, #1
    b.hi 1b
9:  mov  w0, w12
    ret
3:  cmp  x0, x10
    b.hs 9b
    ldrb w9, [x0], #1
    cmp  w9, #'"'
    b.eq 1b
    cmp  w9, #'\\'
    b.ne 3b
    add  x0, x0, #1
    b    3b

// The value of a member that has to be an object. Input as find_json_key. Output: x0 = its '{', or 0.
json_member_object:
    stp  x29, x30, [sp, #-32]!
    add  x9, x0, w1, uxtw
    str  x9, [sp, #16]
    bl   find_json_key
    cbz  x0, 9f
    ldr  x10, [sp, #16]
1:  cmp  x0, x10
    b.hs 8f
    ldrb w9, [x0]
    cmp  w9, #'{'
    b.eq 9f
    add  x0, x0, #1
    cmp  w9, #':'
    b.eq 1b
    cmp  w9, #32
    b.ls 1b
8:  mov  x0, #0
9:  ldp  x29, x30, [sp], #32
    ret

// Read an optional flag. Input as find_json_key. Output: w1 = 0 absent, 1 present (w0 = 0/1), 2 neither true nor false.
json_member_bool:
    stp  x29, x30, [sp, #-32]!
    add  x9, x0, w1, uxtw
    str  x9, [sp, #16]
    bl   find_json_key
    mov  w1, #0
    cbz  x0, 9f
    ldr  x10, [sp, #16]
    mov  w1, #2
1:  cmp  x0, x10
    b.hs 9f
    ldrb w9, [x0], #1
    cmp  w9, #':'
    b.eq 1b
    cmp  w9, #32
    b.ls 1b
    cmp  w9, #'t'               // the body is admitted JSON: nothing else starts with these letters
    b.eq 2f
    cmp  w9, #'f'
    b.ne 9f
    mov  w0, #0
    mov  w1, #1
    b    9f
2:  mov  w0, #1
    mov  w1, #1
9:  ldp  x29, x30, [sp], #32
    ret

// Read an optional string. Input as json_extract_str. Output: w1 = 0 absent (x4[0] = 0), 1 present (w0 = length),
// 2 not a string, or longer than w5.
json_member_str:
    stp  x29, x30, [sp, #-64]!
    stp  x0, x1, [sp, #16]
    stp  x2, x3, [sp, #32]
    stp  x4, x5, [sp, #48]
    strb wzr, [x4]
    bl   find_json_key
    mov  w1, #0
    cbz  x0, 9f
    ldp  x0, x1, [sp, #16]
    ldp  x2, x3, [sp, #32]
    ldp  x4, x5, [sp, #48]
    bl   json_extract_str
    mov  w1, #1
    cmn  x0, #1
    cinc w1, w1, eq
9:  ldp  x29, x30, [sp], #64
    ret

// Whole body: absent (w1 = 0) or one admitted object? x0 = body -> w0 = 1/0
json_body_ok:
    cbnz w1, json_check
    mov  w0, #1
    ret

// tools/list for a valid credential: the entries of str_mcp_tools_res that bf_tool_listed allows the caller of this
// request. x0 = buffer -> x0 = its end
buf_put_tools:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    addr x1, str_mcp_tools_res
    addr x22, tbl_tool_entries
    ldrh w2, [x22, #2]          // what stands before the first entry
    bl   buf_putn
    mov  x23, x0
1:  ldrh w0, [x22], #4          // id, offset
    cbz  w0, 3f
    ldr  x1, [x19, #ST_CALLER_META]
    ldr  w2, [x19, #SVP_CLASS]
    ldr  w9, [x19, #ST_REQ_TLS]
    bfi  w2, w9, #2, #1
    invoke tool_listed
    cbz  w0, 1b
    ldrh w9, [x22, #-2]
    ldrh w2, [x22, #2]
    sub  w2, w2, w9             // up to the next entry, with the comma between them
    addr x1, str_mcp_tools_res
    add  x1, x1, x9
    mov  x0, x23
    bl   buf_putn
    mov  x23, x0
    b    1b
3:  mov  x0, x23
    ldrb w9, [x0, #-1]          // no comma after the last one
    cmp  w9, #','
    cset w9, eq
    sub  x0, x0, x9
    ldrh w9, [x22, #-2]
    addr x1, str_mcp_tools_res
    add  x1, x1, x9
    bl   buf_puts
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// How many of the names in the table x2 (length, name with its quotes; 0 ends it) are members of the object?
// x0 = object, w1 = bytes -> w0
json_count_known:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, xzr, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
1:  ldrb w3, [x24], #1
    cbz  w3, 9f
    mov  x0, x22
    mov  w1, w23
    mov  x2, x24
    add  x24, x24, w3, uxtw
    bl   find_json_key
    cbz  x0, 1b
    ldr  w9, [sp, #40]
    add  w9, w9, #1
    str  w9, [sp, #40]
    b    1b
9:  ldp  x24, x0, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Does the object carry one of the assertions that callers used to make about their own request? They prove nothing, so
// a request with one is refused instead of being believed or silently corrected. x0 = object, w1 = bytes -> w0 = 0: no
json_has_assertion:
    addr x2, tbl_assertions
    b    json_count_known

.pushsection .rodata.boot,"a"
.balign 8
tbl_assertions:
    .byte 11
    .ascii "\"bf2_valid\""
    .byte 14
    .ascii "\"proven_total\""
    .byte 18
    .ascii "\"forbidden_effect\""
    .byte 11
    .ascii "\"sig_valid\""
    .byte 0
.popsection
.balign 4

// The id of a JSON-RPC request (x0 = admitted body, w1 = len, x2 = out32): its exact token, or null when there is none.
json_extract_id:
    stp  x29, x30, [sp, #-32]!
    str  x2, [sp, #16]
    add  x9, x0, w1, uxtw
    str  x9, [sp, #24]
    addr x2, str_jkey_id
    mov  w3, #4
    bl   find_json_key
    ldr  x2, [sp, #16]
    ldr  x10, [sp, #24]
    cbz  x0, 3f
1:  ldrb w9, [x0]
    cmp  w9, #':'
    b.eq 2f
    cmp  w9, #32
    b.hi 4f
2:  add  x0, x0, #1
    b    1b
3:  mov  w9, #'n'               // no id (a notification): null, marker 0
    strb w9, [x2, #0]
    mov  w9, #'u'
    strb w9, [x2, #1]
    mov  w9, #'l'
    strb w9, [x2, #2]
    strb w9, [x2, #3]
    strb wzr, [x2, #4]
    strb wzr, [x2, #5]
    ldp  x29, x30, [sp], #32
    ret
4:  ldp  x29, x30, [sp], #32
    b    json_id_value_copy

// Copy a JSON-RPC id value into a 32-byte buffer for echoing: the exact token or "null", never a truncated,
// unterminated or raw-reflected one.
// Input: x0 = first character of the value (x0 < x10), x10 = end of body, x2 = out32.  Clobbers w9, x11, w12.
// Echoed exactly: an integer (optional '-', digits, no leading zero, at most 28 characters), a string of at most
// 29 printable ASCII characters without escapes, and the literal null.
// Anything else (longer ids, escapes, fractions, true/false, arrays, objects) is written as "null" with the
// marker byte out32[5] = 1 (present but not echoable); out32[5] = 0 for a literal null.
json_id_value_copy:
    mov  w11, #0
    ldrb w9, [x0]
    cmp  w9, #'"'
    b.eq 5f
    cmp  w9, #'n'
    b.eq 8f
4:  cmp  x0, x10
    b.hs 6f
    ldrb w9, [x0], #1
    cmp  w9, #','
    b.eq 6f
    cmp  w9, #'}'
    b.eq 6f
    cmp  w9, #32
    b.ls 6f
    cmp  w9, #'-'
    b.ne 41f
    cbnz w11, 7f                // '-' only in front
    b    42f
41: cmp  w9, #'0'
    b.lo 7f
    cmp  w9, #'9'
    b.hi 7f
42: cmp  w11, #28
    b.hs 7f                     // does not fit
    strb w9, [x2, w11, uxtw]
    add  w11, w11, #1
    b    4b
5:  strb w9, [x2, #0]           // opening quote
    add  x0, x0, #1
    mov  w11, #1
51: cmp  x0, x10
    b.hs 7f                     // unterminated
    cmp  w11, #31
    b.hs 7f                     // no room left for the closing quote and the NUL
    ldrb w9, [x0], #1
    cmp  w9, #'\\'
    b.eq 7f                     // escapes are not echoed
    cmp  w9, #32
    b.lo 7f
    cmp  w9, #126
    b.hi 7f
    strb w9, [x2, w11, uxtw]
    add  w11, w11, #1
    cmp  w9, #'"'
    b.ne 51b
    strb wzr, [x2, w11, uxtw]
    ret
6:  cbz  w11, 7f
    ldrb w9, [x2, #0]
    mov  w12, #0                // index of the first digit
    cmp  w9, #'-'
    cinc w12, w12, eq
    cmp  w12, w11
    b.hs 7f                     // "-" alone
    ldrb w9, [x2, w12, uxtw]
    add  w12, w12, #1
    cmp  w9, #'0'
    b.ne 61f
    cmp  w12, w11
    b.lo 7f                     // leading zero
61: strb wzr, [x2, w11, uxtw]
    ret
8:  add  x11, x0, #4            // the literal null (followed by a delimiter or the end of the body)
    cmp  x11, x10
    b.hi 7f
    ldrb w9, [x0, #1]
    cmp  w9, #'u'
    b.ne 7f
    ldrb w9, [x0, #2]
    cmp  w9, #'l'
    b.ne 7f
    ldrb w9, [x0, #3]
    cmp  w9, #'l'
    b.ne 7f
    mov  w12, #0
    cmp  x11, x10
    b.hs 9f
    ldrb w9, [x11]
    cmp  w9, #','
    b.eq 9f
    cmp  w9, #'}'
    b.eq 9f
    cmp  w9, #32
    b.ls 9f
7:  mov  w12, #1                // present but not echoable
9:  mov  w9, #'n'
    strb w9, [x2, #0]
    mov  w9, #'u'
    strb w9, [x2, #1]
    mov  w9, #'l'
    strb w9, [x2, #2]
    strb w9, [x2, #3]
    strb wzr, [x2, #4]
    strb w12, [x2, #5]
    ret

json_extract_str:
    stp  x29, x30, [sp, #-64]!  // [sp + 48] first half of a surrogate pair
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x4
    mov  w23, w5
    add  x24, x0, w1, uxtw
    bl   find_json_key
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
    b.ne 321f
    mov  w9, #9
    b    6f
321:cmp  w9, #'b'
    b.ne 322f
    mov  w9, #8
    b    6f
322:cmp  w9, #'f'
    b.ne 33f
    mov  w9, #12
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
    lsr  w12, w11, #10
    cmp  w12, #(0xD800 >> 10)
    b.eq 36f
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
    b    6f
36: // surrogate pair: json_check saw both halves
    add  x9, x0, #6
    cmp  x9, x24
    b.hi 8f
    and  w11, w11, #0x3ff
    str  w11, [sp, #48]
    ldrb w12, [x0, #2]
    ldrb w13, [x0, #3]
    bl   hex_nibble_pair
    mov  w17, w12
    ldrb w12, [x0, #4]
    ldrb w13, [x0, #5]
    add  x0, x0, #6
    bl   hex_nibble_pair
    orr  w12, w12, w17, lsl #8
    and  w12, w12, #0x3ff
    ldr  w11, [sp, #48]
    orr  w11, w12, w11, lsl #10
    add  w11, w11, #0x10, lsl #12
    add  w9, w25, #4
    cmp  w9, w23
    b.hi 8f
    lsr  w9, w11, #18
    orr  w9, w9, #0xF0
    strb w9, [x22, w25, uxtw]
    add  w25, w25, #1
    ubfx w9, w11, #12, #6
    orr  w9, w9, #0x80
    strb w9, [x22, w25, uxtw]
    add  w25, w25, #1
    ubfx w9, w11, #6, #6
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
    ldp  x29, x30, [sp], #64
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
    bl   find_json_key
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

// Read an optional member that must be a plain unsigned decimal integer. json_extract_int answers -1 both for a
// member that is absent and for one it cannot read, and takes 1.5, 1e9 and true for 1; a caller that has to
// refuse such a member instead of ignoring it uses this reader.
// Input: as json_extract_int.
// Output: w1 = 0: absent or null, 1: present (x0 = value, at most 10 digits), 2: present in any other form.
json_member_uint:
    mov  w4, #10
json_member_uint_n:             // w4 = most digits accepted (up to 18: the value stays below 2^63)
    stp  x29, x30, [sp, #-32]!
    str  x22, [sp, #16]
    add  x22, x0, w1, uxtw
    bl   find_json_key
    mov  w1, #0
    cbz  x0, 9f
1:  ldrb w9, [x0], #1           // find_json_key saw this ':' inside the buffer
    cmp  w9, #':'
    b.ne 1b
    mov  w1, #2
2:  cmp  x0, x22
    b.hs 9f
    ldrb w9, [x0]
    cmp  w9, #32
    b.hi 3f
    add  x0, x0, #1
    b    2b
3:  cmp  w9, #'n'               // null: the same as leaving the member out
    b.eq 8f
    mov  x11, #0                // value
    mov  w12, #0                // digits
    mov  x13, #10
4:  sub  w10, w9, #'0'
    cmp  w10, #9
    b.hi 5f
    madd x11, x11, x13, x10
    add  w12, w12, #1
    cmp  w12, w4
    b.hi 9f
    add  x0, x0, #1
    cmp  x0, x22
    b.hs 6f
    ldrb w9, [x0]
    b    4b
5:  cbz  w12, 9f                // text, true, false, a sign, a nested value
    cmp  w9, #','
    b.eq 6f
    cmp  w9, #'}'
    b.eq 6f
    cmp  w9, #32
    b.hi 9f                     // a fraction, an exponent or anything else behind the digits
6:  mov  x0, x11
    mov  w1, #1
    b    9f
8:  mov  w1, #0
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
    mov  x9, #ST_COW_GEN64
    ldr  x1, [x19, x9]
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

// The state of the machine as JSON at x0, w1 = 1: with the catalog of files, 2: in short, else 0 -> x0 = its end
format_status_json:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  w23, w1

    addr x1, str_st_p1          // {"os":"Adamant-OS","version":"...","stability":"..."
    mov  x0, x22
    bl   buf_puts
    tbnz w23, #1, 20f
    addr x1, str_st_p1b         // ,"server":..., ,"instance_id":"
    bl   buf_puts
    mov  x22, x0
    ldr  w0, [x19, #ST_CALLER_ROOT]     // instance_id names the cloud account's machine: the owner only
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
    bl   buf_put_storage
    addr x1, str_st_streason    // ","storage_reason":
    bl   buf_puts
    ldr  w1, [x19, #ST_STORAGE_REASON]
    bl   buf_put_u64
    addr x1, str_st_floor       // ,"rollback_floor_pending":
    bl   buf_puts
    ldr  w9, [x19, #ST_FLOOR_PENDING]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #0
    csel x1, x1, x10, ne
    bl   buf_puts
    addr x1, str_st_p4          // ,"active_ring":
    bl   buf_puts
    ldr  w1, [x19, #ST_NVME_ACTIVE_RING]
    bl   buf_put_u64
    addr x1, str_st_p5          // ,"generation":
    bl   buf_puts
    mov  x9, #ST_COW_GEN64
    ldr  x1, [x19, x9]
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
    addr x1, str_st_handlers    // ,"service_handlers":["
    bl   buf_puts
    mov  x22, x0
    mov  w24, #1
6:  sub  sp, sp, #32            // module_sha256 of each handler_op, computed from the code that would run
    mov  w0, w24
    mov  x1, sp
    bl   svc_handler_digest
    lsl  w2, w0, #5             // 32, or 0: no handler code, nothing to deploy
    mov  x0, x22
    mov  x1, sp
    bl   buf_put_hex_bytes
    add  sp, sp, #32
    cmp  w24, #7
    b.hs 7f
    addr x1, str_quote_comma_quote
    bl   buf_puts
    mov  x22, x0
    add  w24, w24, #1
    b    6b
7:  addr x1, str_quote_rbrack
    bl   buf_puts
    mov  x22, x0
    b    71f

20: // in short: what an agent needs to go on working, not how the machine started
    bl   buf_put_storage
    mov  w9, #'"'
    strb w9, [x0], #1
    addr x1, str_st_p5          // ,"generation":
    bl   buf_puts
    mov  x9, #ST_COW_GEN64
    ldr  x1, [x19, x9]
    bl   buf_put_u64
    addr x1, str_st_p6          // ","files":
    add  x1, x1, #1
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
    addr x1, str_st_audc        // ,"audit_entries":
    bl   buf_puts
    ldr  w1, [x19, #ST_AUDIT_COUNT]
    bl   buf_put_u64
    addr x1, str_st_p7          // ","staged_dirty":
    add  x1, x1, #1
    bl   buf_puts
    ubfx x1, x21, #56, #1
    bl   buf_put_bool
    mov  x22, x0

71: ldr  w9, [x19, #SVP_CLASS]
    cbz  w9, 8f
    mov  x0, x22
    bl   format_you
    mov  x22, x0
8:  tbz  w23, #0, 5f
    addr x1, str_st_cat_open    // ,"catalog":[
    mov  x0, x22
    bl   buf_puts
    live_bank x1
    bl   format_catalog
    mov  w9, #']'
    strb w9, [x0], #1
    mov  x22, x0
5:  mov  w9, #'}'
    strb w9, [x22], #1
    mov  x0, x22
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// ,"durable":<is the committed generation on a disk?>,"storage":"<where it is> at x0, without the last quote
buf_put_storage:
    stp  x29, x30, [sp, #-16]!
    addr x1, str_st_durable
    bl   buf_puts
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cmp  w9, #1
    cset w1, eq
    bl   buf_put_bool
    addr x1, str_st_storage
    bl   buf_puts
    ldr  w9, [x19, #ST_STORAGE_MODE]
    addr x1, str_stm_memory
    addr x10, str_stm_disk
    cmp  w9, #1
    csel x1, x10, x1, eq
    addr x10, str_stm_rejected
    csel x1, x10, x1, hi
    ldp  x29, x30, [sp], #16
    b    buf_puts

// How much of the record text x1 (w2 bytes) may the caller read? The name after " /web" or " /kv" belongs to that tree.
// w2 = bytes. Clobbers w9-w12.
audit_text_shown:
    ldr  x9, [x19, #ST_CALLER_META]
    ubfx x9, x9, #24, #8
    mov  w10, #0
1:  add  w11, w10, #2
    cmp  w11, w2
    b.hs 9f
    ldrb w11, [x1, w10, uxtw]
    add  w10, w10, #1
    cmp  w11, #' '
    b.ne 1b
    ldrb w11, [x1, w10, uxtw]
    cmp  w11, #'/'
    b.ne 1b
    add  w11, w10, #1
    ldrb w11, [x1, w11, uxtw]
    lsr  w12, w9, #1            // /kv
    cmp  w11, #'w'
    csel w12, w9, w12, eq       // /web
    tbnz w12, #0, 9f
    sub  w2, w10, #1
9:  ret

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
    addr x1, str_aud_supp       // ","denials_not_recorded":
    bl   buf_puts
    ldr  w1, [x19, #SVP_SUPPRESSED]
    bl   buf_put_u64
    addr x1, str_aud_arr        // ,"entries":[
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
    addr x1, str_aud_e5         // ,"principal":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  x1, [x10, #0x70]       // 0 nobody, 1 owner, 2 bootstrap token, from 16 the id of a seal
    bl   buf_put_u64
    addr x1, str_aud_e6         // ,"request":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  x1, [x10, #0x78]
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
    bl   audit_text_shown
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
    stp  x29, x30, [sp, #-64]!
    str  x22, [sp, #16]
    mov  x22, x0

    addr x1, str_fac_pub1       // {"ok":true,"enclave":"factotum","private_key_exportable":false,"cap_epoch":
    mov  x0, x22
    bl   buf_puts
    ldr  x1, [x19, #ST_CAP_EPOCH64]
    bl   buf_put_u64
    addr x1, str_fac_pub2       // ,"ed25519_pub":" (the attestation key; it signs nothing in TLS)
    bl   buf_puts
    mov  x1, #ST_ATT_PUB
    add  x1, x19, x1
    mov  w2, #32
    bl   buf_put_hex_bytes
    addr x1, str_fac_pub3       // ","tls_spki_sha256":"
    bl   buf_puts
    mov  x22, x0
    add  x0, sp, #32
    bl   crypto_spki_sha256
    mov  x0, x22
    add  x1, sp, #32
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
    ldp  x29, x30, [sp], #64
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
    addr x1, str_srv_p6         // ,"flags":
    bl   buf_puts
    ldr  x10, [sp]
    ldr  w1, [x10, #SVC_FLAGS]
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

// Format ACID KV prefix/table scan JSON at x0 (x1 = prefix_ptr, w2 = prefix_len, x3 = volume) -> returns updated x0
format_kv_scan_json:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0                // out_ptr
    mov  x26, x1                // prefix_ptr
    mov  w27, w2                // prefix_len
    mov  x24, x3

    addr x1, str_kvs_open       // {"ok":true,"tuples":[
    mov  x0, x22
    bl   buf_puts
    mov  x22, x0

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
2:  str  x10, [sp, #-16]!
    mov  w0, #2
    add  x1, x10, #0x20
    ldr  w2, [x10, #0x10]
    bl   limit_covers
    ldr  x10, [sp], #16
    cbz  w0, 4f
    cbz  w23, 3f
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
    mov  w9, #'"'
    strb w9, [x0], #1
    ldr  x1, [sp]
    mov  x2, x24
    bl   buf_put_author
    mov  w9, #'}'
    strb w9, [x0], #1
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

// ---------------------------------------------------------------------------------------------------------------------
// Operations shared by MCP, REST and ACP. Each returns w0 = HTTP status and, unless it succeeded, x1 = the JSON text that
// says why. x-registers that carry the name of an event point to NUL-terminated text for the audit log.
// ---------------------------------------------------------------------------------------------------------------------

// Audit record for the current caller: x0 = event name, w2 = status
audit_event:
    mov  w1, #0
1:  ldrb w9, [x0, w1, uxtw]
    cbz  w9, 2f
    add  w1, w1, #1
    b    1b
2:  b    audit_record_event

// x1 = text for the last refusal of authz_op; w0 is kept.
authz_err_text:
    ldr  w9, [x19, #SVP_REASON]
    addr x10, tbl_authz_err
    ldrsw x9, [x10, x9, lsl #2]
    add  x1, x10, x9
    ret

// The same with what it was about: x1 = path of a file or name of a key, w3 = its length, w4 = 1 a file, 2 a key.
// The record says "<event> /web/index.html" or "<event> /kv/orders/7". format_audit_logs_json leaves the name out for a
// reader who does not have the tree.
audit_event_on:
    stp  x29, x30, [sp, #-128]!
    stp  x1, x3, [sp, #16]
    stp  w2, w4, [sp, #32]
    mov  x1, x0
    add  x0, sp, #40
    bl   buf_puts
    ldr  w9, [sp, #36]
    addr x1, str_aud_web
    addr x10, str_aud_key
    cmp  w9, #2
    csel x1, x10, x1, eq
    bl   buf_puts
    ldp  x1, x2, [sp, #16]
    add  x9, sp, #(40 + COW_AUDIT_MSG_MAX)
    sub  x9, x9, x0             // room
    cmp  x2, x9
    b.ls 2f
    sub  x2, x9, #3
1:  cbz  x2, 2f                 // cut between two characters, and say so
    ldrb w10, [x1, x2]
    and  w10, w10, #0xc0
    cmp  w10, #0x80
    b.ne 11f
    sub  x2, x2, #1
    b    1b
11: bl   buf_putn
    addr x1, str_aud_cut
    bl   buf_puts
    b    3f
2:  bl   buf_putn
3:  add  x9, sp, #40
    sub  w1, w0, w9
    mov  x0, x9
    ldr  w2, [sp, #32]
    bl   audit_record_event
    ldp  x29, x30, [sp], #128
    ret

// Commit as an operation of its own: the drafts of principal x1, and what is uncommitted besides files. x0 = event. The
// record is written first, so that it is part of the generation it announces; a commit that fails is followed by a second
// record with what really happened.
op_commit:
    stp  x29, x30, [sp, #-32]!
    stp  x0, x1, [sp, #16]
    mov  w2, #200
    bl   audit_event
    ldp  x1, x0, [sp, #16]
    ldp  x29, x30, [sp], #32
    b    op_publish

// The `commit` flag of an operation that has just changed something: w0 = flag, x1 = event of the operation. It is the act
// of adamant_commit for the caller. w0 = 200 when it was not asked for or is durable now, else as op_publish.
op_commit_flag:
    cbz  w0, 7f
    ldr  x0, [x19, #ST_CALLER_ID]

// Commit with the drafts of principal x0, x1 = event. w0 = 200, or 409, 503, 507 with x1 = JSON text: then nothing is
// committed and the drafts are still there.
op_publish:
    stp  x29, x30, [sp, #-32]!
    str  x1, [sp, #16]
    bl   draft_publish
    cmp  w0, #200
    b.eq 9f
    cbz  w0, 8f
    str  w0, [sp, #24]
    mov  w2, w0
    ldr  x0, [sp, #16]
    str  x1, [sp, #16]
    bl   audit_event
    ldr  w0, [sp, #24]
    ldr  x1, [sp, #16]
    b    9f
8:  ldr  x0, [sp, #16]
    bl   commit_failed
9:  ldp  x29, x30, [sp], #32
    ret
7:  mov  w0, #200
    mov  x1, #0
    ret

// Status and text for a commit that failed, recorded under the event x0.
commit_failed:
    stp  x29, x30, [sp, #-32]!
    ldr  w9, [x19, #ST_STORAGE_MODE]
    cmp  w9, #2
    mov  w2, #507
    mov  w10, #503
    csel w2, w10, w2, eq
    str  w2, [sp, #16]
    bl   audit_event
    ldr  w0, [sp, #16]
    addr x1, str_err_commit
    addr x10, str_err_storage
    cmp  w0, #503
    csel x1, x10, x1, eq
    ldp  x29, x30, [sp], #32
    ret

// The optional argument "if_etag" of the request x26, w27: w1 = 0 absent, 1 present (x0 = value), 2 not 16 digits as shown
arg_if_etag:
    stp  x29, x30, [sp, #-48]!
    add  x4, sp, #16
    mov  w5, #17
    arg  json_member_str, str_jkey_ifetag, 9
    cmp  w1, #1
    b.ne 9f
    mov  w1, #2
    cmp  w0, #16
    b.ne 9f
    add  x0, sp, #16
    mov  w1, #16
    bl   parse_hex
    cmp  w1, #1
    mov  w9, #2
    csel w1, w1, w9, eq
9:  ldp  x29, x30, [sp], #48
    ret

// The body x26 (w27 bytes) of a REST request against the arguments of tool w2: x0 = 0, or the end of the refusal at
// x24 + 0x40000. A commit or rollback (tools 11 and 12) may come without a body.
body_refused:
    stp  x29, x30, [sp, #-32]!
    str  w2, [sp, #16]
    sub  w9, w2, #11
    cmp  w9, #1
    ccmp w27, #0, #0, ls
    b.eq 7f
    mov  x0, x26
    mov  w1, w27
    bl   json_check
    cbz  w0, 8f
    mov  x0, x26
    mov  w1, w27
    ldr  w2, [sp, #16]
    add  x3, x24, #0x40000
    bl   args_refused
    b    9f
7:  mov  x0, #0
    b    9f
8:  add  x0, x24, #0x40000
    addr x1, str_err_bad_args
    bl   buf_puts
9:  ldp  x29, x30, [sp], #32
    ret

// The optional argument "source": w0 = 0 the live files (the default), 1 staged ones, 2 neither
arg_source:
    stp  x29, x30, [sp, #-48]!
    add  x4, sp, #16
    mov  w5, #24
    arg  json_member_str, str_jkey_source, 8
    mov  w0, #0
    cbz  w1, 9f
    add  x0, sp, #16
    addr x1, str_val_live
    bl   str_eq
    mov  w9, w0
    mov  w0, #0
    cbnz w9, 9f
    add  x0, sp, #16
    addr x1, str_val_staged
    bl   str_eq
    cmp  w0, #0
    mov  w0, #1
    cinc w0, w0, eq
9:  ldp  x29, x30, [sp], #48
    ret

// The optional argument "principal" of commit and rollback: whose drafts. x0 = principal (the caller when it is absent),
// w1 = 1; or w1 = 0: refused by the matrix with status w0, 2: not a number
arg_principal:
    stp  x29, x30, [sp, #-32]!
    arg  json_member_uint, str_jkey_principal, 11
    cmp  w1, #2
    b.eq 9f
    ldr  x9, [x19, #ST_CALLER_ID]
    cmp  w1, #0
    csel x0, x9, x0, eq
    mov  w1, #1
    cmp  x0, x9
    b.eq 9f
    str  x0, [sp, #16]
    mov  w0, #55
    bl   authz_op
    cmp  w0, #200
    cset w1, eq
    ldr  x9, [sp, #16]
    csel x0, x9, x0, eq
9:  ldp  x29, x30, [sp], #32
    ret

// {"ok":true,"rolled_back":true,"dropped":<w1>} at x0
format_rollback_json:
    stp  x29, x30, [sp, #-32]!
    str  w1, [sp, #16]
    addr x1, str_rollback_ok
    bl   buf_puts
    ldr  w1, [sp, #16]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    ldp  x29, x30, [sp], #32
    ret

// ,"you":{...},"drafts_of_others":n for a caller with a credential. x0 = buffer -> x0 = its end
format_you:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    addr x1, str_you_open       // ,"you":{"principal":
    bl   buf_puts
    ldr  x1, [x19, #ST_CALLER_ID]
    bl   buf_put_u64
    addr x1, str_you_cred       // ,"credential":"
    bl   buf_puts
    ldr  w9, [x19, #SVP_CLASS]
    addr x1, str_you_owner
    addr x10, str_you_seal
    cmp  w9, #2
    csel x1, x10, x1, eq
    addr x10, str_you_boot
    csel x1, x10, x1, hi
    bl   buf_puts
    addr x1, str_you_rights     // ","rights":
    bl   buf_puts
    ldr  x22, [x19, #ST_CALLER_META]
    and  x1, x22, #511
    bl   buf_put_u64
    addr x1, str_you_names      // ,"may":[
    bl   buf_puts
    and  w1, w22, #511
    addr x2, tbl_right_names
    addr x3, str_ls_nothing
    bl   format_mask
    addr x1, str_you_mask       // ],"ns_mask":
    bl   buf_puts
    ubfx x1, x22, #24, #8
    bl   buf_put_u64
    addr x1, str_you_trees      // ,"trees":[
    bl   buf_puts
    ubfx w1, w22, #24, #8
    addr x2, tbl_trees
    addr x3, str_ls_nothing
    bl   format_mask
    mov  w9, #']'
    strb w9, [x0], #1
    ldr  w9, [x19, #SVP_LIMIT_LEN]
    cbz  w9, 1f
    addr x1, str_you_path       // ,"path":"
    bl   buf_puts
    mov  x1, #SVP_LIMIT
    add  x1, x19, x1
    ldr  w2, [x19, #SVP_LIMIT_LEN]
    bl   buf_putn
    mov  w9, #'"'
    strb w9, [x0], #1
1:  addr x1, str_fac_mnt6       // ,"expires_uptime_s":
    bl   buf_puts
    ldr  w1, [x19, #SVP_CALLER_EXP]
    bl   buf_put_u64
    addr x1, str_you_uptime     // ,"uptime_s":
    bl   buf_puts
    mov  x22, x0
    bl   uptime_s
    mov  x1, x0
    mov  x0, x22
    bl   buf_put_u64
    addr x1, str_you_drafts     // ,"drafts":
    bl   buf_puts
    mov  x22, x0
    ldr  x0, [x19, #ST_CALLER_ID]
    bl   drafts_of_others
    mov  w23, w0
    bl   dirty_refresh
    sub  w1, w0, w23
    mov  x0, x22
    bl   buf_put_u64
    addr x1, str_you_others     // },"drafts_of_others":
    bl   buf_puts
    mov  w1, w23
    bl   buf_put_u64
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Names of the bits of w1 as JSON strings with commas. x2 = table: length, text; 0 ends it. x3 = text before each name.
// x0 = buffer -> x0 = its end
format_mask:
    mov  w12, #0
1:  ldrb w10, [x2], #1
    cbz  w10, 9f
    mov  x11, x2
    add  x2, x2, w10, uxtw
    tst  w1, #1
    lsr  w1, w1, #1
    b.eq 1b
    cbz  w12, 2f
    mov  w9, #','
    strb w9, [x0], #1
2:  mov  w12, #1
    mov  w9, #'"'
    strb w9, [x0], #1
    mov  x13, x3
21: ldrb w9, [x13], #1
    cbz  w9, 3f
    strb w9, [x0], #1
    b    21b
3:  ldrb w9, [x11], #1
    strb w9, [x0], #1
    subs w10, w10, #1
    b.ne 3b
    mov  w9, #'"'
    strb w9, [x0], #1
    b    1b
9:  ret

.pushsection .rodata.boot,"a"
.balign 8
tbl_right_names:
    .byte 4
    .ascii "READ"
    .byte 5
    .ascii "WRITE"
    .byte 4
    .ascii "EXEC"
    .byte 6
    .ascii "COMMIT"
    .byte 4
    .ascii "BIND"
    .byte 7
    .ascii "CONNECT"
    .byte 5
    .ascii "ADMIN"
    .byte 7
    .ascii "UPGRADE"
    .byte 4
    .ascii "SIGN"
    .byte 0
.popsection
.balign 4

// Draft a file: x0 = path, w1 = length, x2 = bytes, w3 = length, x4 = event, w5 = 1: x6 is the ETag that the caller knows.
// w0 = 200/201 with x1 = ETag, else 400/404/409/413/507 with x1 = JSON text.
op_put_file:
    stp  x29, x30, [sp, #-80]!
    stp  x0, x1, [sp, #16]
    stp  x2, x3, [sp, #32]
    str  x4, [sp, #48]
    str  w5, [sp, #56]
    str  x6, [sp, #64]
    mov  x1, x0
    ldr  w2, [sp, #24]
    mov  w0, #1
    bl   limit_covers
    mov  x9, x0
    mov  w0, #404
    cbz  x9, 2f
    ldr  w9, [sp, #56]
    cbz  w9, 1f
    ldp  x0, x1, [sp, #16]
    ldr  x2, [sp, #64]
    bl   draft_if_etag
    cbz  w0, 3f
    cmp  w0, #2
    cset w9, eq
    str  w9, [sp, #56]          // the new draft is based on the live file that the caller has seen
1:  ldp  x0, x1, [sp, #16]
    ldp  x2, x3, [sp, #32]
    mov  w4, #0
    ldr  w5, [sp, #56]
    bl   draft_store
    b    2f
3:  mov  w0, #412
2:  bl   op_file_done
    ldp  x29, x30, [sp], #80
    ret

// The end of op_put_file and op_delete_file, on their frame: w0 = status, x1 = ETag. Records it and finds the text.
op_file_done:
    stp  x29, x30, [sp, #-32]!
    stp  x0, x1, [sp, #16]
    mov  w2, w0
    cmp  w0, #412               // the caller did not know this version
    mov  w9, #409
    csel w2, w9, w2, eq
    ldr  x0, [sp, #(32 + 48)]
    ldp  x1, x3, [sp, #(32 + 16)]
    mov  w4, #1
    bl   audit_event_on
    ldp  x0, x1, [sp, #16]
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.eq 9f
    addr x1, str_err_not_found
    cmp  w0, #404
    b.eq 9f
    addr x1, str_err_etag
    cmp  w0, #412
    b.ne 1f
    mov  w0, #409
    b    9f
1:  bl   store_err_text
9:  ldp  x29, x30, [sp], #32
    ret

// x1 = text for a refusal of draft_store or kv_put_tx; w0 = its status, kept.
store_err_text:
    addr x1, str_err_bad_put
    addr x10, str_err_quota
    cmp  w0, #507
    csel x1, x10, x1, eq
    addr x10, str_err_cas_409
    cmp  w0, #409
    csel x1, x10, x1, eq
    addr x10, str_err_http_413
    cmp  w0, #413
    csel x1, x10, x1, eq
    ret

// Draft the removal of a file: x0 = path, w1 = length, x2 = event, w3 = 1: x4 is the ETag that the caller knows.
// w0 = 200, else 404/409/507 with x1 = JSON text
op_delete_file:
    stp  x29, x30, [sp, #-64]!
    stp  x0, x1, [sp, #16]
    str  x4, [sp, #32]
    str  x2, [sp, #48]
    str  w3, [sp, #56]
    mov  x1, x0
    ldr  w2, [sp, #24]
    mov  w0, #1
    bl   limit_covers
    mov  x9, x0
    mov  w0, #404
    cbz  x9, 2f
    ldp  x0, x1, [sp, #16]
    bl   draft_view
    mov  x9, x0
    mov  w0, #404
    cbz  x9, 2f
    ldr  w9, [sp, #56]
    cbz  w9, 1f
    ldp  x0, x1, [sp, #16]
    ldr  x2, [sp, #32]
    bl   draft_if_etag
    cbz  w0, 3f
    cmp  w0, #2
    cset w9, eq
    str  w9, [sp, #56]
1:  ldp  x0, x1, [sp, #16]
    mov  x2, #0
    mov  w3, #0
    mov  w4, #1
    ldr  w5, [sp, #56]
    bl   draft_store
    b    2f
3:  mov  w0, #412
2:  bl   op_file_done
    ldp  x29, x30, [sp], #64
    ret

// Drop drafts of principal x1: of the file x2 (w3 bytes), or all of them when x2 = 0. x0 = event. w0 = how many.
// Keys, services and settings are in force at once; what they still have to commit stays marked.
op_rollback:
    stp  x29, x30, [sp, #-48]!
    str  x0, [sp, #16]
    stp  x2, x3, [sp, #24]
    mov  x0, x1
    mov  x1, x2
    mov  w2, w3
    bl   draft_drop
    str  w0, [sp, #40]
    ldr  x0, [sp, #16]
    ldp  x1, x3, [sp, #24]
    mov  w2, #200
    cbz  x1, 1f
    mov  w4, #1
    bl   audit_event_on
    b    2f
1:  bl   audit_event
2:  ldr  w0, [sp, #40]
    ldp  x29, x30, [sp], #48
    ret

// Write a key: x0-w5 as kv_put_tx, x6 = event. w0 = 200/201 with w1 = version, else 400/404/409/507 with x1 = JSON text.
op_kv_put:
    stp  x29, x30, [sp, #-80]!
    stp  x0, x1, [sp, #16]
    stp  x2, x3, [sp, #32]
    stp  x4, x5, [sp, #48]
    str  x6, [sp, #64]
    mov  x1, x0
    ldr  w2, [sp, #24]
    mov  w0, #2
    bl   limit_covers
    mov  x9, x0
    mov  w0, #404
    cbz  x9, 1f
    ldp  x0, x1, [sp, #16]
    ldp  x2, x3, [sp, #32]
    ldp  x4, x5, [sp, #48]
    bl   kv_put_tx
1:  stp  x0, x1, [sp, #32]
    mov  w2, w0
    ldr  x0, [sp, #64]
    ldp  x1, x3, [sp, #16]
    mov  w4, #2
    bl   audit_event_on
    ldp  x0, x1, [sp, #32]
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 2f
    mov  w0, #2                 // /kv
    bl   svc_note_change
    ldp  x0, x1, [sp, #32]
    b    9f
2:  cmp  w0, #404
    b.ne 3f
    addr x1, str_err_not_found
    b    9f
3:  bl   store_err_text
9:  ldp  x29, x30, [sp], #80
    ret

// Power: x0 = JSON object {"action": "reboot" | "shutdown" | "ab_upgrade", "commit": bool, default true}, w1 = bytes.
// The caller has passed row 20. The machine goes down only after the commit it was asked for has succeeded.
op_power:
    sub  sp, sp, #80
    stp  x29, x30, [sp, #0]
    stp  x26, x27, [sp, #16]
    mov  x26, x0
    mov  w27, w1
    bl   json_has_assertion     // sig_valid and its like
    addr x1, str_err_assertion
    cbnz w0, 81f
    add  x4, sp, #48
    mov  w5, #24
    arg  json_member_str, str_jkey_action, 8
    cmp  w1, #1
    b.ne 80f
    add  x0, sp, #48
    addr x1, str_act_ab_upg
    bl   str_eq
    cbnz w0, 50f
    add  x0, sp, #48
    addr x1, str_act_shutdown
    bl   str_eq
    mov  w9, #2                 // PSCI SYSTEM_OFF
    str  w9, [sp, #32]
    cbnz w0, 1f
    add  x0, sp, #48
    addr x1, str_act_reboot
    bl   str_eq
    cbz  w0, 80f
    mov  w9, #3                 // PSCI SYSTEM_RESET
    str  w9, [sp, #32]
1:  arg  json_member_bool, str_jkey_commit, 8
    cmp  w1, #2
    b.eq 80f
    cmp  w1, #0
    csinc w0, w0, wzr, ne       // absent: commit
    str  w0, [sp, #36]
    arg  json_member_bool, str_jkey_discard, 16
    cmp  w1, #2
    b.eq 80f
    cmp  w1, #0
    csel w0, wzr, w0, eq
    str  w0, [sp, #32 + 40]
    ldr  w0, [sp, #36]
    cbnz w0, 3f
    ldr  w9, [x19, #SVP_DIRTY]  // without a commit the restart drops what is uncommitted, so it needs the same rights
    tst  w9, #0xff
    b.eq 4f
3:  mov  w0, #32
    bl   authz_op
    cmp  w0, #200
    b.eq 4f
    bl   authz_err_text
    b    99f
4:  ldr  x0, [x19, #ST_CALLER_ID]   // the restart drops the drafts of others: only when that is asked for, by somebody who may
    bl   drafts_of_others
    cbz  w0, 2f
    ldr  w9, [sp, #32 + 40]
    addr x1, str_err_drafts
    cbz  w9, 82f
    mov  w0, #55
    bl   authz_op
    cmp  w0, #200
    b.eq 2f
    bl   authz_err_text
    b    99f
2:  addr x0, str_aud_power
    mov  w2, #200
    bl   audit_event
    ldr  w0, [sp, #36]
    addr x1, str_aud_power
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 99f
    ldr  w9, [sp, #32]
    str  w9, [x19, #ST_PENDING_POWER_OP]
    addr x1, str_pwr_ok
    b    99f
50: addr x0, str_aud_mcp_ab     // nothing on this machine can check another image, so none is accepted
    mov  w2, #501
    bl   audit_event
    mov  w0, #501
    addr x1, str_err_ab
    b    99f
80: addr x1, str_err_bad_args
81: mov  w0, #400
    b    83f
82: mov  w0, #409
83: str  x1, [sp, #40]          // refused: nothing was scheduled, recorded with the status
    str  w0, [sp, #36]
    mov  w2, w0
    addr x0, str_aud_power
    bl   audit_event
    ldr  x1, [sp, #40]
    ldr  w0, [sp, #36]
99: ldp  x26, x27, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #80
    ret

// Row of the authorization matrix for a configuration request: 37 when it replaces the owner token, or when it comes from
// the bootstrap token, which may do nothing else; 10 otherwise. x0 = JSON object, w1 = bytes -> w0
config_row:
    stp  x29, x30, [sp, #-16]!
    addr x2, str_jkey_rot
    mov  w3, #14
    bl   find_json_key
    cbnz x0, 1f
    mov  w0, #10
    ldr  w9, [x19, #SVP_CLASS]
    cmp  w9, #3
    b.ne 9f
1:  mov  w0, #37
9:  ldp  x29, x30, [sp], #16
    ret

// Apply a configuration object. x0 = JSON object, w1 = bytes, w2 = its config_row, already passed by the caller, x3 = event.
// Members: csp_strict, cache_mode, firewall_enabled, acme_token + acme_key_auth, commit; or, alone, rotate_token +
// rotate_token_confirm. Everything is parsed and checked before anything is applied. w0 = 200, 4xx, or 503/507.
// Frame: [64] event [72] row [76] members given [80] their values [84] commit [88] ACME token length [92] key length
//        [96..191] token [192..287] token again [288..319] its verifier [320..447] ACME token [448..703] ACME key
op_config:
    sub  sp, sp, #704
    stp  x29, x30, [sp, #0]
    stp  x26, x27, [sp, #16]
    mov  x26, x0
    mov  w27, w1
    str  x3, [sp, #64]
    str  w2, [sp, #72]
    stp  wzr, wzr, [sp, #76]
    stp  wzr, wzr, [sp, #84]
    str  wzr, [sp, #92]
    arg  json_member_bool, str_jkey_commit, 8
    cmp  w1, #2
    b.eq 80f
    cmp  w1, #0
    csel w0, wzr, w0, eq
    str  w0, [sp, #84]
    ldr  w9, [sp, #72]
    cmp  w9, #37
    b.eq 30f                    // a new owner token is always committed
    cbz  w0, 1f
    mov  w0, #32
    bl   authz_op
    cmp  w0, #200
    b.ne 85f
1:  arg  json_member_bool, str_jkey_csp, 12
    cmp  w1, #2
    b.eq 80f
    cbz  w1, 1f
    mov  w9, #1
    stp  w9, w0, [sp, #76]
1:  arg  json_member_uint, str_jkey_cache, 12
    cmp  w1, #2
    b.eq 80f
    cbz  w1, 2f
    cmp  x0, #3
    b.hi 81f
    ldp  w9, w10, [sp, #76]
    orr  w9, w9, #2
    orr  w10, w10, w0, lsl #1
    stp  w9, w10, [sp, #76]
2:  arg  json_member_bool, str_jkey_fw_en, 18
    cmp  w1, #2
    b.eq 80f
    cbz  w1, 3f
    ldp  w9, w10, [sp, #76]
    orr  w9, w9, #8
    orr  w10, w10, w0, lsl #3
    stp  w9, w10, [sp, #76]
    mov  w0, #38                // the firewall belongs to /net
    bl   authz_op
    cmp  w0, #200
    b.ne 85f

3:  // The answer to an ACME http-01 challenge: both members or neither
    add  x4, sp, #320
    mov  w5, #120
    arg  json_member_str, str_jkey_acme_tok, 12
    cmp  w1, #2
    b.eq 81f
    stp  w0, w1, [sp, #88]
    add  x4, sp, #448
    mov  w5, #250
    arg  json_member_str, str_jkey_acme_val, 15
    cmp  w1, #2
    b.eq 81f
    ldr  w9, [sp, #92]
    cmp  w1, w9
    b.ne 81f                    // only one of the two
    str  w0, [sp, #92]
    ldr  w9, [sp, #88]
    cbnz w1, 4f
    str  wzr, [sp, #88]
    b    5f
4:  orr  w10, w9, w0            // both empty: the answer is taken back
    cbz  w10, 41f
    cbz  w9, 81f
    cbz  w0, 81f
41:
    // ---- everything was accepted ----
    mov  x9, #ST_ACME_TOK_STR
    add  x0, x19, x9
    add  x1, sp, #320
    ldr  w2, [sp, #88]
    add  w2, w2, #1             // with the NUL
    bl   mem_copy_bytes
    mov  x9, #ST_ACME_VAL_STR
    add  x0, x19, x9
    add  x1, sp, #448
    ldr  w2, [sp, #92]
    add  w2, w2, #1
    bl   mem_copy_bytes
    ldp  w10, w11, [sp, #88]
    mov  x9, #ST_ACME_TOK_LEN
    str  w10, [x19, x9]
    mov  x9, #ST_ACME_VAL_LEN
    str  w11, [x19, x9]
5:  ldp  w1, w2, [sp, #76]
    cbz  w1, 6f
    mov  x0, x21
    invoke sys_apply_config
    mov  x21, x0
    mov  w0, #(1 << 7)          // /sys
    bl   svc_note_change
    ldr  w9, [sp, #76]
    tbz  w9, #3, 6f
    mov  w0, #(1 << 4)          // /net
    bl   svc_note_change
6:  ldr  x0, [sp, #64]
    mov  w2, #200
    bl   audit_event
    ldr  w0, [sp, #84]
    ldr  x1, [sp, #64]
    bl   op_commit_flag
    b    99f

30: // A new owner token, given twice. Until the commit has succeeded the old credential stays the valid one.
    str  wzr, [sp, #80]         // members known here
    addr x9, tbl_rotation
    str  x9, [sp, #48]
33: ldr  x2, [sp, #48]
    ldrb w3, [x2], #1
    cbz  w3, 34f
    add  x9, x2, w3, uxtw
    str  x9, [sp, #48]
    mov  x0, x26
    mov  w1, w27
    bl   find_json_key
    ldr  w9, [sp, #80]
    cmp  x0, #0
    cinc w9, w9, ne
    str  w9, [sp, #80]
    b    33b
34: mov  x0, x26
    mov  w1, w27
    bl   json_count_members
    ldr  w9, [sp, #80]
    cmp  w0, w9
    b.ne 36f                    // something else was asked for as well
    add  x4, sp, #96
    mov  w5, #95
    arg  json_member_str, str_jkey_rot, 14
    cmp  w1, #1
    b.ne 81f
    str  w0, [sp, #76]
    add  x4, sp, #192
    mov  w5, #95
    arg  json_member_str, str_jkey_rot2, 22
    cmp  w1, #1
    b.ne 81f
    ldr  w9, [sp, #76]
    cmp  w0, w9
    b.ne 81f
    mov  w10, #0                // equal?
    mov  w11, #0
    add  x12, sp, #96
    add  x13, sp, #192
31: cmp  w10, w9
    b.hs 32f
    ldrb w14, [x12, w10, uxtw]
    ldrb w15, [x13, w10, uxtw]
    eor  w14, w14, w15
    orr  w11, w11, w14
    add  w10, w10, #1
    b    31b
32: cbnz w11, 81f
    add  x0, sp, #96
    mov  w1, w9
    bl   owner_token_ok
    cbz  x0, 81f
    add  x0, sp, #96            // the same token again would only look like a rotation
    ldr  w1, [sp, #76]
    add  x2, sp, #288
    bl   root_verifier
    add  x0, sp, #288
    mov  x1, #ST_ROOT_VERIFIER
    add  x1, x19, x1
    bl   crypto_eq32
    cbnz x0, 81f
    ldr  x0, [sp, #64]
    mov  w2, #200
    bl   audit_event
    add  x0, sp, #96
    ldr  w1, [sp, #76]
    bl   owner_token_install
    cbnz x0, 7f
    ldr  x0, [sp, #64]
    bl   commit_failed
    addr x1, str_err_rotate
    b    99f
7:  mov  w0, #200
    b    99f
36: ldr  w9, [x19, #SVP_CLASS]
    cmp  w9, #3
    b.ne 81f
    mov  w0, #401
    addr x1, str_err_boot
    b    88f
80: mov  w0, #400
    addr x1, str_err_bad_args
    b    88f
81: mov  w0, #422
    addr x1, str_err_cfg
    b    88f
85: bl   authz_err_text
88: stp  x0, x1, [sp, #32]      // refused: nothing was applied, recorded with the status
    mov  w2, w0
    ldr  x0, [sp, #64]
    bl   audit_event
    ldp  x0, x1, [sp, #32]
99: stp  x0, x1, [sp, #32]
    add  x0, sp, #96            // no token stays behind in the dead frame
    mov  x1, #224
    bl   mem_zero_bytes
    ldp  x0, x1, [sp, #32]
    ldp  x26, x27, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #704
    ret

.pushsection .rodata.boot,"a"
.balign 8
tbl_rotation:                   // length, then text; 0 ends the table
    .byte 14
    .ascii "\"rotate_token\""
    .byte 22
    .ascii "\"rotate_token_confirm\""
    .byte 8
    .ascii "\"commit\""
    .byte 0
.popsection
.balign 4

// Row of the matrix for the "op" of adamant_factotum. x26, w27 = its arguments.
// w0 = 22 public keys (the default), 33 sign, 34 certificate request, 35 mint, 36 revoke, 1 export of a private key, 0 unknown
factotum_row:
    sub  sp, sp, #64
    stp  x29, x30, [sp, #0]
    add  x4, sp, #32
    mov  w5, #24
    arg  json_member_str, str_jkey_op, 4
    cmp  w1, #1
    mov  w0, #22
    b.lo 9f
    mov  w0, #0
    b.hi 9f
    addr x9, tbl_factotum_ops
1:  ldrb w0, [x9], #1
    cbz  w0, 9f
    str  w0, [sp, #24]
    str  x9, [sp, #16]
    add  x0, sp, #32
    mov  x1, x9
    bl   str_eq
    ldr  x9, [sp, #16]
2:  ldrb w10, [x9], #1
    cbnz w10, 2b
    cbz  w0, 1b
    ldr  w0, [sp, #24]
9:  ldp  x29, x30, [sp, #0]
    add  sp, sp, #64
    ret
.pushsection .rodata.boot,"a"
.balign 8
tbl_factotum_ops:               // row, name
    .byte 22
    .asciz "pubkeys"
    .byte 33
    .asciz "sign"
    .byte 34
    .asciz "sign_p256_csr"
    .byte 34
    .asciz "sign_p256"
    .byte 35
    .asciz "mint_cap"
    .byte 36
    .asciz "revoke_all"
    .byte 1
    .asciz "export_private_key"
    .byte 0
tbl_grants:                     // adamant_service_deploy: SVC_FLAGS bit, row of the matrix, length, name
    .byte SVC_F_PUBLIC, 53, 8
    .ascii "\"public\""
    .byte SVC_F_PLUMB, 54, 7
    .ascii "\"plumb\""
    .byte SVC_F_KV_READ, 15, 9
    .ascii "\"kv_read\""
    .byte SVC_F_KV_WRITE, 16, 10
    .ascii "\"kv_write\""
    .byte 0, 0, 0
.popsection
.balign 4

// The "module_sha256" of a request (arguments in x26, w27) into the 32 bytes at x2. w0 = 0 absent, 1 read, 2 malformed
module_arg:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    str  x2, [sp, #16]
    add  x4, sp, #32
    mov  w5, #64
    arg  json_member_str, str_jkey_module, 15
    cbz  w1, 8f
    cmp  w1, #1
    b.ne 7f
    cmp  w0, #64
    b.ne 7f
    add  x0, sp, #32
    mov  w1, #64
    ldr  x2, [sp, #16]
    bl   hex_decode_bytes
    cmp  x0, #32
    b.ne 7f
    mov  w0, #1
    b    9f
7:  mov  w0, #2
    b    9f
8:  mov  w0, #0
9:  ldp  x29, x30, [sp, #0]
    add  sp, sp, #112
    ret

// Tree named by the first part of a path: x0 = path, w1 = length -> w0 = 1..8 (ns_walk_decide), 0 = none
ns_tree:
    addr x9, tbl_trees
    mov  w10, #1
1:  ldrb w11, [x9], #1          // length, then text; 0 ends the table
    cbz  w11, 8f
    cmp  w1, w11
    b.lo 3f
    mov  w12, #0
2:  ldrb w13, [x0, w12, uxtw]
    ldrb w14, [x9, w12, uxtw]
    cmp  w13, w14
    b.ne 3f
    add  w12, w12, #1
    cmp  w12, w11
    b.lo 2b
    cmp  w1, w11                // the name has to end here
    b.eq 4f
    ldrb w13, [x0, w11, uxtw]
    cmp  w13, #'/'
    b.eq 4f
3:  add  x9, x9, w11, uxtw
    add  w10, w10, #1
    b    1b
4:  mov  w0, w10
    ret
8:  mov  w0, #0
    ret
.pushsection .rodata.boot,"a"
.balign 8
tbl_slots:
    .byte 1
    .ascii "0"
    .byte 1
    .ascii "1"
    .byte 1
    .ascii "2"
    .byte 1
    .ascii "3"
    .byte 1
    .ascii "4"
    .byte 1
    .ascii "5"
    .byte 1
    .ascii "6"
    .byte 1
    .ascii "7"
    .byte 0
tbl_walks:                      // what adamant_ns_walk shows, path; 0 ends the table
    .byte 1
    .asciz "/factotum"
    .byte 1
    .asciz "/factotum/"
    .byte 1
    .asciz "/factotum/pub"
    .byte 2
    .asciz "/srv"
    .byte 2
    .asciz "/srv/"
    .byte 5
    .asciz "/net"
    .byte 5
    .asciz "/net/"
    .byte 3
    .asciz "/net/status"
    .byte 6
    .asciz "/plumb"
    .byte 6
    .asciz "/plumb/"
    .byte 7
    .asciz "/sys"
    .byte 7
    .asciz "/sys/"
    .byte 3
    .asciz "/sys/status"
    .byte 4
    .asciz "/sys/audit"
    .byte 0
tbl_trees:
    .byte 4
    .ascii "/web"
    .byte 3
    .ascii "/kv"
    .byte 5
    .ascii "/dump"
    .byte 9
    .ascii "/factotum"
    .byte 4
    .ascii "/net"
    .byte 4
    .ascii "/srv"
    .byte 6
    .ascii "/plumb"
    .byte 4
    .ascii "/sys"
    .byte 0
.popsection
.balign 4

// Does a file of w0 bytes fit into one response, with room for the head? -> x0
file_fits:
    stp  x29, x30, [sp, #-16]!
    uxtw x0, w0
    mov  x1, #0x10000
    mov  x2, #HTTP_RESP_MAX
    invoke http_reply_fits
    ldp  x29, x30, [sp], #16
    ret

// {"ok":true,"found":true,"version":N,"value":"..."} at x0 for the record x1 of the volume x2 -> x0 = end. A live record that
// is not committed also says whose it is.
format_kv_value_json:
    stp  x29, x30, [sp, #-32]!
    stp  x1, x2, [sp, #16]
    addr x1, str_kv_get1
    bl   buf_puts
    ldr  x9, [sp, #16]
    ldr  w1, [x9, #0x04]
    bl   buf_put_u64
    addr x1, str_kv_get2
    bl   buf_puts
    ldp  x9, x10, [sp, #16]
    ldp  w11, w2, [x9, #0x08]
    mov  x12, #COW_DATA_OFF
    add  x10, x10, x12
    add  x1, x10, w11, uxtw
    bl   buf_put_json_escaped
    mov  w9, #'"'
    strb w9, [x0], #1
    ldp  x1, x2, [sp, #16]
    bl   buf_put_author
    mov  w9, #'}'
    strb w9, [x0], #1
    ldp  x29, x30, [sp], #32
    ret

// Query of a service call: x0 = text without '?', w1 = length. "param" takes up to 18 digits, "fault" 0 or 1, each at most
// once; other names are left alone. x0 = 1 with x1 = param, w2 = fault, w3 = members seen (1 param, 2 fault); x0 = 0 malformed
svc_query:
    add  x10, x0, w1, uxtw
    mov  x1, #0
    mov  w2, #0
    mov  w3, #0
1:  cmp  x0, x10
    b.hs 7f
    addr x11, str_q_param
    mov  w12, #1
    mov  x13, x0
2:  ldrb w14, [x11], #1
    cbz  w14, 4f
    cmp  x13, x10
    b.hs 3f
    ldrb w15, [x13], #1
    cmp  w14, w15
    b.eq 2b
3:  cmp  w12, #2
    b.eq 6f
    mov  w12, #2
    addr x11, str_q_fault
    mov  x13, x0
    b    2b
4:  tst  w3, w12
    b.ne 8f                     // twice
    orr  w3, w3, w12
    mov  x14, #0
    mov  w15, #0
    mov  x17, #10
5:  cmp  x13, x10
    b.hs 51f
    ldrb w16, [x13], #1
    cmp  w16, #'&'
    b.eq 51f
    sub  w16, w16, #'0'
    cmp  w16, #9
    b.hi 8f
    madd x14, x14, x17, x16
    add  w15, w15, #1
    cmp  w15, #18
    b.hi 8f
    b    5b
51: cbz  w15, 8f
    mov  x0, x13
    cmp  w12, #1
    b.ne 52f
    mov  x1, x14
    b    1b
52: cmp  x14, #1
    b.hi 8f
    mov  w2, w14
    b    1b
6:  cmp  x0, x10                // another name: skip it
    b.hs 7f
    ldrb w14, [x0], #1
    cmp  w14, #'&'
    b.ne 6b
    b    1b
7:  mov  x0, #1
    ret
8:  mov  x0, #0
    ret

// ---------------------------------------------------------------------------------------------------------------------
// ACP (`POST /_acp`): one binary frame in, one out, little-endian, no text. TLS only, like everything under /_acp.
//   request   +0x00 magic  +0x08 u32 opcode  +0x0C u32 flags  +0x10 seal word  +0x18 seal extension (serial << 32 | expiry)
//             +0x20 arg0   +0x28 arg1        +0x30 0          +0x38 payload length, then the payload
//             and, when the seal word is not 0, the 16-byte tag of the seal
//   response  +0x00 magic  +0x08 u32 status  +0x0C u32 payload length  +0x10 executive state  +0x18 result
//             +0x20 SHA-256 Merkle root of the live volume, then the payload
// ---------------------------------------------------------------------------------------------------------------------
// x0 = body, w1 = its length, x2 = out, w3 = is_tls -> x0 = length of the HTTP response at out
beacon_handle_acp_binary:
    sub  sp, sp, #112
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0
    mov  w23, w1
    mov  x24, x2
    str  w3, [sp, #72]
    add  x28, x24, #0x40000     // response frame
    mov  x0, x28
    mov  x1, #64
    bl   mem_zero_bytes
    movz x9, #0x4441            // "ADMNTACP"
    movk x9, #0x4e4d, lsl #16
    movk x9, #0x4154, lsl #32
    movk x9, #0x5043, lsl #48
    str  x9, [x28]

    cmp  w23, #64
    b.lo 80f
    ldr  x10, [x22]
    cmp  x10, x9
    cset w0, eq
    ldr  w25, [x22, #0x08]      // opcode
    ldr  w26, [x22, #0x0C]      // flags
    ldr  x27, [x22, #0x38]      // payload length
    mov  w1, w25
    mov  x2, #1
    mov  x3, x27
    invoke acp_frame_decide
    cmp  w0, #200
    b.ne 85f
    ldr  x10, [x22, #0x10]      // the length says exactly what is there: nothing cut off, nothing appended
    cmp  x10, #0
    mov  w9, #64
    mov  w11, #80
    csel w9, w11, w9, ne
    add  w9, w9, w27
    cmp  w9, w23
    b.ne 80f
    cbz  x10, 1f

    // A seal in the frame, when the request has no Authorization header: one credential per request
    mov  x9, #SVP_HEAD
    add  x9, x19, x9
    ldr  w9, [x9, #HD_AUTH]
    cbnz w9, 80f
    mov  x0, x22
    bl   auth_peer_bucket
    str  x0, [sp, #80]
    mov  w0, #429
    cbz  w1, 85f
    ldp  x0, x1, [x22, #0x10]
    add  x2, x22, #64
    add  x2, x2, w27, uxtw
    mov  x3, #0
    mov  w4, #0
    bl   seal_accept
    cbnz w0, 1f
    ldr  x9, [sp, #80]
    ldr  w10, [x9, #4]
    sub  w10, w10, #1           // auth_peer_bucket said that there is one
    str  w10, [x9, #4]
    mov  w0, w25
    invoke acp_authz_op
    bl   authz_op               // the caller is still nobody: records the refusal, as for a wrong credential in the header
    mov  w0, #401               // also for STATE_VEC, although it is public: a wrong seal is never served
    b    85f

1:  mov  w0, w25
    invoke acp_authz_op
    ldr  w9, [x19, #SVP_LIMIT_LEN]
    cmp  w9, #0
    ccmp w25, #1, #4, ne        // a seal for one path: nothing but STATE_VEC
    mov  w9, #56
    csel w0, w9, w0, ne
    bl   authz_op
    cmp  w0, #200
    b.ne 85f
    cmp  w25, #2
    b.lo 10f
    b.eq 20f
    cmp  w25, #4
    b.lo 30f
    b.eq 40f
    cmp  w25, #5
    b.eq 50f
    b    60f

10: // STATE_VEC: requests, handshakes, faults, drops, first half of the attestation key; result = audit chain
    ldr  x9,  [x19, #ST_HTTP_REQS]
    str  x9,  [x28, #0x40]
    ldr  x9,  [x19, #ST_TLS_HANDSHAKES]
    str  x9,  [x28, #0x48]
    ldr  x9,  [x19, #ST_FAULT_ISOLATIONS]
    str  x9,  [x28, #0x50]
    ldr  x9,  [x19, #ST_FW_DROPS]
    str  x9,  [x28, #0x58]
    mov  x11, #ST_ATT_PUB
    add  x11, x19, x11
    ldp  x9, x10, [x11]
    stp  x9, x10, [x28, #0x60]
    ldr  x1, [x19, #ST_AUDIT_CHAIN]
    mov  w0, #200
    mov  w2, #48
    b    70f

20: // KV_GET: payload = key; result = version, payload = value
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    str  x0, [sp, #80]
    add  x1, x22, #64
    mov  w2, w27
    bl   kv_find_entry
    cbz  x0, 84f
    ldp  w9, w10, [x0, #0x04]   // version, offset
    ldr  w11, [x0, #0x0C]       // length
    stp  w9, w11, [sp, #96]
    ldr  x12, [sp, #80]
    mov  x13, #COW_DATA_OFF
    add  x12, x12, x13
    add  x1, x12, w10, uxtw
    add  x0, x28, #64
    uxtw x2, w11
    bl   mem_copy_bytes
    ldp  w1, w2, [sp, #96]
    mov  w0, #200
    b    70f

30: // KV_PUT_CAS: arg0 = key length, arg1 = expected version; flags bit 0 = commit, bits 1-2 = CAS mode 0..2
    cmp  w26, #5
    b.hi 80f
    tbz  w26, #0, 31f
    mov  w0, #32
    bl   authz_op
    cmp  w0, #200
    b.ne 85f
31: ldr  x9, [x22, #0x20]
    cmp  x9, x27
    b.hi 80f
    add  x0, x22, #64           // key and value are text, here as in JSON
    add  x0, x0, x9
    sub  w1, w27, w9
    bl   utf8_check
    cbz  w0, 80f
    ldp  x9, x5, [x22, #0x20]
    lsr  x10, x5, #32
    cbnz x10, 80f
    add  x0, x22, #64
    mov  w1, w9
    add  x2, x0, x9
    sub  w3, w27, w9
    ubfx w4, w26, #1, #2
    addr x6, str_aud_acp_kv
    bl   op_kv_put
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 85f
    stp  w0, w1, [sp, #96]
    and  w0, w26, #1
    addr x1, str_aud_acp_kv
    bl   op_commit_flag
    ldp  w9, w1, [sp, #96]
    cmp  w0, #200
    csel w0, w9, w0, eq
    mov  w2, #0
    b    70f

40: // RCPU_EVAL: arg0 = handler_op, arg1 = parameter, optional payload = u64 state
    ldp  x0, x1, [x22, #0x20]
    sub  x9, x0, #1
    cmp  x9, #6
    b.hi 80f
    mov  x2, #0
    cbz  w27, 41f
    cmp  w27, #8
    b.ne 80f
    ldr  x2, [x22, #64]
41: mov  w3, #0
    bl   el0_run_handler
    stp  x0, x1, [sp, #80]
    cmp  x1, #0
    mov  w0, #500
    mov  w9, #200
    csel w0, w9, w0, eq
    cmp  x1, #3
    mov  w9, #503
    csel w0, w9, w0, eq
    str  w0, [sp, #96]
    mov  w2, w0
    addr x0, str_aud_acp_rcpu
    bl   audit_event
    ldr  w0, [sp, #96]
    ldr  x1, [sp, #80]
    mov  w2, #0
    b    70f

50: // FACTOTUM_SIGN: payload = message; payload = signature of the attestation key, never of a TLS key
    mov  w0, #2
    mov  w1, #1
    mov  w2, w27
    invoke factotum_decide
    cmp  w0, #200
    b.ne 85f
    add  x0, x22, #64
    mov  x1, x27
    add  x2, x28, #64
    bl   crypto_attest_sign
    cbz  x0, 86f
    addr x0, str_aud_acp_sig
    mov  w2, #200
    bl   audit_event
    mov  w0, #200
    mov  x1, #64
    mov  w2, #64
    b    70f

60: // COMMIT_MERKLE: result = generation
    addr x0, str_aud_acp_cmt
    ldr  x1, [x19, #ST_CALLER_ID]
    bl   op_commit
    mov  x9, #ST_COW_GEN64
    ldr  x1, [x19, x9]
    mov  w2, #0
    b    70f

80: mov  w0, #400
    b    85f
84: mov  w0, #404
    b    85f
86: mov  w0, #500
85: mov  x1, #0
    mov  w2, #0

70: str  w0,  [x28, #0x08]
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

    ldr  w0, [sp, #96]
    mov  x1, #1
    mov  x2, #1
    ldr  w3, [sp, #72]
    invoke beacon_headers
    mov  x3, x0
    ldr  w0, [sp, #96]
    mov  x1, #29
    mov  x2, #1
    invoke beacon_reply_pack
    mov  x1, x0
    mov  x0, x24
    addr x2, str_mime_bin
    ldr  w9, [sp, #100]
    add  x3, x9, #64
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
    str  w3, [x19, #ST_REQ_TLS]
    ldr  x9, [x19, #ST_REQ_ID]
    add  x9, x9, #1
    str  x9, [x19, #ST_REQ_ID]
    bl   auth_reset_caller

    // The head decides everything up to here: framing, then whether cleartext may carry this request at all. Only then
    // is the body looked at, and only later a credential.
    mov  x0, x22
    mov  w1, w23
    bl   http_parse_head
    cbz  w0, 900f               // never complete
    cmp  w0, #200
    b.ne 905f
    mov  x0, x22
    ldr  w1, [sp, #768]
    bl   http_cleartext_gate
    cbnz w0, 906f
    mov  x9, #SVP_HEAD
    add  x9, x19, x9
    ldr  w25, [x9, #HD_LEN]
    ldr  w28, [x9, #HD_METHOD]
    ldr  w27, [x9, #HD_CLEN]
    add  x26, x22, w25, uxtw    // body_ptr
    uxtw x0, w27
    sub  w1, w23, w25
    invoke http_body_state
    cmp  x0, #1
    b.ne 900f                   // bytes missing, or bytes behind the declared body
    mov  x9, #SVP_HEAD
    add  x9, x19, x9
    ldr  w10, [x9, #HD_TARGET]
    add  x13, x22, w10, uxtw

    // Extract raw path into [sp + 128 .. 271] & optional query string into [sp + 464 .. 527]
    add  x14, sp, #128
    mov  w15, #0
    add  x16, x22, w25, uxtw
    strb wzr, [sp, #464]
    str  wzr, [sp, #104]        // query_len
    str  wzr, [sp, #116]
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
    ldrb w9, [x13, #-1]
    cmp  w9, #' '
    b.eq 19f
    mov  w9, #1
    str  w9, [sp, #116]         // the query did not fit: only routes that do not read it may answer

19: strb wzr, [x14, w15, uxtw]
    str  w15, [sp, #72]         // raw_path_len

    // Classify HTTP Host: header into host_kind (0=ip/local/adamant, 1=baifai.dev, 2=www.baifai.dev, 3=foreign)
    mov  x0, x22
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

195:// Who is calling? auth_identify fills ST_CALLER_* and SVP_CLASS; authz_op reads them for every operation.
    mov  x9, #SVP_HEAD
    add  x9, x19, x9
    ldr  w10, [x9, #HD_AUTH]
    ldr  w2, [x9, #HD_AUTH_LEN]
    add  x1, x22, w10, uxtw
    mov  x0, x22
    bl   auth_identify
    cmp  w0, #429
    b.eq 907f
    cmp  w0, #1
    ccmp w0, #2, #4, ne
    cset w9, eq
    str  w9, [sp, #76]          // authed: owner or seal. The bootstrap token opens nothing but config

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
    ldr  w0, [x0, #0x0C]
    bl   file_fits
    cbz  x0, 375f
    ldr  x10, [sp, #80]
    ldr  w3, [x10, #0x0C]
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
    ldr  w0, [x10, #0x0C]
    bl   file_fits
    cbz  x0, 3801f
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
    // Built in the out scratch: path (<= 140) + '/' + '?' + query (<= 60) can reach 202 bytes, more than the
    // 160-byte lookup-path region at [sp + 288 .. 447] holds.
    add  x0, x24, #0x40000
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
386:add  x5, x24, #0x40000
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

394:// Deployed service (/api/<name>): ?param=<n>&fault=<0|1>, or a JSON object with "param"
    ldr  w9, [sp, #116]
    cbnz w9, 3947f              // the query was cut off
    add  x0, sp, #464
    ldr  w1, [sp, #104]
    bl   svc_query
    cbz  x0, 3947f
    str  x1, [sp, #112]
    stp  w2, w3, [sp, #120]     // fault probe, members seen (1 param, 2 fault)
    cbz  w27, 3941f
    mov  x0, x26
    mov  w1, w27
    bl   json_check
    cbz  w0, 3947f
    mov  w4, #18
    arg  json_member_uint_n, str_jkey_param, 7
    cmp  w1, #2
    b.eq 3947f
    cbz  w1, 3941f
    ldr  w9, [sp, #124]
    tbnz w9, #0, 3947f          // in the query and in the body
    str  x0, [sp, #112]
3941:add x0, sp, #128
    ldr  w1, [sp, #72]
    ldr  x2, [sp, #112]
    ldr  w3, [sp, #120]
    bl   svc_call
    cmp  w0, #200
    b.ne 3942f
    stp  x1, x2, [sp, #112]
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
    b    492f
3942:cmp w0, #404
    ccmp x1, #0, #0, eq
    b.eq 374b                   // nothing is deployed there
    bfi  x23, x0, #0, #16
    cbnz x1, 490f
    add  x0, x24, #0x40000
    addr x1, str_svc_flt1       // {"ok":false,"error":"worker_fault_isolated","fault_isolations":
    bl   buf_puts
    ldr  x1, [x19, #ST_FAULT_ISOLATIONS]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    492f
3947:mov w0, #400
    addr x1, str_err_bad_args
    b    485f

3801:// A file larger than one response can carry
    mov  w0, #507
    addr x1, str_err_too_large
    b    485f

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
    mov  w2, #1                 // the table below decides about credentials, per operation
    ldr  w3, [sp, #768]          // is_tls
    invoke admin_route_v2
    mov  x23, x0
    ubfx x0, x23, #16, #8
    invoke rest_authz_op
    str  w0, [sp, #100]
    cbnz w0, 411f
    ldr  w9, [sp, #76]          // no such action (404, 405) or OPTIONS (204)
    cbnz w9, 429f
    cmp  w28, #6
    b.eq 429f
    mov  w0, #401               // a stranger does not learn which names exist
    addr x1, str_err_unauth
    b    485f
411:cmp  w0, #10
    b.ne 412f
    mov  x0, x26
    mov  w1, w27
    bl   config_row
    str  w0, [sp, #100]
412:bl   authz_op
    cmp  w0, #200
    b.eq 429f
    bl   authz_err_text
    b    485f
429:ubfx x9, x23, #16, #8

    cmp  w9, #10
    b.eq 420f                   // HEALTH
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
    bl   format_status_json
    b    492f
430:add  x0, x24, #0x40000
    mov  w1, #1
    bl   format_status_json
    b    492f

435:// site/<path>: the site path keeps its leading '/'
    ldr  w9, [sp, #108]
    add  w9, w9, #4
    add  x0, sp, #128
    add  x0, x0, w9, uxtw
    ldr  w1, [sp, #72]
    sub  w1, w1, w9
    mov  x2, x26
    mov  w3, w27
    addr x4, str_aud_rest_put
    mov  w5, #0
    bl   op_put_file
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 485f
    bfi  x23, x0, #0, #16
    str  x1, [sp, #80]
    add  x0, x24, #0x40000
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
    addr x2, str_aud_rest_del
    mov  w3, #0
    bl   op_delete_file
    cmp  w0, #200
    b.ne 485f
    addr x1, str_del_ok
    b    490f
441:mov  w0, #404
    addr x1, str_err_not_found
    b    485f

445:// GET site/<path>: the caller's draft, or else the live file
    ldr  w9, [sp, #108]
    add  w9, w9, #4
    add  x1, sp, #128
    add  x1, x1, w9, uxtw
    ldr  w2, [sp, #72]
    sub  w2, w2, w9
    mov  w0, #1
    bl   limit_covers
    cbz  w0, 441b
    ldr  w9, [sp, #108]
    add  w9, w9, #4
    add  x0, sp, #128
    add  x0, x0, w9, uxtw
    ldr  w1, [sp, #72]
    sub  w1, w1, w9
    bl   draft_view
    cbz  x0, 441b
    str  x0, [sp, #80]
    str  x1, [sp, #112]
    ldr  w0, [x0, #0x0C]
    bl   file_fits
    cbz  x0, 3801b
    ldr  x0, [sp, #80]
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
    ldr  x12, [sp, #112]
    mov  x9, #COW_DATA_OFF
    add  x12, x12, x9
    ldr  w11, [x10, #0x08]
    add  x1, x12, w11, uxtw
    ldr  w2, [x10, #0x0C]
    bl   buf_putn
    b    999f

450:mov  w2, #10
    bl   body_refused
    cbnz x0, 4501f
    mov  x0, x26
    mov  w1, w27
    ldr  w2, [sp, #100]         // config_row
    addr x3, str_aud_rest_cfg
    bl   op_config
    cmp  w0, #200
    b.ne 485f
    add  x0, x24, #0x40000
    mov  w1, #0
    bl   format_status_json
    b    492f

4501:mov w9, #400              // x0 = end of the refusal
    bfi  x23, x9, #0, #16
    b    492f
4502:mov w0, #400
    addr x1, str_err_bad_args
    b    485f
4503:bl  authz_err_text
    b    485f

455:// The body of a commit is empty or has the arguments of adamant_commit
    mov  w2, #11
    bl   body_refused
    cbnz x0, 4501b
    bl   arg_principal
    cbz  w1, 4503b
    cmp  w1, #2
    b.eq 4502b
    mov  x1, x0
    addr x0, str_aud_rest_cmt
    bl   op_commit
    cmp  w0, #200
    b.ne 485f
    add  x0, x24, #0x40000
    mov  w1, #1
    bl   format_status_json
    b    492f

460:mov  w2, #12                // the same with adamant_rollback
    bl   body_refused
    cbnz x0, 4501b
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #2
    b.eq 4502b
    stp  w0, w1, [sp, #96]
    bl   arg_principal
    cbz  w1, 4503b
    cmp  w1, #2
    b.eq 4502b
    mov  x1, x0
    ldp  w3, w9, [sp, #96]
    add  x2, sp, #384
    cmp  w9, #0
    csel x2, x2, xzr, ne
    addr x0, str_aud_rest_rbk
    bl   op_rollback
    ldr  w9, [sp, #100]
    cbz  w9, 4601f
    cbz  w0, 441b               // there is no such draft
4601:mov w1, w0
    add  x0, x24, #0x40000
    bl   format_rollback_json
    b    492f

465:// PUT kv/<key>: the value is text, as in /_acp and JSON
    mov  x0, x26
    mov  w1, w27
    bl   utf8_check
    mov  w9, w0
    mov  w0, #400
    addr x1, str_err_bad_args
    cbz  w9, 485f
    ldr  w9, [sp, #108]
    add  w9, w9, #3
    add  x0, sp, #128
    add  x0, x0, w9, uxtw
    ldr  w1, [sp, #72]
    sub  w1, w1, w9
    mov  x2, x26
    mov  w3, w27
    mov  w4, #0
    mov  w5, #0
    addr x6, str_aud_rest_kvp
    bl   op_kv_put
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 485f
    bfi  x23, x0, #0, #16
    str  w1, [sp, #80]
    add  x0, x24, #0x40000
    addr x1, str_kv_ok1         // {"ok":true,"version":
    bl   buf_puts
    ldr  w1, [sp, #80]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    492f

470:// GET kv/<key>
    ldr  w9, [sp, #108]
    add  w9, w9, #3
    add  x1, sp, #128
    add  x1, x1, w9, uxtw
    ldr  w2, [sp, #72]
    sub  w2, w2, w9
    mov  w0, #2
    bl   limit_covers
    cbz  w0, 441b
    ldr  w9, [sp, #108]
    add  w9, w9, #3
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x0, x0, x10
    str  x0, [sp, #80]
    add  x1, sp, #128
    add  x1, x1, w9, uxtw
    ldr  w2, [sp, #72]
    sub  w2, w2, w9
    bl   kv_find_entry
    cbz  x0, 441b
    mov  x1, x0
    add  x0, x24, #0x40000
    ldr  x2, [sp, #80]
    bl   format_kv_value_json
    b    492f

475:// {"action": "reboot" | "shutdown" | "ab_upgrade", "commit": bool}
    mov  w2, #20
    bl   body_refused
    cbnz x0, 4501b
    mov  x0, x26
    mov  w1, w27
    bl   op_power
    cmp  w0, #200
    b.eq 490f

485:// w0 = status, x1 = JSON text
    bfi  x23, x0, #0, #16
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
500:// Nobody is asking, and this image carries the public documentation: the open documentation server answers.
    ldr  w9, [x19, #SVP_CLASS]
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
    // rpc_tool_id: w15 does NOT survive json_extract_str (hex_nibble_pair writes w14-w16), so every exit
    // below either sets it immediately before `b 530f` or leaves through 5300 (no match -> 0).
    cmp  w28, #3
    b.ne 5300f
    mov  x0, x26
    mov  w1, w27
    bl   json_check             // one well-formed object without ambiguities, or nothing is looked at
    cbz  w0, 5300f
    mov  x0, x26
    mov  w1, w27
    add  x2, sp, #288           // JSON-RPC id [sp + 288 .. 319]
    bl   json_extract_id
    add  x9, x26, w27, uxtw
    str  x9, [sp, #528]         // end of the body
    add  x4, sp, #320
    mov  w5, #60
    arg  json_member_str, str_jkey_method, 8
    cmp  w1, #1
    b.ne 5300f
    // From here on x26, w27 are the params object, and for tools/call the arguments object: a member of another object
    // is never taken for one of these.
    arg  find_json_key, str_jkey_params, 8
    cbnz x0, 5006f
    addr x26, str_empty_obj
    mov  w27, #2
    b    5007f
5006:arg json_member_object, str_jkey_params, 8
    cbz  x0, 5300f
    mov  x26, x0
    ldr  x9, [sp, #528]
    sub  w27, w9, w26
5007:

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
    cbz  w0, 5300f

    add  x4, sp, #384
    mov  w5, #60
    arg  json_member_str, str_jkey_name, 6
    cmp  w1, #1
    b.ne 5300f
    arg  find_json_key, str_jkey_args, 11
    cbnz x0, 5041f
    addr x26, str_empty_obj
    mov  w27, #2
    b    5042f
5041:arg json_member_object, str_jkey_args, 11
    cbz  x0, 5300f
    mov  x26, x0
    ldr  x9, [sp, #528]
    sub  w27, w9, w26
5042:

    // Match tool suffix after "adamant_" (8 chars) or "baifai_" (7 chars)!
    add  x14, sp, #384
    ldrb w9, [x14, #0]
    cmp  w9, #'a'
    b.ne 505f
    ldrb w9, [x14, #7]
    cmp  w9, #'_'
    b.ne 5300f
    add  x14, x14, #8
    b    506f
505:cmp  w9, #'b'
    b.ne 5300f
    ldrb w9, [x14, #6]
    cmp  w9, #'_'
    b.ne 5300f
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
    addr x1, str_tsuf_edit
    bl   str_eq
    cbz  w0, 5298f
    mov  w15, #39
    b    530f
5298:ldr x0, [sp, #536]
    addr x1, str_tsuf_search
    bl   str_eq
    cbz  w0, 52981f
    mov  w15, #57
    b    530f
52981:ldr x0, [sp, #536]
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
    cbz  w0, 5300f
5299:mov w15, #27
    b    530f
5300:mov w15, #0                // unknown method / tool name -> id 0 (400), never a stale register value

530:str  w15, [sp, #84]         // rpc_tool_id
    mov  w0, #200
    cmp  w15, #5
    b.lo 5301f
    mov  w0, w15
    cmp  w15, #10
    b.ne 5303f
    mov  x0, x26
    mov  w1, w27
    bl   config_row
    b    5302f
5303:cmp w15, #22
    b.ne 5302f
    bl   factotum_row
    mov  w9, #22                // what no row describes needs at least what reading the public keys needs
    cmp  w0, #22
    csel w0, w9, w0, lo
5302:str w0, [sp, #100]         // row of the matrix
    bl   authz_op
    cmp  w0, #200
    b.eq 5301f
    ldr  w9, [x19, #SVP_REASON]
    cmp  w9, #1
    b.eq 906f                   // in cleartext this tool does not exist
5301:str w0, [sp, #548]         // what the matrix said
    cmp  w0, #401
    cset w2, ne
    mov  w0, w28                // method
    ldr  w1, [sp, #84]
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

    // The request carries an id that cannot be echoed exactly (see json_id_value_copy): answer the JSON-RPC
    // error and execute nothing, instead of running the call and replying with a different or broken id.
    ldrb w9, [sp, #288]
    ldrb w10, [sp, #293]
    cmp  w9, #'n'
    ccmp w10, #1, #0, eq
    b.eq 5841f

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
    str  wzr, [sp, #92]         // is_error
    ldr  w0, [sp, #548]
    cmp  w0, #200
    b.ne 5620f

    mov  x0, x26                // a tool that does not know an argument does nothing at all
    mov  w1, w27
    ldr  w2, [sp, #84]
    add  x3, x24, #0x60000
    bl   args_refused
    cbz  x0, 5400f
    mov  w9, #1
    str  w9, [sp, #92]
    b    570f
5400:
    // `"commit": true` is the act of adamant_commit: decided here, before the tool stages anything
    arg  json_member_bool, str_jkey_commit, 8
    cmp  w1, #2
    b.eq 569f
    cmp  w1, #0
    csel w0, wzr, w0, eq
    str  w0, [sp, #544]
    cbz  w0, 5401f
    ldr  w9, [sp, #100]
    cmp  w9, #37                // a new owner token is always committed, see op_config
    b.eq 5401f
    mov  w0, #32
    bl   authz_op
    cmp  w0, #200
    b.ne 5620f
5401:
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
    cmp  w15, #39
    b.eq 5630f                  // adamant_edit_file
    cmp  w15, #57
    b.eq 5640f                  // adamant_search
    b    5614f                  // 27 = adamant_about (OPEN)

531:mov  x0, x12
    addr x1, str_mcp_init_res
    bl   buf_puts
    ldr  w9, [x19, #SVP_CLASS]
    cbz  w9, 5312f
    cmp  w9, #3                 // the bootstrap token is no owner: all it can do is to install the owner token
    b.eq 5312f
    addr x1, str_init_owner     // who is asking, in words: what the credential can do is in adamant_status
    cmp  w9, #2
    b.ne 5311f
    addr x1, str_init_seal
    bl   buf_puts
    ldr  x1, [x19, #ST_CALLER_ID]
    bl   buf_put_u64
    ldr  w9, [x19, #SVP_LIMIT_LEN]
    addr x1, str_init_seal2
    cbz  w9, 5311f
    addr x1, str_init_path
    bl   buf_puts
    mov  x1, #SVP_LIMIT
    add  x1, x19, x1
    ldr  w2, [x19, #SVP_LIMIT_LEN]
    bl   buf_putn
    addr x1, str_init_seal2
5311:bl  buf_puts
5312:addr x1, str_cat_item_p4   // "}
    bl   buf_puts
    b    578f
533:mov  x0, x12
    addr x1, str_empty_obj
    bl   buf_puts
    b    578f
534:// tools/list: what the caller could call. In cleartext that is the documentation alone.
    mov  x0, x12
    ldr  w9, [sp, #768]
    addr x1, str_mcp_clear_tools_res
    cbz  w9, 5341f
    ldr  w9, [sp, #76]          // authed
    addr x1, str_mcp_pub_tools_res
    cbz  w9, 5341f
    bl   buf_put_tools
    b    578f
5341:bl  buf_puts
    b    578f
535:mov  x0, x12
    addr x1, str_mcp_res_list
    bl   buf_puts
    b    578f
536:// resources/read (OPEN): {"contents":[{"uri":"...","mimeType":"application/json","text":"..."}]}
    str  x12, [sp, #616]
    add  x4, sp, #384
    mov  w5, #96
    arg  json_member_str, str_jkey_uri, 5
    cmp  w1, #2
    b.eq 5300b
    cbnz w1, 5361f
    add  x0, sp, #384           // default: adamant://overview
    addr x1, str_res_default_uri
    bl   buf_puts
    strb wzr, [x0]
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
    bl   select_about_topic_str
    addr x9, str_err_topic
    cmp  x1, #0
    csel x1, x9, x1, eq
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

545:// adamant_status (optional "full")
    arg  json_member_bool, str_jkey_full, 6
    cmp  w1, #2
    b.eq 569f
    cmp  w1, #0
    csel w0, wzr, w0, eq
    mov  w1, #2
    cmp  w0, #1
    csel w1, wzr, w1, eq
    add  x0, x24, #0x60000
    bl   format_status_json
    b    570f

546:// adamant_list_files (optional "source": "live" | "staged")
    bl   arg_source
    cmp  w0, #2
    b.eq 569f
    mov  w9, w0
    add  x0, x24, #0x60000
    cbnz w9, 5461f
    bl   format_files_json
    b    570f
5461:bl  format_drafts_json
    b    570f

547:// adamant_get_file ("path", optional "source": "live" | "staged", and with "staged" "principal")
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]
    add  x1, sp, #384
    str  x1, [sp, #112]
    live_bank x9
    str  x9, [sp, #104]
    bl   arg_source
    cmp  w0, #2
    b.eq 569f
    str  w0, [sp, #120]
    arg  json_member_uint, str_jkey_principal, 11
    cmp  w1, #2
    b.eq 569f
    ldr  w9, [sp, #120]
    cbnz w9, 5471f
    cbnz w1, 569f               // whose draft of the live file?
    ldr  x1, [sp, #112]
    ldr  w2, [sp, #96]
    b    5472f
5471:mov x2, x0
    str  w1, [sp, #120]
    ldr  x1, [sp, #112]
    ldr  w2, [sp, #96]
    str  x0, [sp, #552]
    mov  w0, #1
    bl   limit_covers
    cbz  w0, 568f
    ldr  w9, [sp, #120]
    ldr  x0, [sp, #112]
    ldr  w1, [sp, #96]
    cbnz w9, 5474f
    bl   draft_view
    str  x1, [sp, #104]
    b    5473f
5474:ldr x2, [sp, #552]         // the draft of somebody: 404 when there is none, or when it removes the file
    bl   draft_find
    cbz  x0, 568f
    draft_bank x9, x10
    str  x9, [sp, #104]
    ldr  w9, [x0, #INO_DRAFT]
    tbnz w9, #0, 568f           // DRAFT_REMOVES
    b    5473f
5472:// The file x1 (w2 bytes) of the volume at [sp + 104] as JSON
    str  x1, [sp, #112]
    str  w2, [sp, #96]
    mov  w0, #1
    bl   limit_covers
    cbz  w0, 568f
    ldr  x0, [sp, #104]
    ldr  x1, [sp, #112]
    ldr  w2, [sp, #96]
    bl   cow_find_inode
5473:cbz x0, 568f
    str  x0, [sp, #120]
    ldr  x10, [sp, #104]
    mov  x9, #COW_DATA_OFF
    add  x10, x10, x9
    ldp  w11, w1, [x0, #0x08]
    mov  x9, #HTTP_RESP_MAX
    cmp  x9, w1, uxtw
    b.lo 5681f
    add  x0, x10, w11, uxtw
    bl   text_check
    cbz  w0, 5682f              // JSON cannot hold it as it is
    add  x0, x24, #0x60000
    addr x1, str_getf_p1
    bl   buf_puts
    ldr  x1, [sp, #112]
    ldr  w2, [sp, #96]
    bl   buf_put_json_escaped
    addr x1, str_cat_item_p2
    bl   buf_puts
    ldr  x10, [sp, #120]
    ldr  w1, [x10, #0x0C]
    bl   buf_put_u64
    addr x1, str_cat_item_p3    // ,"etag":"
    bl   buf_puts
    ldr  x10, [sp, #120]
    ldr  x1, [x10, #0x10]
    bl   buf_put_hex64
    addr x1, str_getf_p2        // ","content":"
    bl   buf_puts
    ldr  x10, [sp, #120]
    ldr  x11, [sp, #104]
    mov  x9, #COW_DATA_OFF
    add  x11, x11, x9
    ldr  w12, [x10, #0x08]
    add  x1, x11, w12, uxtw
    ldr  w2, [x10, #0x0C]
    mov  x3, #HTTP_RESP_MAX
    add  x3, x24, x3            // the tool text may not leave the response window
    bl   buf_put_json_escaped_lim
    cbz  x0, 5681f
    addr x1, str_cat_item_p4
    bl   buf_puts
    b    570f

548:// adamant_put_file ("path", "content", optional "if_etag", "commit")
    bl   arg_if_etag
    cmp  w1, #2
    b.eq 569f
    str  w1, [sp, #124]
    str  x0, [sp, #104]
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]
    add  x4, x24, #0x10000      // 188 KiB of the response buffer, below the frame at +0x40000
    movz w5, #0xf000
    movk w5, #0x0002, lsl #16
    arg  json_member_str, str_jkey_content, 9
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #100]
    add  x0, sp, #384
    ldr  w1, [sp, #96]
    add  x2, x24, #0x10000
    ldr  w3, [sp, #100]
    addr x4, str_aud_mcp_put
    ldr  w5, [sp, #124]
    ldr  x6, [sp, #104]
    bl   op_put_file
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 5699f
    str  x1, [sp, #112]
    ldr  w0, [sp, #544]
    addr x1, str_aud_mcp_put
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 5699f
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
5483:bl  buf_puts               // ...,"committed":<flag>}
    ldr  w9, [sp, #544]
    addr x1, str_true
    addr x10, str_false
    cmp  w9, #1
    csel x1, x1, x10, eq
    bl   buf_puts
    addr x1, str_st_durable     // ,"durable":
    bl   buf_puts
    ldr  w9, [sp, #544]
    ldr  w10, [x19, #ST_STORAGE_MODE]
    cmp  w9, #1
    ccmp w10, #1, #0, eq        // committed, and to a disk
    addr x1, str_true
    addr x10, str_false
    csel x1, x1, x10, eq
    bl   buf_puts
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

549:// adamant_delete_file ("path", optional "if_etag", "commit")
    bl   arg_if_etag
    cmp  w1, #2
    b.eq 569f
    str  w1, [sp, #124]
    str  x0, [sp, #104]
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #1
    b.ne 569f
    mov  w1, w0
    add  x0, sp, #384
    addr x2, str_aud_mcp_del
    ldr  w3, [sp, #124]
    ldr  x4, [sp, #104]
    bl   op_delete_file
    cmp  w0, #200
    b.ne 5699f
    ldr  w0, [sp, #544]
    addr x1, str_aud_mcp_del
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 5699f
    add  x0, x24, #0x60000
    addr x1, str_del_ok2        // {"ok":true,"deleted":true,"committed":
    b    5483b

5630:// adamant_edit_file ("path", "old", "new", optional "all", "if_etag", "commit"): replace text without sending the file
    bl   arg_if_etag
    cmp  w1, #2
    b.eq 569f
    str  w1, [sp, #124]
    str  x0, [sp, #104]
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]
    add  x4, x24, #0x10000      // two texts of at most 92 KiB in the response buffer, below the frame at +0x40000
    movz w5, #0x7000
    movk w5, #0x0001, lsl #16
    arg  json_member_str, str_jkey_old, 5
    cmp  w1, #1
    b.ne 569f
    cbz  w0, 569f
    str  w0, [sp, #100]
    add  x4, x24, #0x28000
    movz w5, #0x7000
    movk w5, #0x0001, lsl #16
    arg  json_member_str, str_jkey_new, 5
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #112]
    arg  json_member_bool, str_jkey_all, 5
    cmp  w1, #2
    b.eq 569f
    cmp  w1, #0
    csel w0, wzr, w0, eq
    str  w0, [sp, #116]

    mov  w0, #1
    add  x1, sp, #384
    ldr  w2, [sp, #96]
    bl   limit_covers
    cbz  w0, 568f
    add  x0, sp, #384
    ldr  w1, [sp, #96]
    bl   draft_view
    cbz  x0, 568f
    mov  x9, #COW_DATA_OFF
    add  x9, x1, x9
    ldp  w10, w1, [x0, #0x08]
    add  x0, x9, w10, uxtw
    add  x2, x24, #0x10000
    ldr  w3, [sp, #100]
    add  x4, x24, #0x28000
    ldr  w5, [sp, #112]
    cow_bank x6, WS_SCRATCH_COW_OFF     // the result is put together where volumes are read from the disk
    ldr  w7, [sp, #116]
    bl   text_replace
    str  w0, [sp, #120]
    addr x9, str_err_edit_none
    cbz  w0, 5631f
    cmn  w1, #1
    addr x9, str_err_http_413
    b.eq 5631f
    ldr  w9, [sp, #116]
    cbnz w9, 5632f
    cmp  w0, #1
    b.eq 5632f
    add  x0, x24, #0x60000      // {"ok":false,"error":"old_text_not_unique","places":<n>, ...
    addr x1, str_err_edit_many
    bl   buf_puts
    ldr  w1, [sp, #120]
    bl   buf_put_u64
    addr x1, str_err_edit_many2
    bl   buf_puts
    mov  w9, #1
    str  w9, [sp, #92]
    b    570f
5631:mov x1, x9
    b    5699f
5632:str w1, [sp, #100]
    mov  w3, w1
    cow_bank x2, WS_SCRATCH_COW_OFF
    add  x0, sp, #384
    ldr  w1, [sp, #96]
    addr x4, str_aud_mcp_edit
    ldr  w5, [sp, #124]
    ldr  x6, [sp, #104]
    bl   op_put_file
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 5699f
    str  x1, [sp, #112]
    ldr  w0, [sp, #544]
    addr x1, str_aud_mcp_edit
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 5699f
    add  x0, x24, #0x60000
    addr x1, str_edit_ok        // {"ok":true,"staged":true,"replaced":
    bl   buf_puts
    ldr  w1, [sp, #120]
    bl   buf_put_u64
    addr x1, str_edit_ok2       // ,"bytes":
    bl   buf_puts
    ldr  w1, [sp, #100]
    bl   buf_put_u64
    addr x1, str_put_ok_p2
    bl   buf_puts
    ldr  x1, [sp, #112]
    bl   buf_put_hex64
    addr x1, str_put_ok_p3
    b    5483b

5640:// adamant_search ("text", optional "prefix" of the paths, "source": "live" | "staged")
    bl   arg_source
    cmp  w0, #2
    b.eq 569f
    str  w0, [sp, #96]
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_prefix, 8
    cmp  w1, #2
    b.eq 569f
    str  w0, [sp, #100]
    add  x4, x24, #0x10000
    mov  w5, #SEARCH_TEXT_MAX
    arg  json_member_str, str_jkey_text, 6
    cmp  w1, #1
    b.ne 569f
    cbz  w0, 569f
    mov  w2, w0
    add  x0, x24, #0x60000
    add  x1, x24, #0x10000
    add  x3, sp, #384
    ldr  w4, [sp, #100]
    ldr  w5, [sp, #96]
    bl   format_search_json
    b    570f

550:// adamant_configure
    mov  x0, x26
    mov  w1, w27
    ldr  w2, [sp, #100]         // config_row
    addr x3, str_aud_mcp_cfg
    bl   op_config
    cmp  w0, #200
    b.ne 5699f
    add  x0, x24, #0x60000
    mov  w1, #0
    bl   format_status_json
    b    570f

551:// adamant_commit (optional "principal": the drafts of somebody else)
    bl   arg_principal
    cbz  w1, 5620f
    cmp  w1, #2
    b.eq 569f
    str  x0, [sp, #96]
    mov  x1, x0
    add  x0, x24, #0x100000     // what it is about to make durable; afterwards nothing tells
    bl   format_uncommitted
    ldr  x1, [sp, #96]
    addr x0, str_aud_mcp_cmt
    bl   op_commit
    cmp  w0, #200
    b.ne 5699f
    add  x0, x24, #0x60000
    addr x1, str_cmt_ok         // {"ok":true,"published":
    bl   buf_puts
    ldr  w1, [x19, #SVP_PUBLISHED]
    bl   buf_put_u64
    addr x1, str_st_p5          // ,"generation":
    bl   buf_puts
    mov  x9, #ST_COW_GEN64
    ldr  x1, [x19, x9]
    bl   buf_put_u64
    add  x1, x24, #0x100000
    bl   buf_puts
    mov  w9, #1                 // it is committed: the flag that the next lines show
    str  w9, [sp, #544]
    addr x1, str_tlsc_ok3       // ,"committed":
    b    5483b

552:// adamant_rollback (optional "path": one draft, "principal": the drafts of somebody else)
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #2
    b.eq 569f
    stp  w0, w1, [sp, #96]
    bl   arg_principal
    cbz  w1, 5620f
    cmp  w1, #2
    b.eq 569f
    mov  x1, x0
    ldp  w3, w9, [sp, #96]
    add  x2, sp, #384
    cmp  w9, #0
    csel x2, x2, xzr, ne
    addr x0, str_aud_mcp_rbk
    bl   op_rollback
    ldr  w9, [sp, #100]
    cbz  w9, 5521f
    cbz  w0, 568f               // there is no such draft
5521:mov w1, w0
    add  x0, x24, #0x60000
    bl   format_rollback_json
    b    570f

553:// adamant_snapshot_create
    add  x0, x24, #0x100000     // the records that it makes durable
    mov  x1, #-1
    bl   format_uncommitted
    addr x0, str_aud_mcp_snc
    mov  w2, #200
    bl   audit_event
    bl   cow_snapshot_create
    cmn  w0, #1
    b.ne 5531f
    addr x0, str_aud_mcp_snc
    bl   commit_failed
    b    5699f
5531:str w0, [sp, #96]
    bl   svc_all_committed      // what was uncommitted besides files was committed with it; drafts are still drafts
    bl   dirty_refresh
    add  x0, x24, #0x60000
    addr x1, str_snap_c_ok1     // {"ok":true,"slot":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_st_snapm       // ,"snapshot_mask":
    bl   buf_puts
    ldr  w1, [x19, #ST_SNAP_MASK]
    bl   buf_put_u64
    add  x1, x24, #0x100000
    bl   buf_puts
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

554:// adamant_snapshot_restore ("slot")
    arg  json_member_uint, str_jkey_slot, 6
    cmp  w1, #1
    b.ne 569f
    cmp  x0, #7
    b.hi 569f
    str  w0, [sp, #96]
    ldr  w9, [x19, #ST_SNAP_MASK]
    lsr  w9, w9, w0
    tbz  w9, #0, 568f
    addr x0, str_aud_mcp_snr
    mov  w2, #200
    bl   audit_event
    ldr  w0, [sp, #96]
    bl   cow_snapshot_restore
    cbnz x0, 5541f
    addr x0, str_aud_mcp_snr    // the snapshot does not verify, or the commit failed
    bl   commit_failed
    addr x1, str_err_restore
    b    5699f
5541:bl svc_all_committed
    ldr  x0, [x19, #ST_CALLER_ID]
    bl   drafts_of_others
    str  w0, [sp, #100]
    bl   dirty_refresh          // drafts are still drafts; those of files that the snapshot changed are in conflict now
    ldr  w9, [sp, #100]
    sub  w0, w0, w9
    str  w0, [sp, #100]
    add  x0, x24, #0x60000
    addr x1, str_snap_r_ok      // {"ok":true,"restored":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_snap_r_own     // ,"your_drafts":   the caller's next commit would publish them over what was restored
    bl   buf_puts
    ldr  w1, [sp, #100]
    bl   buf_put_u64
    addr x1, str_st_p5          // ,"generation":
    bl   buf_puts
    mov  x9, #ST_COW_GEN64
    ldr  x1, [x19, x9]
    bl   buf_put_u64
    mov  w9, #1
    str  w9, [sp, #544]
    addr x1, str_tlsc_ok3       // ,"committed":
    b    5483b

555:// adamant_kv_get ("key")
    add  x4, sp, #384
    mov  w5, #64
    arg  json_member_str, str_jkey_key, 5
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]
    mov  w2, w0
    mov  w0, #2
    add  x1, sp, #384
    bl   limit_covers
    mov  w9, w0
    addr x1, str_kv_miss
    cbz  w9, 5698f
    ldr  w2, [sp, #96]
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    str  x0, [sp, #104]
    add  x1, sp, #384
    bl   kv_find_entry
    addr x1, str_kv_miss
    cbz  x0, 5698f
5551:mov x1, x0                 // the entry of the volume at [sp + 104]
    add  x0, x24, #0x60000
    ldr  x2, [sp, #104]
    bl   format_kv_value_json
    b    570f

556:// adamant_kv_put ("key", "value", optional "cas_mode": 0 any, 1 expected_version, 2 must not exist; "commit")
    add  x4, sp, #384
    mov  w5, #64
    arg  json_member_str, str_jkey_key, 5
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]
    add  x4, x24, #0x10000
    mov  w5, #16384
    arg  json_member_str, str_jkey_value, 7
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #100]
    arg_uint str_jkey_cas, 10, 0, 569f
    cmp  x0, #2
    b.hi 569f
    str  w0, [sp, #112]
    arg_uint str_jkey_expver, 18, 0, 569f
    lsr  x9, x0, #32
    cbnz x9, 569f
    mov  w5, w0
    add  x0, sp, #384
    ldr  w1, [sp, #96]
    add  x2, x24, #0x10000
    ldr  w3, [sp, #100]
    ldr  w4, [sp, #112]
    addr x6, str_aud_mcp_kvp
    bl   op_kv_put
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 5699f
    str  w1, [sp, #112]
    ldr  w0, [sp, #544]
    addr x1, str_aud_mcp_kvp
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 5699f
    add  x0, x24, #0x60000
    addr x1, str_kv_ok1
    bl   buf_puts
    ldr  w1, [sp, #112]
    bl   buf_put_u64
    addr x1, str_tlsc_ok3       // ,"committed":
    b    5483b

557:// adamant_service_deploy: a built-in handler under a route of its own. The request names the code by its SHA-256
    // ("module_sha256", published as service_handlers in the status) and every power the service gets.
    mov  x0, x26
    mov  w1, w27
    bl   json_has_assertion
    cbnz w0, 5579f
    add  x4, sp, #384
    mov  w5, #63
    arg  json_member_str, str_jkey_route, 7
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]
    add  x4, sp, #320
    mov  w5, #63
    arg  json_member_str, str_jkey_kvkey, 8
    cmp  w1, #2
    b.eq 569f
    str  w0, [sp, #100]
    arg  json_member_uint, str_jkey_hop, 12
    cmp  w1, #1
    b.ne 569f
    lsr  x9, x0, #8
    cbnz x9, 569f
    str  w0, [sp, #112]
    add  x2, sp, #552
    bl   module_arg
    cmp  w0, #1
    b.ne 569f

    // Grants: `public` lets strangers call it, `plumb` lets the router call it, kv_read / kv_write open the bound key. The
    // deployer has to hold every right that is handed on.
    str  wzr, [sp, #116]
    addr x9, tbl_grants
    str  x9, [sp, #120]
5571:ldr x2, [sp, #120]
    ldrb w3, [x2, #2]
    cbz  w3, 5574f
    add  x9, x2, w3, uxtw
    add  x9, x9, #3
    str  x9, [sp, #120]
    ldrb w9, [x2, #0]
    ldrb w10, [x2, #1]
    str  w9, [sp, #584]         // SVC_FLAGS bit
    str  w10, [sp, #588]        // row of the matrix
    add  x2, x2, #3
    mov  x0, x26
    mov  w1, w27
    bl   json_member_bool
    cmp  w1, #2
    b.eq 569f
    cbz  w1, 5571b
    cbz  w0, 5571b
    ldr  w9, [sp, #584]
    ldr  w0, [sp, #588]
    ldr  w10, [sp, #116]
    orr  w10, w10, w9
    str  w10, [sp, #116]
    bl   authz_op
    cmp  w0, #200
    b.ne 5620f
    b    5571b
5574:add x0, sp, #384
    ldr  w1, [sp, #96]
    ldr  w2, [sp, #112]
    add  x3, sp, #320
    ldr  w4, [sp, #100]
    ldr  w5, [sp, #116]
    add  x6, sp, #552
    bl   svc_deploy_module
    str  w0, [sp, #120]
    mov  w2, w0
    addr x0, str_aud_mcp_svc
    bl   audit_event
    ldr  w0, [sp, #120]
    addr x1, str_err_module
    cmp  w0, #422
    b.eq 5699f
    addr x1, str_err_quota
    cmp  w0, #507
    b.eq 5699f
    cmp  w0, #200
    b.ne 569f
    ldr  w0, [sp, #544]
    addr x1, str_aud_mcp_svc
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 5699f
    add  x0, x24, #0x60000
    addr x1, str_svc_dep_ok     // {"ok":true,"deployed":true,"flags":
    bl   buf_puts
    ldr  w1, [sp, #116]
    bl   buf_put_u64
    addr x1, str_tlsc_ok3       // ,"committed":
    b    5483b
5579:addr x0, str_aud_mcp_svc   // the request vouches for itself (bf2_valid, proven_total, ...)
    mov  w2, #400
    bl   audit_event
    addr x1, str_err_assertion
    b    5699f

558:// adamant_firewall_rule: parse into the frame, admit via verified BAIFAI bf_fw_rule_admit, only then store.
    // Candidate rule = current rule overridden by the supplied members: [sp+96] deny_ip, [sp+100] deny_mask,
    // [sp+112] syn_cap, [sp+116] which were supplied: bit 0 syn_cap, bit 1 deny_ipv4, bit 2 deny_mask.
    // Nothing is written to the state block before admission. A member that is not a plain integer refuses the rule.
    ldr  w9, [x19, #ST_FW_DENY_IP]
    str  w9, [sp, #96]
    ldr  w9, [x19, #ST_FW_DENY_MASK]
    str  w9, [sp, #100]
    ldr  w9, [x19, #ST_FW_SYN_CAP]
    str  w9, [sp, #112]
    str  wzr, [sp, #116]
    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_denyip
    mov  w3, #11
    bl   json_member_uint
    cbz  w1, 5581f
    tbnz w1, #1, 5584f
    lsr  x9, x0, #32
    cbnz x9, 5584f              // does not fit an IPv4 address: reject instead of truncating
    str  w0, [sp, #96]
    ldr  w9, [sp, #116]
    orr  w9, w9, #2
    str  w9, [sp, #116]
5581:mov x0, x26
    mov  w1, w27
    addr x2, str_jkey_denymask
    mov  w3, #11
    bl   json_member_uint
    cbz  w1, 5582f
    tbnz w1, #1, 5584f
    lsr  x9, x0, #32
    cbnz x9, 5584f
    str  w0, [sp, #100]
    ldr  w9, [sp, #116]
    orr  w9, w9, #4
    str  w9, [sp, #116]
5582:mov x0, x26
    mov  w1, w27
    addr x2, str_jkey_syncap
    mov  w3, #15
    bl   json_member_uint
    cbz  w1, 5583f
    tbnz w1, #1, 5584f
    lsr  x9, x0, #32
    cbnz x9, 5584f
    str  w0, [sp, #112]
    ldr  w9, [sp, #116]
    orr  w9, w9, #1
    str  w9, [sp, #116]
5583:ldr w10, [sp, #116]
    lsr  w10, w10, #1
    mov  w0, #0                 // neither address nor mask supplied: the rule in force is not judged again
    cbz  w10, 5586f
    ldr  w0, [sp, #100]         // deny_mask: 0 (no CIDR rule) or a contiguous prefix of /8 or longer
    cbnz w0, 5586f
    cmp  w10, #1
    b.ne 5586f                  // deny_mask 0 was supplied: the rule is lifted
    ldr  w10, [sp, #96]
    cbnz w10, 5584f             // an address with no mask, supplied or in force, would block nothing
5586:ldr w1, [sp, #112]         // syn_burst_cap
    invoke fw_rule_admit
    cbz  x0, 5584f
    ldr  w9, [sp, #96]
    str  w9, [x19, #ST_FW_DENY_IP]
    ldr  w9, [sp, #100]
    str  w9, [x19, #ST_FW_DENY_MASK]
    ldr  w9, [sp, #116]
    tbz  w9, #0, 5585f
    ldr  w9, [sp, #112]
    str  w9, [x19, #ST_FW_SYN_CAP]
    str  w9, [x19, #ST_FW_SYN_TOKENS]
    b    5585f
5584:addr x0, str_aud_mcp_fw    // rejected: state untouched, audited with 422
    mov  w2, #422
    bl   audit_event
    addr x1, str_err_fw_rule
    b    5699f
5585:mov x9, #1
    bfi  x21, x9, #56, #1
    mov  w0, #(1 << 4)          // /net
    bl   svc_note_change
    addr x0, str_aud_mcp_fw
    mov  w2, #200
    bl   audit_event
    ldr  w0, [sp, #544]
    addr x1, str_aud_mcp_fw
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 5699f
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

560:// adamant_system_power
    mov  x0, x26
    mov  w1, w27
    bl   op_power
    cmp  w0, #200
    b.ne 5699f
    b    5698f

5608:// adamant_ns_walk ("path", optional "op": "read" | "write" | "export_secret")
    add  x4, sp, #384
    mov  w5, #140
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]          // path_len
    add  x4, sp, #320
    mov  w5, #32
    arg  json_member_str, str_jkey_op, 4
    mov  w14, #1                // read
    cbz  w1, 56081f
    add  x0, sp, #320
    addr x1, str_val_read
    bl   str_eq
    mov  w14, #1
    cbnz w0, 56081f
    add  x0, sp, #320
    addr x1, str_val_write
    bl   str_eq
    mov  w14, #2
    cbnz w0, 56081f
    add  x0, sp, #320
    addr x1, str_val_expsec
    bl   str_eq
    mov  w14, #3
    cbz  w0, 569f
56081:str w14, [sp, #100]

    add  x0, sp, #384
    ldr  w1, [sp, #96]
    bl   ns_tree
    stp  w0, w1, [sp, #112]     // tree 1..8 or 0, length of its name with the '/'
    mov  w1, #0
    cmp  w0, #3
    b.ne 56082f
    // /dump/<slot>/web/<path> or /dump/<slot>/kv/<key>: what is inside belongs to /web or /kv as well
    ldr  w9, [sp, #96]
    cmp  w9, #8
    b.lo 56082f
    ldrb w9, [sp, #(384 + 5)]
    ldrb w10, [sp, #(384 + 7)]
    cmp  w9, w10
    b.ne 56082f
    cmp  w9, #'/'
    b.ne 56082f
    add  x0, sp, #(384 + 7)
    ldr  w1, [sp, #96]
    sub  w1, w1, #7
    bl   ns_tree
    mov  w1, w0
56082:str w1, [sp, #120]        // subtree
    ldr  w0, [sp, #112]
    invoke walk_authz_op
    bl   authz_op
    cmp  w0, #200
    b.ne 5620f
    ldr  w9, [sp, #100]
    cmp  w9, #2
    b.ne 56083f
    mov  w0, #50                // op=write needs WRITE besides
    bl   authz_op
    cmp  w0, #200
    b.ne 5620f
56083:ldr w0, [sp, #112]
    cbz  w0, 5607f              // / or no such tree
    cmp  w0, #4
    b.ne 56084f
    add  x0, sp, #384           // the only file of /factotum that can be read is pub; private keys never are
    ldr  w1, [sp, #96]
    addr x2, str_path_facpriv
    mov  w3, #14                // "/factotum/priv"
    cmp  w1, w3
    b.lo 56084f
    mov  w1, w3
    bl   find_substr
    cbz  x0, 56084f
    mov  w9, #3
    str  w9, [sp, #100]
56084:ldr w0, [sp, #112]
    ldr  w1, [sp, #100]
    ldr  x2, [x19, #ST_CALLER_META]
    ubfx x2, x2, #24, #8
    mov  x3, #1
    invoke ns_walk_decide
    cmp  w0, #403
    b.eq 562f
    cmp  w0, #405
    b.eq 561f
    cmp  w0, #200
    b.ne 568f

    ldr  w9, [sp, #112]
    cmp  w9, #1
    b.eq 56091f                 // /web
    cmp  w9, #2
    b.eq 56092f                 // /kv
    cmp  w9, #3
    b.eq 56093f                 // /dump
    addr x9, tbl_walks          // the other trees have few names, and each of them has a meaning
56087:ldrb w10, [x9], #1        // what to show, then the path; 0 ends the table
    cbz  w10, 568f
    str  w10, [sp, #100]
    str  x9, [sp, #104]
    mov  x1, x9
    add  x0, sp, #384
    bl   str_eq
    ldr  x9, [sp, #104]
56088:ldrb w10, [x9], #1
    cbnz w10, 56088b
    cbz  w0, 56087b
    add  x0, x24, #0x60000
    ldr  w9, [sp, #100]
    cmp  w9, #1
    b.eq 56098f                 // /factotum/pub
    cmp  w9, #2
    b.eq 56099f                 // /srv
    cmp  w9, #3
    b.eq 56100f                 // status
    cmp  w9, #4
    b.eq 559b                   // the audit log, as adamant_audit_logs shows it
    addr x1, str_ls_net
    cmp  w9, #5
    b.eq 5698f
    addr x1, str_ls_plumb
    cmp  w9, #6
    b.eq 5698f
    addr x1, str_ls_sys
    b    5698f
56100:mov w1, #0
    bl   format_status_json
    b    570f

5607:// "/": the trees of this credential
    ldr  w9, [sp, #96]
    ldrb w10, [sp, #384]
    cmp  w9, #1
    b.ne 568f
    cmp  w10, #'/'
    b.ne 568f
    ldr  w9, [sp, #100]
    cmp  w9, #1
    b.ne 569f                   // nothing is written there
    add  x0, x24, #0x60000
    addr x1, str_ls_root        // {"ok":true,"path":"/","entries":[
    bl   buf_puts
    ldr  x9, [x19, #ST_CALLER_META]
    ubfx w1, w9, #24, #8
    addr x2, tbl_trees
    addr x3, str_ls_nothing
    bl   format_mask
5606:addr x1, str_ls_end        // ]}
    bl   buf_puts
    b    570f

56091:ldr w9, [sp, #96]        // /web, /web/: the files; /web/<path>: one of them
    cmp  w9, #5
    b.hi 560911f
    add  x0, x24, #0x60000
    bl   format_files_json
    b    570f
560911:ldr w9, [sp, #96]
    ldr  x0, [x19, #ST_WS_BASE]
    mov  x10, #WS_LIVE_COW_OFF
    add  x0, x0, x10
    str  x0, [sp, #104]
    add  x1, sp, #(384 + 4)
    sub  w2, w9, #4
    b    5472b

56092:// /kv, /kv/<prefix>
    ldr  w9, [sp, #96]
    subs w2, w9, #4
    csel w2, w2, wzr, hi
    add  x1, sp, #(384 + 4)
    add  x0, x24, #0x60000
    live_bank x3
    bl   format_kv_scan_json
    b    570f

56093:// A snapshot: its slot has to be in use and its digest right before anything of it is shown
    ldr  w9, [sp, #120]
    cbnz w9, 560931f
    ldr  w9, [sp, #96]          // "/dump", "/dump/": the slots in use; "/dump/N", "/dump/N/": what is in one
    cmp  w9, #8
    b.hi 568f                   // "/dump/N/<what is no tree>"
    cmp  w9, #6
    b.hi 56094f
    add  x0, x24, #0x60000
    addr x1, str_ls_dump        // {"ok":true,"path":"/dump/","entries":[
    bl   buf_puts
    ldr  w1, [x19, #ST_SNAP_MASK]
    addr x2, tbl_slots
    addr x3, str_ls_dump_dir
    bl   format_mask
    b    5606b
56094:ldrb w10, [sp, #(384 + 6)]
    sub  w10, w10, #'0'
    cmp  w10, #7
    b.hi 568f
    cmp  w9, #7
    b.eq 56095f
    ldrb w11, [sp, #(384 + 7)]
    cmp  w11, #'/'
    b.ne 568f
56095:ldr w11, [x19, #ST_SNAP_MASK]
    lsr  w11, w11, w10
    tbz  w11, #0, 568f          // not in use
    strb wzr, [sp, #(384 + 7)]  // "/dump/N"
    add  x0, x24, #0x60000
    addr x1, str_ls_slot        // {"ok":true,"path":"
    bl   buf_puts
    add  x1, sp, #384
    bl   buf_puts
    addr x1, str_ls_slot2       // ","entries":[
    bl   buf_puts
    ldr  x9, [x19, #ST_CALLER_META]
    ubfx w1, w9, #24, #2        // /web and /kv, as far as the credential has them
    addr x2, tbl_trees
    add  x3, sp, #384
    bl   format_mask
    b    5606b
560931:cmp w9, #2
    b.hi 568f
    ldrb w10, [sp, #(384 + 6)]
    sub  w10, w10, #'0'
    cmp  w10, #7
    b.hi 568f
    str  w10, [sp, #112]
    mov  w0, w10
    bl   cow_snapshot_load      // verified, or nothing
    str  x0, [sp, #104]
    cmp  x0, #0
    cset w2, ne
    ldr  w0, [x19, #ST_SNAP_MASK]
    ldr  w1, [sp, #112]
    invoke venti_dump_walk
    cmp  w0, #200
    b.ne 568f
    ldr  w2, [sp, #96]          // "/dump/N" is 7 bytes; "/web/<path>" keeps its '/', "/kv/<key>" does not
    ldr  w9, [sp, #120]
    cmp  w9, #1
    b.ne 560932f
    subs w2, w2, #11
    add  x1, sp, #(384 + 11)
    cmp  w2, #1
    b.hi 5472b
    add  x0, x24, #0x60000      // "/dump/N/web", "/dump/N/web/": its files
    addr x1, str_ls_slot        // {"ok":true,"path":"
    bl   buf_puts
    add  x1, sp, #384
    mov  w2, #11
    bl   buf_putn
    addr x1, str_ls_files       // ","files":[
    bl   buf_puts
    ldr  x1, [sp, #104]
    bl   format_catalog
    str  w1, [sp, #100]
    addr x1, str_kvs_tail       // ],"count":
    bl   buf_puts
    ldr  w1, [sp, #100]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f
560934:add x0, x24, #0x60000   // "/dump/N/kv", "/dump/N/kv/": its records
    add  x1, sp, #384
    mov  w2, #0
    ldr  x3, [sp, #104]
    bl   format_kv_scan_json
    b    570f
560932:subs w2, w2, #11
    b.ls 560934b
    ldr  x0, [sp, #104]
    add  x1, sp, #(384 + 11)
    bl   kv_find_entry
    cbz  x0, 568f
    b    5551b

56098:add x0, x24, #0x60000
    bl   format_factotum_pub_json
    b    570f
56099:add x0, x24, #0x60000
    bl   format_srv_list_json
    b    570f

5609:// adamant_factotum: the machine's keys never leave it. The gate has already applied the row of "op".
    bl   factotum_row
    cbz  w0, 569f               // no such operation
    cmp  w0, #33
    b.eq 56101f
    cmp  w0, #34
    b.eq 56102f
    cmp  w0, #35
    b.eq 56103f
    cmp  w0, #36
    b.eq 56104f
    cmp  w0, #22
    b.ne 562f                   // export_private_key: nobody may

56100:add x0, x24, #0x60000     // "pubkeys", the default
    bl   format_factotum_pub_json
    b    570f

56101:// "sign": attestation signature over a domain prefix and "challenge"
    add  x4, x24, #0x10000
    mov  w5, #512
    arg  json_member_str, str_jkey_chal, 11
    cmp  w1, #1
    b.ne 569f
    str  w0, [sp, #96]
    mov  w2, w0
    mov  w0, #2
    mov  w1, #1
    invoke factotum_decide
    cmp  w0, #200
    b.ne 569f
    add  x0, x24, #0x10000
    ldr  w1, [sp, #96]
    add  x2, sp, #552
    bl   crypto_attest_sign
    cbz  x0, 5664f
    addr x0, str_aud_fac_sig
    mov  w2, #200
    bl   audit_event
    add  x0, x24, #0x60000
    addr x1, str_fac_sig1       // {"ok":true,"alg":"Ed25519","domain":"ADAMANT-ATTEST-v1","ed25519_pub":"
    bl   buf_puts
    mov  x1, #ST_ATT_PUB
    add  x1, x19, x1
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

56102:// "sign_p256_csr": certificate request (PKCS#10 CertificationRequestInfo, DER) for this machine's TLS key
    add  x4, x24, #0x10000
    mov  w5, #2048
    arg  json_member_str, str_jkey_datahex, 10
    cmp  w1, #1
    b.ne 569f
    mov  w1, w0
    add  x0, x24, #0x10000
    add  x2, x24, #0x12000
    bl   hex_decode_bytes
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]
    mov  w2, w0
    mov  w0, #5
    mov  w1, #1
    invoke factotum_decide
    cmp  w0, #200
    b.ne 569f
    add  x0, x24, #0x12000
    ldr  w1, [sp, #96]
    add  x2, x24, #0x14000
    bl   crypto_csr_sign
    str  w0, [sp, #100]         // length of the DER signature, 0 = not such a request
    cmp  w0, #0
    mov  w2, #200
    mov  w9, #422
    csel w2, w9, w2, eq
    addr x0, str_aud_fac_p256
    bl   audit_event
    ldr  w9, [sp, #100]
    addr x1, str_err_csr
    cbz  w9, 5699f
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

56103:// "mint_cap": a seal for another agent ("ns_mask", "rights", optional "ttl_s"). Never more than the caller has itself
    add  x4, sp, #320           // "path": the seal covers what is at or below it and nothing else
    mov  w5, #SEAL_PATH_MAX
    arg  json_member_str, str_jkey_path, 6
    cmp  w1, #2
    addr x9, str_err_mint_path
    b.eq 5633f
    str  w0, [sp, #120]
    str  wzr, [sp, #124]
    cbz  w1, 561030f
    mov  w1, w0
    add  x0, sp, #320
    bl   limit_tree
    addr x9, str_err_mint_path
    cbz  w0, 5633f
    str  w0, [sp, #124]
561030:
    arg  json_member_uint, str_jkey_nsmask, 9
    cmp  w1, #2
    b.eq 569f
    ldr  w10, [sp, #124]        // a path names its tree: ns_mask may say the same and nothing else
    cmp  w10, #0
    mov  w9, #1
    csel w9, w9, w10, eq
    cmp  w1, #0
    csel x0, x9, x0, eq
    cbz  w10, 561032f
    cmp  x0, x10
    addr x9, str_err_mint_path
    b.ne 5633f
561032:
    cmp  x0, #255
    b.hi 569f
    str  w0, [sp, #96]
    arg_uint str_jkey_rights, 8, 1, 569f
    cmp  x0, #511
    b.hi 569f
    str  w0, [sp, #100]
    arg  json_member_uint, str_jkey_ttl, 7
    cmp  w1, #2
    b.eq 569f
    str  wzr, [sp, #104]
    cbz  w1, 561031f
    sub  x9, x0, #1             // 1 .. 2^31 seconds
    lsr  x9, x9, #31
    cbnz x9, 569f
    cbz  x0, 569f
    str  w0, [sp, #104]
    bl   uptime_s
    ldr  w9, [sp, #104]
    add  x9, x9, x0
    lsr  x10, x9, #32
    cbnz x10, 569f
    str  w9, [sp, #104]
561031:ldr w0, [x19, #SVP_CALLER_EXP]
    ldr  w1, [sp, #104]
    invoke cap_child_expiry
    str  w0, [sp, #104]
    ldr  x0, [x19, #ST_CALLER_META]
    ldr  w1, [sp, #100]
    ldr  w2, [sp, #96]
    ldr  x3, [x19, #ST_CAP_EPOCH64]
    invoke cap_child
    str  x0, [sp, #112]
    ldr  w9, [sp, #124]
    cbz  w9, 561033f
    invoke cap_limit
    str  x0, [sp, #112]
    ldr  w1, [sp, #124]
    mov  w2, #1
    invoke cap_limit_ok         // the minter does not have that tree itself
    addr x1, str_err_cap_403
    cbz  x0, 5699f
561033:ldr x0, [sp, #112]
    ldr  w1, [sp, #104]
    add  x2, sp, #384
    add  x3, sp, #320
    ldr  w4, [sp, #120]
    bl   seal_mint
    addr x0, str_aud_fac_mnt
    mov  w2, #200
    bl   audit_event
    add  x0, x24, #0x60000
    addr x1, str_fac_mnt1       // {"ok":true,"token":"
    bl   buf_puts
    add  x1, sp, #384
    bl   buf_puts
    addr x1, str_fac_mnt2       // ","ns_mask":
    bl   buf_puts
    ldrb w1, [sp, #115]
    bl   buf_put_u64
    addr x1, str_fac_mnt3       // ,"rights":
    bl   buf_puts
    ldrh w1, [sp, #112]
    bl   buf_put_u64
    addr x1, str_fac_mnt4       // ,"epoch":
    bl   buf_puts
    ldr  x1, [x19, #ST_CAP_EPOCH64]
    bl   buf_put_u64
    addr x1, str_fac_mnt5       // ,"id":
    bl   buf_puts
    ldr  w1, [x19, #SVP_SERIAL]
    bl   buf_put_u64
    addr x1, str_fac_mnt6       // ,"expires_uptime_s":
    bl   buf_puts
    ldr  w1, [sp, #104]
    bl   buf_put_u64
    ldr  w9, [sp, #120]
    cbz  w9, 561034f
    addr x1, str_you_path       // ,"path":"
    bl   buf_puts
    add  x1, sp, #320
    ldr  w2, [sp, #120]
    bl   buf_putn
    mov  w9, #'"'
    strb w9, [x0], #1
561034:mov w9, #'}'
    strb w9, [x0], #1
    b    570f

56104:// "revoke_all": every seal minted so far stops working at once
    ldr  x0, [x19, #ST_CAP_EPOCH64]
    invoke cap_epoch_next
    cbz  x0, 5664f              // no epoch left: refuse rather than repeat one
    str  x0, [x19, #ST_CAP_EPOCH64]
    addr x0, str_aud_fac_rev
    mov  w2, #200
    bl   audit_event
    add  x0, x24, #0x60000
    addr x1, str_fac_rev1       // {"ok":true,"revoked_all":true,"new_epoch":
    bl   buf_puts
    ldr  x1, [x19, #ST_CAP_EPOCH64]
    bl   buf_put_u64
    mov  w9, #'}'
    strb w9, [x0], #1
    b    570f

5610:// adamant_rcpu_eval: one run of a built-in handler at EL0, nothing deployed ("handler_op", "param", optional
    // "ns_mask", "kv_key", "module_sha256"). A key is read, and by the persisting handlers written, with the caller's rights.
    mov  x0, x26
    mov  w1, w27
    bl   json_has_assertion
    addr x1, str_err_assertion
    cbnz w0, 5699f
    arg_uint str_jkey_nsmask, 9, 255, 569f
    cmp  x0, #255
    b.hi 569f
    mov  w1, w0
    ldr  x0, [x19, #ST_CALLER_META]
    ubfx x0, x0, #24, #8
    mov  w2, #1                 // sandboxed worker: never /net or /sys
    invoke rfork_namespace
    str  w0, [sp, #96]          // worker_ns_mask
    arg_uint str_jkey_hop, 12, 1, 569f
    sub  x9, x0, #1
    cmp  x9, #6
    b.hi 569f
    str  w0, [sp, #100]         // handler_op
    mov  w4, #18
    arg  json_member_uint_n, str_jkey_param, 7
    cmp  w1, #2
    b.eq 569f
    cmp  w1, #0
    csel x0, xzr, x0, eq
    str  x0, [sp, #104]         // param
    add  x2, sp, #552
    bl   module_arg
    cmp  w0, #2
    b.eq 569f
    cbz  w0, 5615f
    ldr  w0, [sp, #100]
    add  x1, sp, #552
    bl   svc_handler_is
    addr x1, str_err_module
    cbz  x0, 5699f
5615:str xzr, [sp, #632]        // value of the key
    str  wzr, [sp, #112]        // 1 = write the result back
    str  wzr, [sp, #124]        // version written
    add  x4, sp, #384
    mov  w5, #63
    arg  json_member_str, str_jkey_kvkey, 8
    cmp  w1, #2
    b.eq 569f
    str  w0, [sp, #120]
    cbz  w0, 5617f
    ldr  w9, [sp, #96]
    tbz  w9, #1, 5616f          // the worker has no /kv
    mov  w0, #15
    bl   authz_op
    cmp  w0, #200
    b.ne 5620f
    ldr  w0, [sp, #100]
    invoke app_op_persists
    str  w0, [sp, #112]
    cbz  w0, 56151f
    mov  w0, #16
    bl   authz_op
    cmp  w0, #200
    b.ne 5620f
56151:ldr x0, [x19, #ST_WS_BASE]
    mov  x9, #WS_LIVE_COW_OFF
    add  x0, x0, x9
    str  x0, [sp, #584]
    add  x1, sp, #384
    ldr  w2, [sp, #120]
    bl   kv_find_entry
    cbz  x0, 5617f
    ldp  w9, w10, [x0, #0x08]
    ldr  x11, [sp, #584]
    mov  x12, #COW_DATA_OFF
    add  x11, x11, x12
    add  x0, x11, w9, uxtw
    add  x1, x0, w10, uxtw
    bl   parse_u64_dec
    str  x0, [sp, #632]
5617:ldr w0, [sp, #100]
    ldr  x1, [sp, #104]
    ldr  x2, [sp, #632]
    mov  w3, #0
    bl   el0_run_handler
    str  x0, [sp, #624]
    cbz  x1, 5618f
    cmp  x1, #3
    mov  w2, #500
    mov  w9, #503
    csel w2, w9, w2, eq
    str  x1, [sp, #104]
    addr x0, str_aud_mcp_rcpu
    bl   audit_event
    ldr  x9, [sp, #104]
    addr x1, str_err_fault
    addr x10, str_err_fuel
    cmp  x9, #2
    csel x1, x10, x1, eq
    addr x10, str_svc_noguard
    cmp  x9, #3
    csel x1, x10, x1, eq
    b    5699f
5618:addr x0, str_aud_mcp_rcpu
    mov  w2, #200
    bl   audit_event
    ldr  w9, [sp, #112]
    cbz  w9, 5619f
    add  x0, sp, #320
    ldr  x1, [sp, #624]
    bl   buf_put_u64
    add  x2, sp, #320
    sub  w3, w0, w2
    add  x0, sp, #384
    ldr  w1, [sp, #120]
    mov  w4, #0
    mov  w5, #0
    addr x6, str_aud_mcp_rcpu
    bl   op_kv_put
    and  w9, w0, #~1            // 200 or 201
    cmp  w9, #200
    b.ne 5699f
    str  w1, [sp, #124]
5619:add x0, x24, #0x60000
    addr x1, str_rcpu_ok1       // {"ok":true,"rfork_ns_mask":
    bl   buf_puts
    ldr  w1, [sp, #96]
    bl   buf_put_u64
    addr x1, str_rcpu_ok2       // ,"result":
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
5616:addr x1, str_err_not_found
    b    5699f

5611:// adamant_plumb ("dst_port", "param")
    arg  json_member_uint, str_jkey_dport, 10
    cmp  w1, #1
    b.ne 569f
    lsr  x9, x0, #16
    cbnz x9, 569f
    str  w0, [sp, #96]
    mov  w4, #18
    arg  json_member_uint_n, str_jkey_param, 7
    cmp  w1, #2
    b.eq 569f
    cmp  w1, #0
    csel x1, xzr, x0, eq
    ldr  w0, [sp, #96]
    bl   svc_plumb
    stp  x0, x1, [sp, #104]
    mov  w2, w0
    addr x0, str_aud_mcp_plumb
    bl   audit_event
    ldp  x0, x1, [sp, #104]
    cmp  w0, #200
    b.eq 56111f
    cbnz x1, 5699f
    addr x1, str_err_fault
    b    5699f
56111:add x0, x24, #0x60000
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

5612:// adamant_kv_scan (optional "prefix")
    add  x4, sp, #384
    mov  w5, #64
    arg  json_member_str, str_jkey_prefix, 8
    cmp  w1, #2
    b.eq 569f
    mov  w2, w0
    add  x0, x24, #0x60000
    add  x1, sp, #384
    live_bank x3
    bl   format_kv_scan_json
    b    570f

5613:// adamant_tls_cert ("cert_list_hex", optional "cert_count", "cert_alg", "commit")
    add  x4, x24, #0x10000
    mov  w5, #12288
    arg  json_member_str, str_jkey_certhex, 15
    cmp  w1, #1
    b.ne 569f
    mov  w1, w0
    add  x0, x24, #0x10000
    add  x2, x24, #0x14000
    bl   hex_decode_bytes
    cmn  x0, #1
    b.eq 569f
    str  w0, [sp, #96]          // raw_len
    arg_uint str_jkey_certcnt, 12, 1, 569f
    cmp  x0, #4
    b.hi 569f
    str  w0, [sp, #100]         // cert_count
    arg_uint str_jkey_certalg, 10, 0, 569f
    cbnz x0, 569f               // the server key is P-256; there is no other
    mov  w0, #1
    ldr  w1, [sp, #96]          // raw_len
    ldr  w2, [sp, #100]         // cert_count
    invoke tls13_cert_chain_admit
    cmp  w0, #200
    b.ne 569f

    // Exact framing of every entry, and a leaf that certifies the key this server signs with. A chain for any other key can
    // never complete a handshake, so it is refused before anything is installed.
    add  x0, x24, #0x14000
    ldr  w1, [sp, #96]
    ldr  w2, [sp, #100]
    bl   crypto_cert_list_check
    cbnz w0, 56136f
    addr x0, str_aud_mcp_tlsc   // nothing installed, recorded with 422
    mov  w2, #422
    bl   audit_event
    addr x1, str_err_tls_leaf
    b    5699f
56136:

    // In force from here on; the commit writes it to the volume (cow_fill_instance). Live is never changed without one.
    add  x0, x19, #ST_TLS_CERT_LIST
    add  x1, x24, #0x14000
    ldr  w2, [sp, #96]
    str  w2, [x19, #ST_TLS_CERT_LIST_LEN]
    bl   mem_copy_bytes
    str  wzr, [x19, #ST_TLS_CERT_ALG]
    ldr  w9, [sp, #100]
    str  w9, [x19, #ST_TLS_CERT_COUNT]
    mov  w9, #1
    str  w9, [x19, #ST_TLS_CERT_CUSTOM]
    bfi  x21, x9, #56, #1       // staged_dirty = 1

    mov  w0, #(1 << 3)          // /factotum
    bl   svc_note_change
    addr x0, str_aud_mcp_tlsc
    mov  w2, #200
    bl   audit_event
    ldr  w0, [sp, #544]
    addr x1, str_aud_mcp_tlsc
    bl   op_commit_flag
    cmp  w0, #200
    b.ne 5699f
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
    b    5483b

5614:// adamant_about (OPEN): the project's documentation
    add  x4, sp, #384
    mov  w5, #48
    arg  json_member_str, str_jkey_topic, 7
    cmp  w1, #2
    b.eq 569f
    add  x0, sp, #384
    bl   select_about_topic_str
    cbnz x1, 5698f
    addr x1, str_err_topic
    b    5699f

5633:mov x1, x9
    b    5699f
561:addr x1, str_err_venti_405
    b    5699f
562:addr x1, str_err_cap_403
    b    5699f
5664:addr x1, str_err_internal
    b    5699f
568:addr x1, str_err_not_found
    b    5699f
5682:addr x1, str_err_not_text
    b    5699f
5681:addr x1, str_err_too_large
    b    5699f
569:addr x1, str_err_bad_args
    b    5699f
5620:bl  authz_err_text         // refused by the matrix
5699:mov w9, #1                 // x1 = JSON text of an error
    str  w9, [sp, #92]
5698:add x0, x24, #0x60000      // x1 = JSON text of the result
    bl   buf_puts

570:add  x10, x24, #0x60000
    sub  w14, w0, w10
    str  w14, [sp, #96]
    // The second escape pass writes 0x20000 below its own source. The bytes it adds must not exceed the
    // distance between the two, and the finished body must stay inside the response window: count first,
    // and answer too_large instead of overtaking the source or leaving the TX slot.
    mov  x0, x10
    mov  w1, w14
    bl   json_escape_extra
    str  x0, [sp, #104]         // bytes the pass will add (scratch slot of the tool arms, dead by now)
    ldr  x0, [sp, #616]
    addr x1, str_mcp_res_open
    bl   buf_puts
    add  x10, x24, #0x60000
    sub  x11, x10, x0           // distance from the write cursor up to the source
    ldr  x15, [sp, #104]
    cmp  x15, x11
    b.hi 5681b
    ldr  w14, [sp, #96]
    sub  x11, x0, x24           // cursor offset in the window
    add  x11, x11, x14          //   + tool text
    add  x11, x11, x15          //   + escapes
    add  x11, x11, #64          //   + closing text
    mov  x12, #HTTP_RESP_MAX
    cmp  x11, x12
    b.hi 5681b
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

// Text of a topic of the public documentation. x0 = its name or the end of its adamant:// address, NUL-terminated.
// x1 = JSON text, or 0: there is no such topic
select_about_topic_str:
    stp  x29, x30, [sp, #-32]!
    str  x0, [sp, #16]
    addr x9, tbl_topics
1:  ldrsw x10, [x9], #4         // where the text is, then the name; 0 ends the table
    mov  x1, #0
    cbz  x10, 9f
    addr x11, tbl_topics
    add  x10, x11, x10
    str  x10, [sp, #24]
    mov  x1, x9
    ldr  x0, [sp, #16]
    mov  x12, x9
2:  ldrb w10, [x12], #1
    cbnz w10, 2b
    add  x12, x12, #3
    bic  x12, x12, #3
    stp  x12, x1, [sp, #-16]!
    bl   str_eq
    ldp  x9, x1, [sp], #16
    cbz  w0, 1b
    ldr  x1, [sp, #24]
9:  ldp  x29, x30, [sp], #32
    ret

.pushsection .rodata.boot,"a"
.balign 4
.macro topic text, name
    .balign 4
    .word \text - tbl_topics
    .asciz "\name"
.endm
tbl_topics:
    topic str_about_overview, ""
    topic str_about_overview, "overview"
    topic str_about_changes, "changes"
    topic str_about_rights, "rights"
    topic str_about_arch, "architecture"
    topic str_about_arch, "plan9"
    topic str_about_security, "security"
    topic str_about_security, "security-proofs"
    topic str_about_protocols, "protocols"
    topic str_about_protocols, "mcp"
    topic str_about_protocols, "acp"
    topic str_about_aws, "aws"
    topic str_about_aws, "aws-quickstart"
    .balign 4
    .word 0
.popsection
.balign 4

580:addr x1, str_rpc_err_405
    b    490b
582:addr x1, str_rpc_err_401
    b    490b
584:addr x1, str_rpc_err_400
    b    490b
5841:mov x9, #400
    bfi  x23, x9, #0, #16
    addr x1, str_rpc_err_id
    b    490b

900:// Malformed HTTP request -> 400 Bad Request
    mov  w0, #400
905:// Refused on its head: w0 = status
    mov  w28, w0
    addr x1, str_err_http_431
    cmp  w0, #431
    b.eq 909f
    addr x1, str_err_http_413
    cmp  w0, #413
    b.eq 909f
    addr x1, str_err_http_505
    cmp  w0, #505
    b.eq 909f
    addr x1, str_err_bad_args
    b    909f
906:mov  w28, #403
    addr x1, str_err_tls
    b    909f
907:mov  w28, #429
    addr x1, str_err_tries
909:str  x1, [sp, #80]
    uxtw x0, w28
    mov  x1, #1
    mov  x2, #1
    ldr  w3, [sp, #768]
    invoke beacon_headers
    mov  x3, x0
    uxtw x0, w28
    mov  x1, #30
    mov  x2, #1
    invoke beacon_reply_pack
    mov  x23, x0
    ldr  x1, [sp, #80]
    b    490b

999:sub  x0, x0, x24
    str  x0, [sp, #80]
    bl   auth_reset_caller      // nothing that runs between requests acts for the last caller
    ldr  x0, [sp, #80]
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

// Classify the Host value of the parsed head (x0 = req_ptr, x2 = scratch64); its syntax was checked by http_host_valid.
// Returns w0: 0 = ip/local/adamant, 1 = baifai.dev, 2 = www.baifai.dev, 3 = foreign host (when mcp_docs_count > 0)
classify_http_host:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x24, x2
    mov  x9, #SVP_HEAD
    add  x9, x19, x9
    ldr  w10, [x9, #HD_HOST]
    ldr  w11, [x9, #HD_HOST_LEN]
    add  x0, x0, w10, uxtw
    add  x10, x0, w11, uxtw
    mov  w11, #0
    ldrb w12, [x0]
    cmp  w12, #'['
    b.eq 7f                     // IPv6 literal
1:  cmp  x0, x10
    b.hs 2f
    ldrb w12, [x0], #1
    cmp  w12, #':'
    b.eq 2f
    cmp  w11, #60
    b.hs 6f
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
    mov  w0, #3                 // foreign Host on baifai.dev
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
    mov  x16, #(1 << 56)        // larger numbers count as this one, which is beyond every file: they never wrap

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
    cmp  x13, x16
    csel x13, x13, x16, lo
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
    cmp  x15, x16
    csel x15, x15, x16, lo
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
    cmp  x13, x16
    csel x13, x13, x16, lo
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

    // 5. One well-formed JSON object without ambiguities, or nothing (-> 400)
    mov  x0, x26
    mov  w1, w27
    bl   json_check
    cbz  w0, 800f

    // Extract top-level JSON-RPC "id" into [sp + 128 .. 159] and "method" into [sp + 160 .. 223]
    mov  x0, x26
    mov  w1, w27
    add  x2, sp, #128
    bl   json_extract_id

    mov  x0, x26
    mov  w1, w27
    addr x2, str_jkey_method
    mov  w3, #8
    add  x4, sp, #160
    mov  w5, #60
    bl   json_extract_str
    cmn  x0, #1
    b.eq 800f

    // Everything else is looked up in the params object: x26, w27 from here on
    add  x9, x26, w27, uxtw
    str  x9, [sp, #88]
    arg  find_json_key, str_jkey_params, 8
    cbnz x0, 161f
    addr x26, str_empty_obj
    mov  w27, #2
    b    162f
161:arg  json_member_object, str_jkey_params, 8
    cbz  x0, 800f
    mov  x26, x0
    ldr  x9, [sp, #88]
    sub  w27, w9, w26
162:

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

17: arg  json_member_object, str_jkey_meta, 7
    cbz  x0, 175f
    add  x9, x26, w27, uxtw
    sub  w1, w9, w0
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

    arg  json_member_object, str_jkey_args, 11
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
    mov  w0, w3
    bl   file_fits
    mov  w9, #507
    mov  w10, #24
    cbz  x0, 890f               // the reply would leave the response buffer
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
str_imds_tail:
    .asciz "\r\nConnection: close\r\n\r\n"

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
str_http_431: .asciz "HTTP/1.1 431 Request Header Fields Too Large\r\n"
str_http_501: .asciz "HTTP/1.1 501 Not Implemented\r\n"
str_http_503: .asciz "HTTP/1.1 503 Service Unavailable\r\n"
str_http_505: .asciz "HTTP/1.1 505 HTTP Version Not Supported\r\n"
str_http_507: .asciz "HTTP/1.1 507 Insufficient Storage\r\n"

str_hdr_server:     .asciz "Server: Beacon/2.1 (Adamant-OS/1.2; BAIFAI; Bare-Metal ARM64 UEFI; 0-C 0-Rust)\r\n"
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

str_hdr_inm:        .asciz "\r\nif-none-match:"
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
str_path_facpriv: .asciz "/factotum/priv"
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
str_q_fault:      .asciz "fault="

str_jkey_id:       .asciz "\"id\""
str_jkey_method:   .asciz "\"method\""
str_jkey_name:     .asciz "\"name\""
str_jkey_meta: .asciz "\"_meta\""
str_jkey_params: .asciz "\"params\""
str_jkey_path:     .asciz "\"path\""
str_jkey_content:  .asciz "\"content\""
str_jkey_source:   .asciz "\"source\""
str_jkey_commit:   .asciz "\"commit\""
str_jkey_csp:      .asciz "\"csp_strict\""
str_jkey_cache:    .asciz "\"cache_mode\""
str_jkey_fw_en:    .asciz "\"firewall_enabled\""
str_jkey_rot:      .asciz "\"rotate_token\""
str_jkey_rot2: .asciz "\"rotate_token_confirm\""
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
str_jkey_module: .asciz "\"module_sha256\""
str_jkey_param:    .asciz "\"param\""
str_jkey_denyip:   .asciz "\"deny_ipv4\""
str_jkey_denymask: .asciz "\"deny_mask\""
str_jkey_syncap:   .asciz "\"syn_burst_cap\""
str_jkey_action:   .asciz "\"action\""
str_jkey_op:       .asciz "\"op\""
str_jkey_chal:     .asciz "\"challenge\""
str_jkey_nsmask:   .asciz "\"ns_mask\""
str_jkey_rights:   .asciz "\"rights\""
str_jkey_ttl: .asciz "\"ttl_s\""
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
str_val_live: .asciz "live"
str_val_write:     .asciz "write"
str_val_read: .asciz "read"
str_val_expsec:    .asciz "export_secret"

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
str_aud_acp_rcpu: .asciz "acp:rcpu_eval"
str_aud_acp_sig:   .asciz "acp:factotum_sign"
str_aud_acp_cmt:   .asciz "acp:commit_merkle"
str_aud_fac_sig:   .asciz "factotum:sign"
str_aud_fac_p256:  .asciz "factotum:sign_p256"
str_aud_fac_mnt:   .asciz "factotum:mint_cap"
str_aud_fac_rev:   .asciz "factotum:revoke_all"
str_aud_mcp_rcpu:  .asciz "mcp:adamant_rcpu_eval"
str_aud_mcp_plumb: .asciz "mcp:adamant_plumb"
str_aud_mcp_tlsc:  .asciz "mcp:adamant_tls_cert"

str_aud_rest_put: .asciz "rest:put_file"
str_aud_rest_del: .asciz "rest:del_file"
str_aud_rest_cfg: .asciz "rest:config"
str_aud_rest_cmt: .asciz "rest:commit"
str_aud_rest_rbk: .asciz "rest:rollback"
str_aud_rest_kvp: .asciz "rest:kv_put"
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

str_st_p1:     .asciz "{\"os\":\"Adamant-OS\",\"version\":\"1.2.0\",\"stability\":\"experimental\""
str_st_p1b:    .asciz ",\"server\":\"Beacon/2.1\",\"arch\":\"arm64\",\"boot\":\"uefi-bare-metal\",\"c_bytes\":0,\"rust_bytes\":0,\"go_bytes\":0,\"gen2_rox_verified\":true,\"tls13_port\":443,\"http_port\":80,\"instance_id\":\""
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
str_st_durable: .asciz ",\"durable\":"
str_st_storage: .asciz ",\"storage\":\""
str_stm_memory:   .asciz "memory"
str_stm_disk:     .asciz "disk"
str_stm_rejected: .asciz "rejected"
str_st_streason: .asciz "\",\"storage_reason\":"
str_st_floor:  .asciz ",\"rollback_floor_pending\":"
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
str_st_handlers: .asciz ",\"service_handlers\":[\""
str_st_cat_open: .asciz ",\"catalog\":["
str_cat_item_p1: .asciz "{\"path\":\""
str_cat_item_p2: .asciz "\",\"bytes\":"
str_cat_item_p3: .asciz ",\"etag\":\""
str_cat_item_p4: .asciz "\"}"
str_quote_rbrack: .asciz "\"]"
str_quote_comma_quote: .asciz "\",\""

str_aud_open: .asciz "{\"ok\":true,\"total_entries\":"
str_aud_head: .asciz ",\"chain_head\":\""
str_aud_supp: .asciz "\",\"denials_not_recorded\":"
str_aud_arr: .asciz ",\"entries\":["
str_aud_e1:   .asciz "{\"seq\":"
str_aud_e2:   .asciz ",\"status\":"
str_aud_e3:   .asciz ",\"hash\":\""
str_aud_e4:   .asciz "\",\"event\":\""
str_aud_e6: .asciz ",\"request\":"
str_aud_e5: .asciz ",\"principal\":"

str_put_ok_p1: .asciz "{\"ok\":true,\"staged\":true,\"bytes\":"
str_put_ok_p2: .asciz ",\"etag\":\""
str_put_ok_p3: .asciz "\",\"committed\":"
str_del_ok:    .asciz "{\"ok\":true,\"deleted\":true}"
str_rollback_ok: .asciz "{\"ok\":true,\"rolled_back\":true,\"dropped\":"
str_snap_c_ok1: .asciz "{\"ok\":true,\"slot\":"
str_kv_ok1:    .asciz "{\"ok\":true,\"version\":"
str_kv_get1:   .asciz "{\"ok\":true,\"found\":true,\"version\":"
str_kv_get2:   .asciz ",\"value\":\""
str_kv_miss:   .asciz "{\"ok\":true,\"found\":false}"
str_svc_dep_ok: .asciz "{\"ok\":true,\"deployed\":true,\"flags\":"
str_svc_ok1:   .asciz "{\"ok\":true,\"service\":\""
str_svc_ok2:   .asciz "\",\"result\":"
str_svc_ok3:   .asciz ",\"kv_version\":"
str_svc_flt1:  .asciz "{\"ok\":false,\"error\":\"worker_fault_isolated\",\"fault_isolations\":"
str_svc_noguard: .asciz "{\"ok\":false,\"error\":\"isolation_not_in_force\",\"isolated\":false,\"status\":503}"
str_fw_ok1:    .asciz "{\"ok\":true,\"firewall_updated\":true,\"drops\":"
str_pwr_ok:    .asciz "{\"ok\":true,\"power_scheduled\":true}"

str_getf_p1:   .asciz "{\"path\":\""
str_getf_p2:   .asciz "\",\"content\":\""

// Reasons of bf_authz_decide, in their order
.balign 4
tbl_authz_err:
    .word str_err_unauth - tbl_authz_err
    .word str_err_tls - tbl_authz_err
    .word str_err_unauth - tbl_authz_err
    .word str_err_boot - tbl_authz_err
    .word str_err_cap_403 - tbl_authz_err
    .word str_err_owner - tbl_authz_err
    .word str_err_not_found - tbl_authz_err     // outside the view: the same answer as for what does not exist
    .word str_err_cap_403 - tbl_authz_err
    .word str_err_dirty - tbl_authz_err
    .word str_err_not_found - tbl_authz_err
    .word str_err_seal_path - tbl_authz_err
str_err_unauth: .asciz "{\"ok\":false,\"error\":\"unauthorized\",\"hint\":\"send Authorization: Bearer <owner token or capability seal> over HTTPS\",\"status\":401}"
str_err_not_found: .asciz "{\"ok\":false,\"error\":\"not_found\",\"hint\":\"nothing of this name is visible to your credential; adamant_ns_walk with path / lists what is\",\"status\":404}"
str_err_seal_path: .asciz "{\"ok\":false,\"error\":\"seal_limited_to_a_path\",\"hint\":\"this operation reaches beyond the one path that this seal covers\",\"status\":403}"
str_err_mint_path: .asciz "{\"ok\":false,\"error\":\"invalid_seal_path\",\"hint\":\"path is /web/... or /kv/... of at most 48 characters; ending in / it covers what is below it, ending in * every name that starts like this, else one name; leave ns_mask out\",\"status\":400}"
str_err_etag: .asciz "{\"ok\":false,\"error\":\"etag_mismatch\",\"hint\":\"the file is not the version that if_etag names; read it again\",\"status\":409}"
str_err_conflict1: .asciz "{\"ok\":false,\"error\":\"draft_conflict\",\"path\":\""
str_err_conflict2: .asciz "\",\"hint\":\"this file changed after you drafted it; read the live file, then store your version again with if_etag set to the live ETag, or drop your draft with adamant_rollback and path\",\"committed\":false,\"status\":409}"
str_err_edit_none: .asciz "{\"ok\":false,\"error\":\"old_text_not_found\",\"hint\":\"old has to be in the file exactly, with the same spaces and line ends; read the file again\",\"status\":409}"
str_err_edit_many: .asciz "{\"ok\":false,\"error\":\"old_text_not_unique\",\"places\":"
str_err_edit_many2: .asciz ",\"hint\":\"nothing was changed; give more of the text around the place, or all: true\",\"status\":409}"
str_err_topic: .asciz "{\"ok\":false,\"error\":\"unknown_topic\",\"topics\":[\"overview\",\"changes\",\"rights\",\"architecture\",\"security\",\"protocols\",\"aws\"],\"status\":404}"
str_err_drafts: .asciz "{\"ok\":false,\"error\":\"drafts_of_others\",\"hint\":\"a restart drops the drafts of others, which adamant_list_files shows with source staged; let them commit first, or repeat with discard_drafts true (needs COMMIT (8) and ADMIN (64) on /web)\",\"status\":409}"
str_err_arg1: .asciz "{\"ok\":false,\"error\":\"unknown_argument\",\"argument\":"
str_err_arg2: .asciz ",\"accepted\":["
str_err_arg3: .asciz "],\"hint\":\"nothing was done\",\"status\":400}"
str_dr_open: .asciz "{\"ok\":true,\"source\":\"staged\",\"files\":["
str_dr_change: .asciz "\",\"change\":\""
str_dr_add: .asciz "add"
str_dr_edit: .asciz "edit"
str_dr_delete: .asciz "delete"
str_dr_principal: .asciz "\",\"principal\":"
str_dr_yours: .asciz ",\"yours\":"
str_dr_conflict: .asciz ",\"conflict\":"
str_fl_open: .asciz "{\"ok\":true,\"source\":\"live\",\"generation\":"
str_fl_files: .asciz ",\"files\":["
str_ls_root: .asciz "{\"ok\":true,\"path\":\"/\",\"entries\":["
str_ls_dump: .asciz "{\"ok\":true,\"path\":\"/dump\",\"entries\":["
str_ls_slot: .asciz "{\"ok\":true,\"path\":\""
str_ls_slot2: .asciz "\",\"entries\":["
str_ls_files: .asciz "\",\"files\":["
str_ls_end: .asciz "]}"
str_ls_dump_dir: .asciz "/dump/"
str_ls_nothing: .asciz ""
str_ls_net: .asciz "{\"ok\":true,\"path\":\"/net\",\"entries\":[\"/net/status\"]}"
str_ls_plumb: .asciz "{\"ok\":true,\"path\":\"/plumb\",\"entries\":[],\"hint\":\"adamant_plumb sends an event to a service\"}"
str_ls_sys: .asciz "{\"ok\":true,\"path\":\"/sys\",\"entries\":[\"/sys/audit\",\"/sys/status\"]}"
str_snap_r_ok: .asciz "{\"ok\":true,\"restored\":"
str_snap_r_own: .asciz ",\"your_drafts\":"
str_cmt_ok: .asciz "{\"ok\":true,\"published\":"
str_del_ok2: .asciz "{\"ok\":true,\"deleted\":true,\"committed\":"
str_edit_ok: .asciz "{\"ok\":true,\"staged\":true,\"replaced\":"
str_edit_ok2: .asciz ",\"bytes\":"
str_aud_web: .asciz " /web"
str_aud_key: .asciz " /kv/"
str_aud_cut: .asciz "..."
str_aud_mcp_edit: .asciz "mcp:adamant_edit_file"
str_you_open: .asciz ",\"you\":{\"principal\":"
str_you_cred: .asciz ",\"credential\":\""
str_you_owner: .asciz "owner"
str_you_seal: .asciz "seal"
str_you_boot: .asciz "bootstrap"
str_you_rights: .asciz "\",\"rights\":"
str_you_names: .asciz ",\"may\":["
str_you_mask: .asciz "],\"ns_mask\":"
str_you_trees: .asciz ",\"trees\":["
str_you_path: .asciz ",\"path\":\""
str_you_uptime: .asciz ",\"uptime_s\":"
str_you_drafts: .asciz ",\"drafts\":"
str_you_others: .asciz "},\"drafts_of_others\":"
str_init_owner: .asciz " You are the owner, principal 1: every tool is open to you."
str_init_seal: .asciz " You are principal "
str_init_seal2: .asciz ", a capability seal: tools/list shows the tools that your rights open."
str_init_path: .asciz ", limited to "
str_jkey_ifetag: .asciz "\"if_etag\""
str_jkey_principal: .asciz "\"principal\""
str_jkey_old: .asciz "\"old\""
str_jkey_new: .asciz "\"new\""
str_jkey_all: .asciz "\"all\""
str_jkey_discard: .asciz "\"discard_drafts\""
str_tsuf_edit: .asciz "edit_file"
str_tsuf_search: .asciz "search"
str_jkey_text: .asciz "\"text\""
str_jkey_full: .asciz "\"full\""
str_err_too_large: .asciz "{\"ok\":false,\"error\":\"response_too_large\",\"status\":507}"
str_err_not_text: .asciz "{\"ok\":false,\"error\":\"not_text\",\"hint\":\"JSON cannot hold this file; fetch it with GET\",\"status\":415}"
str_err_bad_put:   .asciz "{\"ok\":false,\"error\":\"invalid_path\",\"hint\":\"a site path starts with / and has 2 to 124 printable characters without .. // ? # and backslash; /mcp, /api, /_adamant and /_baifai are taken\",\"status\":400}"
str_err_commit: .asciz "{\"ok\":false,\"error\":\"commit_failed\",\"staged\":true,\"committed\":false,\"status\":507}"
str_err_bad_args: .asciz "{\"ok\":false,\"error\":\"invalid_arguments\",\"hint\":\"a required argument is missing, or one has the wrong type, is too long or out of range; tools/list has the schema\",\"status\":400}"
str_err_cas_409:   .asciz "{\"ok\":false,\"error\":\"cas_version_conflict\",\"status\":409}"
str_err_cfg: .asciz "{\"ok\":false,\"error\":\"config_rejected\",\"hint\":\"rotate_token and rotate_token_confirm have to be the same new token of 20..95 printable ASCII characters without spaces, not the current one and not shaped like a capability seal or a bootstrap token; acme_token and acme_key_auth belong together; cache_mode is 0..3; there is no disk_enc\",\"status\":422}"
str_err_cap_403:   .asciz "{\"ok\":false,\"error\":\"forbidden_by_factotum_or_capability_rights\",\"hint\":\"your credential lacks a right for this; you in adamant_status shows what it has\",\"status\":403}"
str_err_venti_405: .asciz "{\"ok\":false,\"error\":\"immutable_venti_dump_tree\",\"status\":405}"
str_err_fw_rule:   .asciz "{\"ok\":false,\"error\":\"firewall_rule_rejected\",\"hint\":\"deny_ipv4, deny_mask and syn_burst_cap must be plain integers; a new deny_ipv4 needs a deny_mask; deny_mask must be 0 or a contiguous prefix of /8 or longer; syn_burst_cap must be 16..65535\",\"status\":422}"
str_err_http_505: .asciz "{\"ok\":false,\"error\":\"http_version_not_supported\",\"status\":505}"
str_err_http_413: .asciz "{\"ok\":false,\"error\":\"request_too_large\",\"status\":413}"
str_err_http_431: .asciz "{\"ok\":false,\"error\":\"request_header_too_large\",\"status\":431}"
str_err_tries: .asciz "{\"ok\":false,\"error\":\"too_many_attempts\",\"hint\":\"wait before trying another credential\",\"status\":429}"
str_err_dirty: .asciz "{\"ok\":false,\"error\":\"uncommitted_changes_outside_scope\",\"hint\":\"keys, services or settings outside the trees of this seal are not committed yet; somebody who has those trees, or the owner, has to commit them first\",\"status\":403}"
str_err_owner: .asciz "{\"ok\":false,\"error\":\"owner_token_required\",\"status\":403}"
str_err_boot: .asciz "{\"ok\":false,\"error\":\"bootstrap_token_only_rotates\",\"hint\":\"the bootstrap token can only install the owner token: rotate_token and rotate_token_confirm, optionally commit\",\"status\":401}"
str_err_tls: .asciz "{\"ok\":false,\"error\":\"tls_required\",\"hint\":\"credentials and control requests are accepted over HTTPS only; replace a credential that was sent in cleartext\",\"status\":403}"
str_err_internal: .asciz "{\"ok\":false,\"error\":\"internal_error\",\"status\":500}"
str_err_csr: .asciz "{\"ok\":false,\"error\":\"not_a_certificate_request_for_this_key\",\"hint\":\"data_hex has to be the DER CertificationRequestInfo of a PKCS#10 request for the P-256 key of this machine\",\"status\":422}"
str_err_no_plumb: .asciz "{\"ok\":false,\"error\":\"service_does_not_accept_plumbed_events\",\"status\":403}"
str_err_plumb_rights: .asciz "{\"ok\":false,\"error\":\"plumb_sender_lacks_service_rights\",\"status\":403}"
str_err_kv_write: .asciz "{\"ok\":false,\"error\":\"kv_write_failed\",\"hint\":\"the handler ran but its result could not be stored\",\"status\":507}"
str_err_fuel: .asciz "{\"ok\":false,\"error\":\"out_of_fuel\",\"hint\":\"the handler was stopped at its instruction limit\",\"status\":500}"
str_err_fault: .asciz "{\"ok\":false,\"error\":\"worker_fault_isolated\",\"status\":500}"
str_err_assertion: .asciz "{\"ok\":false,\"error\":\"unverifiable_assertion\",\"hint\":\"bf2_valid, proven_total, forbidden_effect and sig_valid are not accepted: name the code with module_sha256\",\"status\":400}"
str_err_module: .asciz "{\"ok\":false,\"error\":\"module_digest_mismatch\",\"hint\":\"module_sha256 has to be the digest that adamant_status lists for this handler_op in service_handlers\",\"status\":422}"
str_err_ab: .asciz "{\"ok\":false,\"error\":\"ab_upgrade_unsupported\",\"hint\":\"this system cannot verify an operating system image; replace the image from the cloud account or the disk\",\"status\":501}"
str_err_quota: .asciz "{\"ok\":false,\"error\":\"quota_exceeded\",\"status\":507}"
str_err_restore: .asciz "{\"ok\":false,\"error\":\"snapshot_restore_failed\",\"hint\":\"the snapshot does not verify or the restored state could not be committed\",\"committed\":false,\"status\":507}"
str_err_rotate: .asciz "{\"ok\":false,\"error\":\"commit_failed\",\"hint\":\"the new token is not in force; the credential used for this request stays valid\",\"committed\":false,\"status\":507}"
str_err_storage: .asciz "{\"ok\":false,\"error\":\"storage_unavailable\",\"staged\":true,\"committed\":false,\"status\":503}"

str_fac_pub1:    .asciz "{\"ok\":true,\"enclave\":\"factotum\",\"private_key_exportable\":false,\"cap_epoch\":"
str_fac_pub2:    .asciz ",\"ed25519_pub\":\""
str_fac_pub3:    .asciz "\",\"tls_spki_sha256\":\""
str_fac_pub4:    .asciz "\",\"p256_pub\":\""
str_fac_pub5:    .asciz "\",\"tls_cert_custom\":"
str_fac_pub6:    .asciz ",\"tls_cert_count\":"
str_fac_sig1: .asciz "{\"ok\":true,\"alg\":\"Ed25519\",\"domain\":\"ADAMANT-ATTEST-v1\",\"ed25519_pub\":\""
str_fac_sig2:    .asciz "\",\"signature\":\""
str_fac_p256_1:  .asciz "{\"ok\":true,\"alg\":\"ECDSA_P256_SHA256\",\"p256_pub\":\""
str_fac_p256_2:  .asciz "\",\"signature_der\":\""
str_tlsc_ok1:    .asciz "{\"ok\":true,\"tls_cert_custom\":true,\"cert_count\":"
str_tlsc_ok2:    .asciz ",\"cert_list_bytes\":"
str_tlsc_ok3:    .asciz ",\"committed\":"
str_err_tls_leaf: .asciz "{\"ok\":false,\"error\":\"tls_leaf_key_mismatch\",\"hint\":\"the first certificate must contain the public key this server signs TLS handshakes with\",\"status\":422}"
str_fac_mnt1: .asciz "{\"ok\":true,\"token\":\""
str_fac_mnt2:  .asciz "\",\"ns_mask\":"
str_fac_mnt3:  .asciz ",\"rights\":"
str_fac_mnt4:  .asciz ",\"epoch\":"
str_fac_mnt6: .asciz ",\"expires_uptime_s\":"
str_fac_mnt5: .asciz ",\"id\":"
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
str_srv_p6: .asciz ",\"flags\":"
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
    .asciz "{\"os\":\"Adamant-OS\",\"version\":\"1.2.0\",\"stability\":\"experimental\",\"paradigm\":\"by-ai-for-ai-zero-shell\",\"repository\":\"https://github.com/tommac/adamant\",\"documentation\":\"https://baifai.dev/adamant/\",\"shell\":null,\"ssh_port\":null,\"server\":\"Beacon/2.1\",\"language\":\"BAIFAI\",\"c_bytes\":0,\"rust_bytes\":0,\"go_bytes\":0,\"tls13\":{\"port\":443,\"cipher\":\"TLS_CHACHA20_POLY1305_SHA256\",\"kex\":\"X25519\",\"sig\":\"ECDSA-P256-SHA256\",\"alpn\":[\"http/1.1\"]},\"acp_binary\":{\"endpoint\":\"/_acp\",\"frame_bytes\":64,\"magic\":\"ADMNTACP\"},\"mcp\":{\"endpoint\":\"/mcp\",\"transport\":\"streamable-http\",\"protocolVersion\":\"2025-03-26\",\"tools\":25,\"public_open_mcp\":{\"auth_required\":false,\"over_http_port_80\":[\"adamant_about\"],\"tools\":[\"adamant_about\",\"adamant_status\"],\"resources\":[\"adamant://overview\",\"adamant://aws-quickstart\",\"adamant://architecture\",\"adamant://security-proofs\",\"adamant://protocols\"]},\"auth\":\"HTTPS only: owner token or capability seal cap_<32 hex>_<32 hex> for OS control; none for adamant_about and adamant_status\"},\"plan9_namespaces\":[\"/web\",\"/kv\",\"/dump\",\"/factotum\",\"/net\",\"/srv\",\"/plumb\",\"/sys\"],\"metrics\":\"/metrics\"}\n"

str_disc_llms:
    .asciz "# Adamant OS 1.2 — AI-Native Zero-Shell Operating System (BAIFAI policy, AArch64 assembly, 0B C, 0B Rust)\n\nEXPERIMENTAL: research software. Do not use for production workloads or sensitive data.\n\nProject Page: https://baifai.dev/adamant/\nGitHub Repository: https://github.com/tommac/adamant\nOpen Public MCP Endpoint (no token needed for project info & live hardware status): https://adamant.baifai.dev/mcp\n\nNo SSH, no PTY, no human shell. Any MCP client can connect without a credential to `/mcp` over HTTPS to read `adamant_about` (topics: `overview`, `changes`, `rights`, `aws`, `architecture`, `security`, `protocols`), `adamant_status`, and MCP resources (`adamant://overview`, `adamant://aws-quickstart`, `adamant://architecture`, `adamant://security-proofs`, `adamant://protocols`). Port 80 serves the public site, ACME HTTP-01, discovery and `adamant_about` only; a request with a credential is refused there. A new instance prints a one-time bootstrap token and its TLS key hash on the serial console; that token can only install the owner token. Authorized operator agents authenticate with Factotum capability seals (`Authorization: Bearer cap_<32 hex>_<32 hex>`) scoped to private `rfork` namespaces (`/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, `/sys`) or 64-byte binary `ADMNTACP` frames (`POST /_acp`).\n"

str_rpc_open:    .asciz "{\"jsonrpc\":\"2.0\",\"id\":"
str_rpc_res_key: .asciz ",\"result\":"
str_empty_obj:   .asciz "{}"
str_mcp_res_open:.asciz "{\"content\":[{\"type\":\"text\",\"text\":\""
str_mcp_res_mid: .asciz "\"}],\"isError\":"

str_mcp_init_res:
    .asciz "{\"protocolVersion\":\"2025-03-26\",\"capabilities\":{\"tools\":{\"listChanged\":false},\"resources\":{\"subscribe\":false,\"listChanged\":false}},\"serverInfo\":{\"name\":\"adamant-os-beacon\",\"version\":\"1.2.0\"},\"instructions\":\"This is an Adamant OS machine: one name space of text paths, /web files, /kv records, /srv services, /dump snapshots, /factotum keys, /net, /plumb and /sys. A file that you change is your own draft until adamant_commit publishes your drafts and nobody else's. adamant_status shows under you what your credential may do; adamant_about has the topics overview, changes and rights."

str_mcp_pub_tools_res:
    .ascii "{\"tools\":["
    .ascii "{\"name\":\"adamant_about\",\"description\":\"What this machine is and how to work with it. Topics: overview, changes (drafts, commits, several agents), rights (seals, trees, paths), architecture, security, protocols, aws. No credential needed.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"topic\":{\"type\":\"string\",\"enum\":[\"overview\",\"changes\",\"rights\",\"architecture\",\"security\",\"protocols\",\"aws\"]}}}},"
    .asciz "{\"name\":\"adamant_status\",\"description\":\"State of the machine: generation, Merkle root, counts of files, records, services and snapshots, storage, and service_handlers. No credential needed over HTTPS.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}}]}"

str_mcp_clear_tools_res:
    .ascii "{\"tools\":["
    .asciz "{\"name\":\"adamant_about\",\"description\":\"What this machine is and how to work with it. Topics: overview, changes (drafts, commits, several agents), rights (seals, trees, paths), architecture, security, protocols, aws. No credential needed.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"topic\":{\"type\":\"string\",\"enum\":[\"overview\",\"changes\",\"rights\",\"architecture\",\"security\",\"protocols\",\"aws\"]}}}}]}"

str_mcp_res_list:
    .ascii "{\"resources\":["
    .ascii "{\"uri\":\"adamant://overview\",\"name\":\"Adamant OS Overview & Links\",\"description\":\"What Adamant OS is, 0B C / 0B Rust BAIFAI architecture, live links and open GitHub repo.\",\"mimeType\":\"application/json\"},"
    .ascii "{\"uri\":\"adamant://aws-quickstart\",\"name\":\"Start an Adamant Instance on AWS\",\"description\":\"deploy_ec2.py launch, CloudFormation stack, zero-key-export Let's Encrypt HTTPS and MCP agent setup.\",\"mimeType\":\"application/json\"},"
    .ascii "{\"uri\":\"adamant://architecture\",\"name\":\"Zero-Shell Namespace Architecture\",\"description\":\"Factotum enclave (403), rfork capability seals (404), Merkle CoW FS/KV DB, Venti /dump (405) and digest-bound services.\",\"mimeType\":\"application/json\"},"
    .ascii "{\"uri\":\"adamant://security-proofs\",\"name\":\"Lean 4 Proofs, W^X MMU & Native TLS 1.3\",\"description\":\"What Lean 4 checks and what it does not, what emulation and the adversarial suite cover, and what only hardware can show.\",\"mimeType\":\"application/json\"},"
    .asciz "{\"uri\":\"adamant://protocols\",\"name\":\"Binary ACP & 25-Tool MCP Control Planes\",\"description\":\"64-byte ADMNTACP binary frame layout (POST /_acp) and full 25-tool MCP tool catalog (POST /mcp).\",\"mimeType\":\"application/json\"}]}"

str_about_changes:
    .ascii "{\"topic\":\"changes\","
    .ascii "\"title\":\"Drafts, Commits and Several Agents on One Machine\","
    .ascii "\"files\":\"adamant_put_file, adamant_edit_file and adamant_delete_file change nothing that others see: they make a draft that belongs to you. adamant_list_files with source staged lists all drafts with their authors, adamant_get_file with source staged reads yours, and with principal somebody else's.\","
    .ascii "\"commit\":\"adamant_commit, or commit: true on a writing tool, publishes all your drafts in one step, or none of them, and nobody else's. The answer names the published files and the records that became durable, with their authors. It is durable when durable is true.\","
    .ascii "\"conflicts\":\"A draft remembers the version of the file that it was made from. When somebody published another version meanwhile, commit answers 409 draft_conflict with the path and changes nothing. Read the live file, store your version again with if_etag set to its ETag, or drop the draft with adamant_rollback and path.\","
    .ascii "\"undo\":\"adamant_rollback drops your drafts, or with path one of them. What is committed is undone by writing the old text again, which adamant_get_file shows before you change it, or with a snapshot: adamant_snapshot_create before, adamant_snapshot_restore after. Restoring returns the whole machine and needs COMMIT and ADMIN on /web, /kv, /dump and /srv; without them it is not in your tools.\","
    .ascii "\"find\":\"adamant_search shows every line of the site that contains a text, so that you need not read the files. adamant_edit_file then replaces it.\","
    .ascii "\"keys\":\"adamant_kv_put is in force for everybody at once; there are no drafts of records. Use cas_mode 1 with expected_version, so that you do not overwrite a change that you have not seen. Until a commit adamant_kv_get and adamant_kv_scan show uncommitted_by, the author. A commit by anybody who may commit /kv makes all records durable. The same holds for services and settings.\","
    .ascii "\"restart\":\"A restart drops drafts and records that were not committed. adamant_system_power refuses while others have drafts.\","
    .asciz "\"handover\":\"Leave notes for the next agent in a record, for example notes/<name>. adamant_audit_logs says who did what to which path.\"}"

str_about_rights:
    .ascii "{\"topic\":\"rights\","
    .ascii "\"title\":\"Credentials: What Yours Opens and How to Pass On Less\","
    .ascii "\"yours\":\"adamant_status shows under you: principal, rights, trees, path and expiry (compare expires_uptime_s with uptime_s; 0 is never). tools/list shows the tools that they open.\","
    .ascii "\"rights\":{\"READ\":1,\"WRITE\":2,\"EXEC\":4,\"COMMIT\":8,\"BIND\":16,\"CONNECT\":32,\"ADMIN\":64,\"UPGRADE\":128,\"SIGN\":256},"
    .ascii "\"ns_mask\":{\"/web\":1,\"/kv\":2,\"/dump\":4,\"/factotum\":8,\"/net\":16,\"/srv\":32,\"/plumb\":64,\"/sys\":128},"
    .ascii "\"seals\":\"adamant_factotum with op mint_cap makes a seal for another agent: rights and ns_mask are sums of the numbers above, ttl_s its life in seconds. It never has more rights, trees or time than you. Send it as Authorization: Bearer <token>.\","
    .ascii "\"path\":\"mint_cap with path instead of ns_mask limits a seal to one part of /web or /kv: /kv/orders/ is everything below, /kv/order-* every key that starts like this, /web/index.html one file. The path is part of the token and is signed. For such a seal other names do not exist, and tools that compare no names refuse it.\","
    .ascii "\"answers\":\"404 is what does not exist or lies outside your trees or path: the two look the same. 403 means that the tree is yours and a right is missing. 401 means that the credential is missing, wrong, expired or revoked.\","
    .asciz "\"examples\":{\"edit and publish the site for an hour\":{\"op\":\"mint_cap\",\"ns_mask\":1,\"rights\":11,\"ttl_s\":3600},\"one table of records\":{\"op\":\"mint_cap\",\"path\":\"/kv/orders/\",\"rights\":11},\"read everything\":{\"op\":\"mint_cap\",\"ns_mask\":255,\"rights\":1}}}"

str_about_overview:
    .ascii "{\"topic\":\"overview\",\"project\":\"Adamant OS 1.2\",\"stability\":\"experimental; not for production workloads or sensitive data\",\"tagline\":\"Zero-shell bare-metal ARM64 cloud operating system and Native TLS 1.3 Beacon runtime written in BAIFAI for AWS Graviton (By AI, For AI)\","
    .ascii "\"purity\":{\"c_bytes\":0,\"rust_bytes\":0,\"go_bytes\":0,\"linux_bytes\":0,\"shell\":null,\"ssh_port_22\":false},"
    .ascii "\"links\":{\"project_page\":\"https://baifai.dev/adamant/\",\"github\":\"https://github.com/tommac/adamant\",\"release\":\"https://github.com/tommac/adamant/releases\",\"live_graviton_node\":\"https://adamant.baifai.dev/\",\"open_mcp\":\"https://adamant.baifai.dev/mcp\",\"baifai_language\":\"https://baifai.dev/\"},"
    .ascii "\"summary\":\"Adamant removes sshd (:22), /bin/sh and POSIX userland. Humans consume websites, APIs and ACID KV database capsules served by Beacon over Native TLS 1.3 (:443), while authorized AI agents operate, monitor and self-heal the machine through 64-byte binary ADMNTACP frames (/_acp) and a 25-tool synthetic namespace MCP portal (/mcp).\","
    .asciz "\"available_topics\":[\"overview\",\"changes\",\"rights\",\"architecture\",\"security\",\"protocols\",\"aws\"],\"tip\":\"To work on this machine read changes and rights. adamant_status shows its state and, with a credential, what you may do.\"}"

str_about_aws:
    .ascii "{\"topic\":\"aws\",\"title\":\"Start Your Own Adamant OS Instance on AWS Graviton\",\"stability\":\"experimental; use a non-production AWS account and terminate the instance when finished\","
    .ascii "\"prerequisites\":\"Python 3.10+, the openssl program and AWS CLI v2 (ec2:* and ebs:StartSnapshot/PutSnapshotBlock/CompleteSnapshot/ListSnapshotBlocks/GetSnapshotBlock). deploy_ec2.py uploads only a release whose SHA-256 is written in it, or, with --allow-local-build, an image you built that passes tools/release_gate.py.\","
    .ascii "\"option_a_command_line\":\"git clone https://github.com/tommac/adamant.git && cd adamant && make verify && python3 cloud/aws/deploy_ec2.py --region us-east-1 launch --allow-local-build --admin-cidr <YOUR_ADDRESS>/32 --vpc-id <VPC_ID> --subnet-id <SUBNET_ID> (reads the machine's TLS key and one-time bootstrap token from the serial console and replaces the token by an owner token in a private file)\","
    .ascii "\"option_b_cloudformation\":\"aws cloudformation create-stack --region us-east-1 --stack-name my-adamant-os --template-body file://cloud/aws/marketplace/cloudformation.yaml --parameters ParameterKey=AdamantAmiId,ParameterValue=<ami-id> ParameterKey=InstanceType,ParameterValue=t4g.nano ParameterKey=VpcId,ParameterValue=<vpc-id> ParameterKey=SubnetId,ParameterValue=<subnet-id> ParameterKey=AgentControlCidr,ParameterValue=<YOUR_ADDRESS>/32 (then run the command in the stack output ClaimCommand)\","
    .ascii "\"custom_domain_letsencrypt\":\"Point a DNS A record (os.example.com -> <PUBLIC_IP>) and run: python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> --token-file ~/.config/adamant/tokens/<PUBLIC_IP>_443 acme-issue --domain os.example.com (Factotum signs the ECDSA P-256 request on the machine; no interface returns the private key; the CA has to reach port 80).\","
    .asciz "\"connect_operator_agent\":\"Mint a seal for /web only: python3 tools/adamantctl.py --endpoint https://os.example.com --token-file <OWNER_TOKEN_FILE> factotum mint_cap --ns-mask 1 --rights 11. Give it to the agent in its environment, never in a command line, and name it in .mcp.json: {\\\"type\\\":\\\"http\\\",\\\"url\\\":\\\"https://os.example.com/mcp\\\",\\\"headers\\\":{\\\"Authorization\\\":\\\"Bearer ${ADAMANT_AGENT_SEAL}\\\"}}\"}"

str_about_arch:
    .ascii "{\"topic\":\"architecture\",\"title\":\"Ideas Adapted from Plan 9 and 9front for Autonomous AI Agents\","
    .ascii "\"notice\":\"Independent project: not affiliated with or endorsed by the Plan 9 Foundation or 9front, and not a compatible implementation (no 9P). Plan 9 is a registered trademark of the Plan 9 Foundation.\","
    .ascii "\"synthetic_namespaces\":[\"/web (bit 0: Merkle CoW static & dynamic routes)\",\"/kv (bit 1: ACID Compare-And-Swap 409 KV database)\",\"/dump (bit 2: 8 Venti immutable 405 time-travel snapshots /dump/0..7/*)\",\"/factotum (bit 3: hardware-seeded P-256, Ed25519 & X25519 key enclave; raw key export answers 403; signatures only over a domain-separated challenge or a certificate request for the machine's own key)\",\"/net (bit 4: polling Nitro ENA dual-stack IPv4/IPv6 + CIDR/SYN token-bucket firewall)\",\"/srv (bit 5: /api/* services bound to built-in handlers by the SHA-256 of their code; private unless deployed public)\",\"/plumb (bit 6: typed semantic event routing to /srv ports)\",\"/sys (bit 7: 4-level W^X MMU telemetry, hash-chained audit ledger & ~3s ARM PSCI HVC #0 hardware reboot)\"],"
    .asciz "\"rfork_capability_seals\":\"Admin agents mint attenuated bearer seals cap_<32 hex: capability word, serial, expiry>_<32 hex: tag>. The tag is HMAC-SHA-256 truncated to 128 bits under a random key that never leaves the machine and changes at every boot, over the capability word (kind, scope, namespaces, rights), its serial, its expiry and a 64-bit epoch. A seal never has more rights, namespaces or time than the one that minted it, and it can be limited to one path of /web or /kv, which then follows the tag and is under it. A tree outside its namespaces answers 404 rather than 403, and revoke_all moves to the next epoch, which ends every seal at once.\"}"

str_about_security:
    .ascii "{\"topic\":\"security\",\"title\":\"What Is Proven, What Is Tested, and What Only Hardware Shows\","
    .ascii "\"tier_1_formal_proofs\":\"The BAIFAI functions (policy decisions and single steps of cryptography: straight-line code over 64-bit integers) are compiled by the self-hosted compiler rebuilt.bf (4542965b...) and pass its totality check. For each of them Lean 4 (v4.37.1) checks that its machine code computes what its source says. That is less than half of the executable bytes. The rest (HTTP and JSON parsing, TLS, multi-round cryptography, TCP/IP, drivers, storage, MMU setup) is handwritten AArch64 assembly: tested, not proven, and without an independent audit. A theorem about a function says nothing about the code that calls it. The numbers of each build are in proof/build_record.json in the repository.\","
    .ascii "\"tier_2_emulation\":\"The whole image boots in a simulated machine, on Unicorn and on a real EL1 virtual CPU, with page permissions enforced, OpenSSL as TLS 1.3 client and storage kept across reboots. An adversarial suite (tests/security) adds forged volumes, lying devices, malformed TCP, TLS and HTTP, and every operation of every interface with every missing right.\","
    .asciz "\"tier_3_hardware\":\"cloud/aws/deploy_ec2.py verify-live qualifies one image on AWS Graviton and names its SHA-256 in the record; cloud/aws/live_qualification.json in the repository is the record of an earlier image. Only hardware can show that the firmware keeps its variables, that the disk honours Flush, and how DMA, the entropy source and device resets behave.\"}"

str_about_protocols:
    .ascii "{\"topic\":\"protocols\",\"transport\":\"HTTPS only; port 80 serves the public site, discovery and adamant_about\",\"acp_binary\":{\"endpoint\":\"POST /_acp\",\"frame_bytes\":64,\"magic\":\"ADMNTACP (0x41444d4e54414350)\",\"opcodes\":{\"1\":\"STATE_VEC (public)\",\"2\":\"KV_GET\",\"3\":\"KV_PUT_CAS\",\"4\":\"RCPU_EVAL\",\"5\":\"FACTOTUM_SIGN\",\"6\":\"COMMIT_MERKLE\"}},"
    .ascii "\"mcp_streamable_http\":{\"endpoint\":\"POST /mcp\",\"protocolVersion\":\"2025-03-26\",\"public_no_auth_methods\":[\"initialize\",\"ping\",\"tools/list\",\"resources/list\",\"resources/read\"],\"public_no_auth_tools\":[\"adamant_about\",\"adamant_status\"],\"public_tools_on_port_80\":[\"adamant_about\"],"
    .asciz "\"authenticated_operator_tools\":[\"adamant_list_files\",\"adamant_get_file\",\"adamant_search\",\"adamant_put_file\",\"adamant_edit_file\",\"adamant_delete_file\",\"adamant_configure\",\"adamant_commit\",\"adamant_rollback\",\"adamant_snapshot_create\",\"adamant_snapshot_restore\",\"adamant_kv_get\",\"adamant_kv_put\",\"adamant_kv_scan\",\"adamant_service_deploy\",\"adamant_firewall_rule\",\"adamant_audit_logs\",\"adamant_system_power\",\"adamant_ns_walk\",\"adamant_factotum\",\"adamant_rcpu_eval\",\"adamant_plumb\",\"adamant_tls_cert\"]}}"

// The entry of a tool in the text below: its id and where it starts. The entry with id 0 is the end of the last one.
.macro tool_entry id
.Ltool_\id:
    .pushsection .rodata.tools,"a"
    .hword \id, .Ltool_\id - str_mcp_tools_res
    .popsection
.endm
.pushsection .rodata.tools,"a"
.balign 4
tbl_tool_entries:
.popsection
str_mcp_tools_res:
    .ascii "{\"tools\":["
    tool_entry 27
    .ascii "{\"name\":\"adamant_about\",\"description\":\"What this machine is and how to work with it. Topics: overview, changes (drafts, commits, several agents), rights (seals, trees, paths), architecture, security, protocols, aws. No credential needed.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"topic\":{\"type\":\"string\",\"enum\":[\"overview\",\"changes\",\"rights\",\"architecture\",\"security\",\"protocols\",\"aws\"]}}}},"
    tool_entry 5
    .ascii "{\"name\":\"adamant_status\",\"description\":\"State of the machine: generation, counts, storage. With a credential also you: principal, rights, trees, path, expiry and number of drafts. full: also hardware, counters, Merkle root, and service_handlers, the module_sha256 of handler_op 1..7. Open over HTTPS.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"full\":{\"type\":\"boolean\"}}}},"
    tool_entry 6
    .ascii "{\"name\":\"adamant_list_files\",\"description\":\"List the published files with size and ETag, or with source staged the drafts: path, change, principal of the author, and conflict when the file changed after it was drafted. Needs READ (1) on /web.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"source\":{\"type\":\"string\",\"enum\":[\"live\",\"staged\"]}}}},"
    tool_entry 7
    .ascii "{\"name\":\"adamant_get_file\",\"description\":\"Read a file and its ETag. live, the default, is the published file; staged is your draft if you have one, else the published file, or with principal the draft of that principal. Needs READ (1) on /web.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"source\":{\"type\":\"string\",\"enum\":[\"live\",\"staged\"]},\"principal\":{\"type\":\"integer\"}},\"required\":[\"path\"]}},"
    tool_entry 57
    .ascii "{\"name\":\"adamant_search\",\"description\":\"Find text in files: path, number and text of every line that contains it (at most 100 lines, 200 bytes of each; more says that there are others). Case counts. prefix: only paths that start like this. staged: with your drafts instead of the files that they replace. Needs READ (1) on /web.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"text\":{\"type\":\"string\",\"maxLength\":128},\"prefix\":{\"type\":\"string\"},\"source\":{\"type\":\"string\",\"enum\":[\"live\",\"staged\"]}},\"required\":[\"text\"]}},"
    tool_entry 8
    .ascii "{\"name\":\"adamant_put_file\",\"description\":\"Draft a whole file. A draft is yours alone until you commit. if_etag: refuse unless the file is still the version that you read. commit: publish all your drafts now. Needs WRITE (2) on /web; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"content\":{\"type\":\"string\"},\"if_etag\":{\"type\":\"string\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"path\",\"content\"]}},"
    tool_entry 9
    .ascii "{\"name\":\"adamant_delete_file\",\"description\":\"Draft the removal of a file. if_etag and commit as in adamant_put_file. Needs WRITE (2) on /web; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"if_etag\":{\"type\":\"string\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"path\"]}},"
    tool_entry 39
    .ascii "{\"name\":\"adamant_edit_file\",\"description\":\"Replace text in a file without sending the rest of it. old has to be in the file exactly once; all: true replaces every place. The result is a draft, as with adamant_put_file. Needs READ (1) and WRITE (2) on /web; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"old\":{\"type\":\"string\"},\"new\":{\"type\":\"string\"},\"all\":{\"type\":\"boolean\"},\"if_etag\":{\"type\":\"string\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"path\",\"old\",\"new\"]}},"
    tool_entry 10
    .ascii "{\"name\":\"adamant_configure\",\"description\":\"Set strict CSP, HTTP cache policy, firewall or the ACME HTTP-01 answer (needs ADMIN (64) on /sys, for the firewall also on /net), or replace the owner token (owner or bootstrap token only: rotate_token and rotate_token_confirm carry the same new token and nothing else is set in the same call; the change is committed before it is acknowledged).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"csp_strict\":{\"type\":\"boolean\"},\"cache_mode\":{\"type\":\"integer\"},\"firewall_enabled\":{\"type\":\"boolean\"},\"rotate_token\":{\"type\":\"string\"},\"rotate_token_confirm\":{\"type\":\"string\"},\"acme_token\":{\"type\":\"string\"},\"acme_key_auth\":{\"type\":\"string\"},\"commit\":{\"type\":\"boolean\"}}}},"
    tool_entry 11
    .ascii "{\"name\":\"adamant_commit\",\"description\":\"Publish your own drafts, all of them or none, and make keys, services and settings durable. Drafts of others stay drafts. The answer names the files and records. 409 names a file that changed after you drafted it. principal: publish the drafts of somebody else, needs ADMIN (64) too. Needs COMMIT (8) and every tree that has uncommitted keys, services or settings.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"principal\":{\"type\":\"integer\"}}}},"
    tool_entry 12
    .ascii "{\"name\":\"adamant_rollback\",\"description\":\"Drop your own drafts, or with path one of them. principal: those of somebody else, needs COMMIT (8) and ADMIN (64) too. Keys, services and settings are in force at once and are not rolled back. Needs WRITE (2) on /web.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"principal\":{\"type\":\"integer\"}}}},"
    tool_entry 13
    .ascii "{\"name\":\"adamant_snapshot_create\",\"description\":\"Commit and keep files, keys and services as a verified snapshot in a free slot of /dump. Drafts are not in it. Needs COMMIT (8) on /dump and every tree that has uncommitted keys, services or settings.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}},"
    tool_entry 14
    .ascii "{\"name\":\"adamant_snapshot_restore\",\"description\":\"Return files, KV database and services to a verified snapshot slot (0..7). Drafts stay drafts: your_drafts counts yours, and your next commit publishes them. Needs COMMIT (8) and ADMIN (64) on /web, /kv, /dump and /srv.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"slot\":{\"type\":\"integer\"}},\"required\":[\"slot\"]}},"
    tool_entry 15
    .ascii "{\"name\":\"adamant_kv_get\",\"description\":\"Read a record and its 32-bit CAS version. uncommitted_by is there only while the value is not durable: the principal who wrote it. Needs READ (1) on /kv.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"key\":{\"type\":\"string\"}},\"required\":[\"key\"]}},"
    tool_entry 16
    .ascii "{\"name\":\"adamant_kv_put\",\"description\":\"Write a record, or Compare-And-Swap it (cas_mode 0=any, 1=if_version_eq, 2=if_absent). It is in force for everybody at once, and durable after a commit. Needs WRITE (2) on /kv; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"key\":{\"type\":\"string\"},\"value\":{\"type\":\"string\"},\"cas_mode\":{\"type\":\"integer\"},\"expected_version\":{\"type\":\"integer\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"key\",\"value\"]}},"
    tool_entry 17
    .ascii "{\"name\":\"adamant_service_deploy\",\"description\":\"Bind a built-in handler (handler_op 1..7) to /api/<name>. module_sha256 has to be the digest of that handler's code from adamant_status with full; it is checked again at every call. Services are private: public opens one to everybody (needs ADMIN (64) on /srv), plumb accepts plumbed events (EXEC (4) on /plumb), kv_read and kv_write open kv_key to the handler (the caller's own rights on /kv). Needs EXEC (4) on /srv; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"route\":{\"type\":\"string\"},\"handler_op\":{\"type\":\"integer\"},\"module_sha256\":{\"type\":\"string\"},\"kv_key\":{\"type\":\"string\"},\"kv_read\":{\"type\":\"boolean\"},\"kv_write\":{\"type\":\"boolean\"},\"public\":{\"type\":\"boolean\"},\"plumb\":{\"type\":\"boolean\"},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"route\",\"handler_op\",\"module_sha256\"]}},"
    tool_entry 18
    .ascii "{\"name\":\"adamant_firewall_rule\",\"description\":\"Update the SYN rate limit and the CIDR ingress block. Needs ADMIN (64) on /net; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"deny_ipv4\":{\"type\":\"integer\"},\"deny_mask\":{\"type\":\"integer\"},\"syn_burst_cap\":{\"type\":\"integer\"},\"commit\":{\"type\":\"boolean\"}}}},"
    tool_entry 19
    .ascii "{\"name\":\"adamant_audit_logs\",\"description\":\"Read the hash-chained audit log: event with the path or key it was about, status, and principal: 0 nobody, 1 owner, 2 bootstrap token, from 16 the id of a capability seal. Needs READ (1) on /sys.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}},"
    tool_entry 20
    .ascii "{\"name\":\"adamant_system_power\",\"description\":\"Commit your changes (unless commit is false) and reboot or shut down. A restart drops the drafts of others: refused with 409 while there are any, unless discard_drafts is true, which needs COMMIT (8) and ADMIN (64) on /web. ab_upgrade is refused: this system cannot verify an image. Needs UPGRADE (128) on /sys; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"action\":{\"type\":\"string\",\"enum\":[\"reboot\",\"shutdown\"]},\"commit\":{\"type\":\"boolean\"},\"discard_drafts\":{\"type\":\"boolean\"}},\"required\":[\"action\"]}},"
    tool_entry 21
    .ascii "{\"name\":\"adamant_ns_walk\",\"description\":\"Read a path of the name space. / lists your trees, /web, /kv, /dump, /srv, /net and /sys what is in them; /web/<path>, /kv/<prefix>, /dump/<0..7>/web/<path>, /dump/<0..7>/kv/<key>, /factotum/pub, /sys/status and /sys/audit are read. Needs READ (1) on the tree; inside /dump also on /web or /kv.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\"},\"op\":{\"type\":\"string\"}},\"required\":[\"path\"]}},"
    tool_entry 22
    .ascii "{\"name\":\"adamant_factotum\",\"description\":\"Key service; private keys never leave it. pubkeys: READ (1). sign: attestation signature over the prefix ADAMANT-ATTEST-v1 and challenge, SIGN (256). sign_p256_csr: signs a PKCS#10 CertificationRequestInfo (data_hex) for the TLS key, SIGN (256). mint_cap: capability seal with rights, ttl_s and ns_mask or path, never more than the caller has, ADMIN (64); path limits it to one part of /web or /kv, like /kv/orders/ or /web/index.html. revoke_all: ends every seal, owner only.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"op\":{\"type\":\"string\",\"enum\":[\"pubkeys\",\"sign\",\"sign_p256_csr\",\"mint_cap\",\"revoke_all\"]},\"challenge\":{\"type\":\"string\"},\"data_hex\":{\"type\":\"string\"},\"ns_mask\":{\"type\":\"integer\"},\"path\":{\"type\":\"string\"},\"rights\":{\"type\":\"integer\"},\"ttl_s\":{\"type\":\"integer\"}},\"required\":[\"op\"]}},"
    tool_entry 23
    .ascii "{\"name\":\"adamant_rcpu_eval\",\"description\":\"Run a built-in handler once at EL0 with an instruction limit, without deploying it. kv_key needs READ on /kv, and WRITE for handlers that store their result. Needs EXEC (4) on /srv.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"handler_op\":{\"type\":\"integer\"},\"param\":{\"type\":\"integer\"},\"kv_key\":{\"type\":\"string\"},\"ns_mask\":{\"type\":\"integer\"},\"module_sha256\":{\"type\":\"string\"}}}},"
    tool_entry 24
    .ascii "{\"name\":\"adamant_plumb\",\"description\":\"Send an event to the service on /srv port dst_port, if it was deployed with plumb. The sender needs WRITE (2) on /plumb and every /kv right the service would use.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"dst_port\":{\"type\":\"integer\"},\"param\":{\"type\":\"integer\"}},\"required\":[\"dst_port\"]}},"
    tool_entry 25
    .ascii "{\"name\":\"adamant_kv_scan\",\"description\":\"List records and versions, optionally by key prefix. Needs READ (1) on /kv.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"prefix\":{\"type\":\"string\"}}}},"
    tool_entry 26
    .ascii "{\"name\":\"adamant_tls_cert\",\"description\":\"Install the certificate chain for this machine's P-256 TLS key. Needs WRITE (2) and ADMIN (64) on /factotum; commit also needs COMMIT (8).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"cert_list_hex\":{\"type\":\"string\"},\"cert_count\":{\"type\":\"integer\"},\"cert_alg\":{\"const\":0},\"commit\":{\"type\":\"boolean\"}},\"required\":[\"cert_list_hex\",\"cert_count\"]}}"
    tool_entry 0
    .asciz "]}"

str_rpc_err_405: .asciz "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32600,\"message\":\"Use HTTP POST for Streamable HTTP MCP\"}}"
str_rpc_err_401: .asciz "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32001,\"message\":\"Unauthorized: supply Authorization: Bearer <token>\"}}"
str_rpc_err_id:  .asciz "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32600,\"message\":\"Invalid Request: id must be an integer or a string of at most 29 printable ASCII characters without escapes\"}}"
str_rpc_err_400: .asciz "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32601,\"message\":\"Invalid JSON-RPC 2.0 request or unknown MCP tool\"}}"

.section .text.boot,"ax"
