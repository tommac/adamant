// ============================================================================
// Adamant OS 1.0 — Dual-Stack IPv4/IPv6, ICMPv6/NDP, Stateful DDoS Firewall,
// DHCPv4, ARP, AWS Nitro IMDSv2 & 16-Slot Dual-Port (:80 HTTP / :443 TLS 1.3) TCP
// ============================================================================
// Decisions are bf_* policies (net/tcp_ip.bfc, net/firewall.bfc). Nothing received here is a credential.

.equ IMDS_IP_LO,            0xa9fe          // 169.254.169.254, both halves are the same
.equ IMDS_CONNECTIONS,      40              // to the metadata service per start: about two minutes with their pauses
.equ IMDS_BOOT_WAIT_MS,     600             // the start waits no longer than this for the instance id
.equ NET_SYN_REFILL,        4               // per run of net_timers, 256 a second: 1024 connections a second beyond the burst
.equ NET_RST_REFILL,        2
.equ NET_RST_BURST,         64

read_be16:
    ldrb w9, [x0, #0]
    ldrb w10, [x0, #1]
    orr  w0, w10, w9, lsl #8
    ret

read_be32:
    ldrb w9, [x0, #0]
    ldrb w10, [x0, #1]
    ldrb w11, [x0, #2]
    ldrb w12, [x0, #3]
    lsl  w9, w9, #24
    orr  w9, w9, w10, lsl #16
    orr  w9, w9, w11, lsl #8
    orr  w0, w9, w12
    ret

// The six bytes at x0 as a number, first byte highest (as ST_OUR_MAC48)
read_mac48:
    ldur w9, [x0, #0]
    ldurh w10, [x0, #4]
    rev  w9, w9
    rev16 w10, w10
    orr  x0, x10, x9, lsl #16
    ret

write_be16:
    lsr  w9, w1, #8
    strb w9, [x0, #0]
    strb w1, [x0, #1]
    ret

write_be32:
    lsr  w9, w1, #24
    strb w9, [x0, #0]
    lsr  w9, w1, #16
    strb w9, [x0, #1]
    lsr  w9, w1, #8
    strb w9, [x0, #2]
    strb w1, [x0, #3]
    ret

// Compute RFC 1071 Ones'-Complement Checksum via verified BAIFAI bf_csum_add & bf_csum_final:
// Input: x0 = initial accumulator, x1 = byte_ptr, w2 = byte_len -> Output: w0 = u16 checksum
net_checksum:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  w24, w2

1:  cmp  w24, #4
    b.lo 2f
    mov  x0, x23
    bl   read_be32
    mov  w1, w0
    mov  x0, x22
    invoke csum_add
    mov  x22, x0
    add  x23, x23, #4
    sub  w24, w24, #4
    b    1b

2:  cmp  w24, #2
    b.lo 3f
    mov  x0, x23
    bl   read_be16
    mov  w1, w0
    mov  x0, x22
    invoke csum_add
    mov  x22, x0
    add  x23, x23, #2
    sub  w24, w24, #2

3:  cbz  w24, 4f
    ldrb w1, [x23, #0]
    lsl  w1, w1, #8
    mov  x0, x22
    invoke csum_add
    mov  x22, x0

4:  mov  x0, x22
    invoke csum_final
    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

write_eth_hdr:
    cbnz x1, 1f
    mov  w9, #-1
    stur w9, [x0, #0]
    sturh w9, [x0, #4]
    b    2f
1:  ldur w9, [x1, #0]
    stur w9, [x0, #0]
    ldurh w9, [x1, #4]
    sturh w9, [x0, #4]
2:  add  x10, x19, #ST_OUR_MAC_BYTES
    ldr  w9, [x10, #0]
    stur w9, [x0, #6]
    ldrh w9, [x10, #4]
    sturh w9, [x0, #10]
    lsr  w9, w2, #8
    strb w9, [x0, #12]
    strb w2, [x0, #13]
    ret

send_arp:
    stp  x29, x30, [sp, #-96]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  w22, w0
    mov  x23, x1
    mov  w24, w2

    add  x0, sp, #48
    stp  xzr, xzr, [x0, #0]
    stp  xzr, xzr, [x0, #16]
    stp  xzr, xzr, [x0, #32]
    mov  x1, x23
    mov  w2, #0x0806
    bl   write_eth_hdr

    add  x10, sp, #62
    mov  x0, x10
    mov  w1, #1
    bl   write_be16
    add  x0, sp, #64
    mov  w1, #0x0800
    bl   write_be16
    add  x10, sp, #62
    mov  w9, #6
    strb w9, [x10, #4]
    mov  w9, #4
    strb w9, [x10, #5]
    add  x0, x10, #6
    mov  w1, w24
    bl   write_be16

    add  x10, sp, #62
    add  x11, x19, #ST_OUR_MAC_BYTES
    ldr  w9, [x11, #0]
    stur w9, [x10, #8]
    ldrh w9, [x11, #4]
    sturh w9, [x10, #12]
    add  x0, x10, #14
    ldr  w1, [x19, #ST_OUR_IP]
    bl   write_be32

    add  x10, sp, #62
    cbz  x23, 1f
    ldur w9, [x23, #0]
    stur w9, [x10, #18]
    ldurh w9, [x23, #4]
    sturh w9, [x10, #22]
1:  add  x0, x10, #24
    mov  w1, w22
    bl   write_be32

    add  x0, sp, #48
    mov  w1, #42
    bl   ena_tx_frame

    ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

send_dhcp:
    stp  x29, x30, [sp, #-368]!
    str  x22, [sp, #16]
    mov  w22, w0

    add  x10, sp, #32
    mov  x11, #0
0:  str  xzr, [x10, x11]
    add  x11, x11, #8
    cmp  x11, #336
    b.lo 0b

    mov  x0, x10
    mov  x1, #0
    mov  w2, #0x0800
    bl   write_eth_hdr

    add  x12, sp, #(32 + 42)
    mov  w9, #1
    strb w9, [x12, #0]
    strb w9, [x12, #1]
    mov  w9, #6
    strb w9, [x12, #2]
    add  x0, x12, #4
    ldr  w1, [x19, #ST_DHCP_XID]
    bl   write_be32
    add  x12, sp, #(32 + 42)
    mov  w9, #0x80
    strb w9, [x12, #10]
    add  x11, x19, #ST_OUR_MAC_BYTES
    ldr  w9, [x11, #0]
    stur w9, [x12, #28]
    ldrh w9, [x11, #4]
    sturh w9, [x12, #32]
    add  x0, x12, #236
    movz w1, #0x5363
    movk w1, #0x6382, lsl #16
    bl   write_be32

    add  x13, sp, #(32 + 42 + 240)
    mov  w9, #53
    strb w9, [x13], #1
    mov  w9, #1
    strb w9, [x13], #1
    strb w22, [x13], #1

    cmp  w22, #3
    b.ne 1f
    mov  w9, #50
    strb w9, [x13], #1
    mov  w9, #4
    strb w9, [x13], #1
    mov  x0, x13
    ldr  w1, [x19, #ST_OFFER_IP]
    bl   write_be32
    add  x13, x0, #4

    ldr  w1, [x19, #ST_DHCP_SERVER_IP]
    cbz  w1, 1f
    mov  w9, #54
    strb w9, [x13], #1
    mov  w9, #4
    strb w9, [x13], #1
    mov  x0, x13
    bl   write_be32
    add  x13, x0, #4

1:  mov  w9, #55
    strb w9, [x13], #1
    mov  w9, #3
    strb w9, [x13], #1
    mov  w9, #1
    strb w9, [x13], #1
    mov  w9, #3
    strb w9, [x13], #1
    mov  w9, #6
    strb w9, [x13], #1
    mov  w9, #255
    strb w9, [x13], #1

    add  x10, sp, #32
    sub  x22, x13, x10

    add  x0, x10, #34
    mov  w1, #68
    bl   write_be16
    add  x0, sp, #(32 + 36)
    mov  w1, #67
    bl   write_be16
    add  x0, sp, #(32 + 38)
    sub  w1, w22, #34
    bl   write_be16

    add  x11, sp, #(32 + 14)
    mov  w9, #0x45
    strb w9, [x11, #0]
    add  x0, x11, #2
    sub  w1, w22, #14
    bl   write_be16
    add  x11, sp, #(32 + 14)
    mov  w9, #64
    strb w9, [x11, #8]
    mov  w9, #17
    strb w9, [x11, #9]
    mov  w9, #-1
    stur w9, [x11, #16]

    mov  x0, #0
    add  x1, sp, #(32 + 14)
    mov  w2, #20
    bl   net_checksum
    mov  w1, w0
    add  x0, sp, #(32 + 14 + 10)
    bl   write_be16

    add  x0, sp, #32
    mov  w1, w22
    bl   ena_tx_frame

    ldr  x22, [sp, #16]
    ldp  x29, x30, [sp], #368
    ret

// Transmit one TCP IPv4 segment via ENA:
//   w0=dst_ip, w1=sport, w2=dport, w3=seq, w4=ack, w5=flags, x6=payload_ptr, w7=payload_len
send_tcp_segment:
    sub  sp, sp, #1600
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]

    mov  w22, w0
    mov  w23, w1
    mov  w24, w2
    mov  w25, w3
    mov  w26, w4
    mov  w27, w5
    mov  x28, x6
    str  w7, [sp, #72]

    ldr  w9, [x19, #ST_GW_MAC_VALID]
    cbz  w9, 9f                 // no gateway yet: drop it (never broadcast it), the sender's timer tries again
    add  x1, x19, #ST_GW_MAC_BYTES
    add  x0, sp, #80
    mov  w2, #0x0800
    bl   write_eth_hdr

    tst  w27, #2
    mov  w9, #20
    mov  w10, #24
    csel w10, w10, w9, ne
    str  w10, [sp, #76]

    add  x11, sp, #94
    stp  xzr, xzr, [x11, #0]
    stp  xzr, xzr, [x11, #16]
    stp  xzr, xzr, [x11, #32]

    add  x0, sp, #114
    mov  w1, w23
    bl   write_be16
    add  x0, sp, #116
    mov  w1, w24
    bl   write_be16
    add  x0, sp, #118
    mov  w1, w25
    bl   write_be32
    add  x0, sp, #122
    mov  w1, w26
    bl   write_be32

    ldr  w10, [sp, #76]
    lsr  w9, w10, #2
    lsl  w9, w9, #4
    add  x11, sp, #114
    strb w9, [x11, #12]
    strb w27, [x11, #13]
    add  x0, x11, #14
    mov  w1, #65535
    bl   write_be16

    ldr  w10, [sp, #76]
    cmp  w10, #24
    b.ne 2f
    add  x11, sp, #134
    mov  w9, #2
    strb w9, [x11, #0]
    mov  w9, #4
    strb w9, [x11, #1]
    mov  w9, #5
    strb w9, [x11, #2]
    mov  w9, #0xb4
    strb w9, [x11, #3]

2:  ldr  w10, [sp, #76]
    ldr  w12, [sp, #72]
    add  x11, sp, #114
    add  x11, x11, w10, uxtw
    mov  w13, #0
3:  cmp  w13, w12
    b.hs 4f
    ldrb w14, [x28, w13, uxtw]
    strb w14, [x11, w13, uxtw]
    add  w13, w13, #1
    b    3b

4:  add  w15, w10, w12
    str  w15, [sp, #72]
    mov  x0, #0
    ldr  w1, [x19, #ST_OUR_IP]
    invoke csum_add
    mov  w1, w22
    invoke csum_add
    ldr  w15, [sp, #72]
    mov  w1, #6
    orr  w1, w1, w15, lsl #16
    invoke csum_add
    add  x1, sp, #114
    ldr  w2, [sp, #72]
    bl   net_checksum
    mov  w1, w0
    add  x0, sp, #(114 + 16)
    bl   write_be16

    ldr  w15, [sp, #72]
    add  w15, w15, #20
    str  w15, [sp, #76]
    add  x11, sp, #94
    mov  w9, #0x45
    strb w9, [x11, #0]
    add  x0, x11, #2
    mov  w1, w15
    bl   write_be16
    add  x11, sp, #94           // identification 0: with DF set it means nothing (RFC 6864), and a counter shared
    mov  w9, #0x40              // by all connections would tell one peer how much we send to others
    strb w9, [x11, #6]
    mov  w9, #64
    strb w9, [x11, #8]
    mov  w9, #6
    strb w9, [x11, #9]
    add  x0, x11, #12
    ldr  w1, [x19, #ST_OUR_IP]
    bl   write_be32
    add  x0, sp, #(94 + 16)
    mov  w1, w22
    bl   write_be32

    mov  x0, #0
    add  x1, sp, #94
    mov  w2, #20
    bl   net_checksum
    mov  w1, w0
    add  x0, sp, #(94 + 10)
    bl   write_be16

    add  x0, sp, #80
    ldr  w1, [sp, #76]
    add  w1, w1, #14
    bl   ena_tx_frame

9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1600
    ret

// Send a segment without payload on a slot: x0 = slot, w3 = sequence number, w5 = flags
tcp_send_bare:
    mov  x9, x0
    ldr  w0, [x9, #TCS_PEER_IP]
    ldrh w1, [x9, #TCS_LOCAL_PORT]
    ldrh w2, [x9, #TCS_PEER_PORT]
    ldr  w4, [x9, #TCS_RCV_NXT]
    mov  x6, #0
    mov  w7, #0
    b    send_tcp_segment

// Initial sequence number of the connection in slot x0 (RFC 6528): a 4 us clock plus
// SHA-256(boot secret || our address || peer address || peer port || local port), so one connection tells nothing about another.
tcp_initial_seq:
    stp  x29, x30, [sp, #-112]!
    mov  x9, #ST_NET_ISN_KEY
    add  x9, x19, x9
    ldp  x10, x11, [x9, #0]
    stp  x10, x11, [sp, #16]
    ldp  x10, x11, [x9, #16]
    stp  x10, x11, [sp, #32]
    ldr  w9, [x19, #ST_OUR_IP]
    ldr  w10, [x0, #TCS_PEER_IP]
    ldr  w11, [x0, #TCS_PEER_PORT]  // peer port | local port << 16
    stp  w9, w10, [sp, #48]
    str  w11, [sp, #56]
    add  x0, sp, #16
    mov  x1, #44
    add  x2, sp, #64
    bl   crypto_sha256
    ldr  w0, [sp, #64]
    stp  xzr, xzr, [sp, #16]
    stp  xzr, xzr, [sp, #32]
    ldr  x10, [x19, #ST_TIMER_HZ]
    mov  x11, #0xd090
    movk x11, #3, lsl #16       // 250000
    udiv x10, x10, x11
    cbz  x10, 1f
    mrs  x9, cntvct_el0
    udiv x9, x9, x10
    add  w0, w0, w9
1:  ldp  x29, x30, [sp], #112
    ret

// Queue & ACK-pace a buffer (up to 4 MiB) over an active TCP slot with nothing queued:
// Input: x0 = tcp_slot_ptr, x1 = buf_ptr, w2 = total_len, w3 = send_fin_on_last (0/1)
// The slot counts as busy while TX_LEN or SEND_FIN is set, until all of it (and the FIN) is acknowledged.
tcp_queue_buffer:
    ldr  w9, [x0, #TCS_SND_NXT]
    str  w9, [x0, #TCS_TX_BASE_SEQ]
    str  x1, [x0, #TCS_TX_BUF_PTR]
    str  w2, [x0, #TCS_TX_LEN]
    str  wzr, [x0, #TCS_TX_SENT]
    and  w3, w3, #1
    strb w3, [x0, #TCS_SEND_FIN]
    strb wzr, [x0, #TCS_DUP_ACKS]
    strb wzr, [x0, #TCS_RTX_COUNT]
    mrs  x10, cntvct_el0
    str  x10, [x0, #TCS_LAST_TICK]
    slot_ext x9, x0
    str  x10, [x9, #TCX_SINCE]
    strb wzr, [x9, #TCX_PROBES]
    b    tcp_pump_tx_window

// Send what bf_tcp_tx_window_step allows: within the peer's window, 12 segments in flight and the ENA TX buffers.
// Input: x0 = tcp_slot_ptr
tcp_pump_tx_window:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x25, x0                // slot_ptr
    slot_ext x24, x25

1:  bl   ena_reap_tx
    ldr  w9, [x19, #ST_ENA_TX_OWNED]
    count_bits w9, w10
    cmp  w9, #ENA_TX_STREAM
    b.hs 9f

    ldrb w22, [x25, #TCS_SEND_FIN]
    tbnz w22, #1, 9f            // the FIN is out: nothing is left to send
    ldr  w23, [x25, #TCS_TX_LEN]
    ldr  w26, [x25, #TCS_TX_SENT]
    ldr  w9,  [x25, #TCS_SND_NXT]
    ldr  w10, [x25, #TCS_SND_UNA]
    sub  w2,  w9, w10           // in_flight_bytes
    ldrh w3,  [x25, #TCS_PEER_WND]
    cmp  w26, w23
    b.lo 2f
    tbz  w22, #0, 9f
    mov  x0, #1                 // only the FIN is left: it takes one sequence number of the window
    mov  x1, #0
    invoke tcp_tx_window_step
    tst  w0, #0xffff
    b.eq 9f
    mov  w27, #0
    mov  w5, #17                // FIN | ACK
    b    3f

2:  mov  w0, w23                // total_len
    mov  w1, w26                // sent_off
    invoke tcp_tx_window_step
    and  w27, w0, #0xffff       // next_chunk_len
    cbz  w27, 9f
    ubfx w9, w0, #16, #1        // the last bytes, with room for the FIN
    mov  w10, #TCP_SEG_BYTES
    cmp  w27, w10
    csel w27, w27, w10, ls
    csel w9, w9, wzr, ls        // cut short: not the last bytes any more
    and  w9, w9, w22
    orr  w5, w9, #24            // PSH | ACK, FIN with the last segment

3:  ldr  x9, [x25, #TCS_TX_BUF_PTR]
    add  x6, x9, w26, uxtw      // payload_ptr
    ldr  w11, [x25, #TCS_TX_BASE_SEQ]
    add  w3, w11, w26           // seg_seq = base_seq + sent_off
    add  w26, w26, w27
    str  w26, [x25, #TCS_TX_SENT]
    add  w10, w11, w26
    tbz  w5, #0, 4f
    add  w10, w10, #1
    orr  w22, w22, #2           // FIN sent
    strb w22, [x25, #TCS_SEND_FIN]
    mov  w9, #3                 // ESTAB -> CLOSING once the FIN leaves
    str  w9, [x25, #TCS_STATE]
4:  str  w10, [x25, #TCS_SND_NXT]
    ldr  w9, [x24, #TCX_SND_MAX]
    sub  w9, w10, w9
    cmp  w9, #0
    b.le 5f
    str  w10, [x24, #TCX_SND_MAX]
5:  mrs  x9,  cntvct_el0
    str  x9,  [x25, #TCS_LAST_TICK]

    ldr  w0,  [x25, #TCS_PEER_IP]
    ldrh w1,  [x25, #TCS_LOCAL_PORT]
    ldrh w2,  [x25, #TCS_PEER_PORT]
    ldr  w4,  [x25, #TCS_RCV_NXT]
    mov  w7,  w27
    bl   send_tcp_segment
    b    1b

9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Send the segment at TCS_SND_UNA again after 3 duplicate ACKs (RFC 5681 Fast Retransmit): never more than was
// already sent, and never more than the present window
tcp_retransmit_una:
    stp  x29, x30, [sp, #-32]!
    stp  x25, x26, [sp, #16]
    mov  x25, x0

    ldr  w3,  [x25, #TCS_SND_UNA]
    ldr  w10, [x25, #TCS_TX_BASE_SEQ]
    sub  w26, w3, w10           // una_off
    ldr  w0,  [x25, #TCS_TX_SENT]
    cmp  w26, w0
    b.hi 9f
    b.lo 1f
    ldrb w9, [x25, #TCS_SEND_FIN]
    tbz  w9, #1, 9f
    mov  x0, #1                 // only the FIN is unacknowledged
    mov  x1, #0
    b    2f
1:  mov  w1, w26
2:  mov  w2, #0
    ldrh w3, [x25, #TCS_PEER_WND]
    invoke tcp_tx_window_step
    ands w7, w0, #0xffff
    b.eq 9f
    mov  w9, #TCP_SEG_BYTES
    cmp  w7, w9
    csel w7, w7, w9, ls
    csel w0, w0, wzr, ls        // cut short: no FIN with it
    ldrb w9, [x25, #TCS_SEND_FIN]
    ldr  w10, [x25, #TCS_TX_SENT]
    cmp  w26, w10
    csel w7, w7, wzr, lo
    ubfx w5, w0, #16, #1
    and  w5, w5, w9, lsr #1     // FIN only if it was sent before
    orr  w5, w5, #24
    mov  w11, #17
    csel w5, w5, w11, lo

    ldr  x9, [x25, #TCS_TX_BUF_PTR]
    add  x6, x9, w26, uxtw
    mrs  x9, cntvct_el0
    str  x9, [x25, #TCS_LAST_TICK]
    ldr  w0,  [x25, #TCS_PEER_IP]
    ldrh w1,  [x25, #TCS_LOCAL_PORT]
    ldrh w2,  [x25, #TCS_PEER_PORT]
    ldr  w3,  [x25, #TCS_SND_UNA]
    ldr  w4,  [x25, #TCS_RCV_NXT]
    bl   send_tcp_segment

9:  ldp  x25, x26, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Called while idle: continue responses that wait for a TX buffer, then the timers
tcp_periodic_tick:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x9, #ST_TCP_TABLE
    add  x22, x19, x9
    mov  w23, #TCP_MAX_SLOTS
1:  ldr  w9, [x22, #TCS_STATE]
    cmp  w9, #2
    b.lo 2f
    mov  x0, x22
    bl   tcp_pump_tx_window
2:  add  x22, x22, #TCP_SLOT_SIZE
    subs w23, w23, #1
    b.ne 1b
    bl   net_timers
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Everything that depends on time: the SYN and RST buckets, the gateway's ARP request, and for every slot its deadlines
// (bf_tcp_slot_expired), retransmission and window probes (bf_tcp_timer_decide). Called for every received packet too,
// so a flood cannot stop the clock; runs at most 256 times a second.
net_timers:
    mrs  x9, cntvct_el0
    ldr  x10, [x19, #ST_NET_TICK]
    ldr  x11, [x19, #ST_TIMER_HZ]
    sub  x10, x9, x10
    cmp  x10, x11, lsr #8
    b.hs 1f
    ret
1:  stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    str  x9, [x19, #ST_NET_TICK]
    mov  x26, x9                // now
    mov  x27, x11               // ticks per second

    ldr  w0, [x19, #ST_FW_SYN_TOKENS]
    mov  w1, #NET_SYN_REFILL
    ldr  w2, [x19, #ST_FW_SYN_CAP]
    invoke fw_bucket_refill
    str  w0, [x19, #ST_FW_SYN_TOKENS]
    ldr  w0, [x19, #ST_NET_RST_TOKENS]
    mov  w1, #NET_RST_REFILL
    mov  w2, #NET_RST_BURST
    invoke fw_bucket_refill
    str  w0, [x19, #ST_NET_RST_TOKENS]

    ldr  w9, [x19, #ST_GW_MAC_VALID]
    ldr  w10, [x19, #ST_OUR_IP]
    cbnz w9, 2f
    cbz  w10, 2f
    ldr  x9, [x19, #ST_ARP_TICK]
    sub  x9, x26, x9
    cmp  x9, x27
    b.lo 2f
    bl   arp_ask_gateway

2:  mov  x9, #ST_TCP_TABLE
    add  x25, x19, x9
    mov  w28, #TCP_MAX_SLOTS
3:  ldr  w0, [x25, #TCS_STATE]
    cbz  w0, 75f
    slot_ext x24, x25
    ldr  w22, [x25, #TCS_TX_LEN]
    ldr  w9, [x25, #TCS_RX_LEN]
    orr  x0, x0, x22, lsl #8
    orr  x0, x0, x9, lsl #32
    ldr  x1, [x24, #TCX_SINCE]
    sub  x1, x26, x1
    ldr  x2, [x24, #TCX_HEARD]
    sub  x2, x26, x2
    mov  x3, x27
    invoke tcp_slot_expired
    cmp  x0, #1
    b.eq 7f
    b.hi 6f

    ldrb w23, [x24, #TCX_KEPT]
    cbz  w23, 4f
    mov  w0, #TCP_MAX_SLOTS
    sub  w0, w0, w28
    bl   tls13_slot_ptr
    ldr  w1, [x0, #TLSS_ENC_LEN]
    orr  x1, x23, x1, lsl #8
    ldr  w0, [x25, #TCS_STATE]
    ldrb w9, [x25, #TCS_SEND_FIN]
    orr  w0, w0, w22, lsl #8
    orr  w0, w0, w9, lsl #8
    ldr  w9, [x25, #TCS_RX_LEN]
    orr  x0, x0, x9, lsl #32
    ldr  x2, [x24, #TCX_HEARD]
    sub  x2, x26, x2
    mov  x3, x27
    invoke tcp_kept_over
    cbz  x0, 4f
    mov  w0, #TCP_MAX_SLOTS
    sub  w0, w0, w28
    ldr  x3, [x19, #ST_WS_BASE]
    mov  x9, #WS_TCP_TX_OFF
    add  x3, x3, x9
    add  x3, x3, x0, lsl #17
    bl   tls13_goodbye
    mov  w9, w1
    mov  x1, x2
    mov  w2, w9
    mov  x0, x25
    mov  w3, #1
    bl   tcp_queue_buffer
    b    8f

4:  ldrb w23, [x25, #TCS_SEND_FIN]
    orr  w9, w22, w23
    cbz  w9, 8f                 // no response queued
    ldr  x1, [x25, #TCS_LAST_TICK]
    sub  x1, x26, x1
    mov  x2, x27
    ldr  w9,  [x25, #TCS_SND_UNA]
    ldr  w10, [x25, #TCS_SND_NXT]
    cmp  w9, w10
    b.eq 5f

    ldrb w0, [x25, #TCS_RTX_COUNT]
    orr  w0, w0, #(TCP_MAX_RTX << 8)
    invoke tcp_timer_decide
    cbz  x0, 8f
    cmp  x0, #2
    b.eq 6f
    ldrb w9, [x25, #TCS_RTX_COUNT]
    add  w9, w9, #1
    strb w9, [x25, #TCS_RTX_COUNT]
    ldr  w9,  [x25, #TCS_SND_UNA]   // go back to the first unacknowledged byte, FIN included
    str  w9,  [x25, #TCS_SND_NXT]
    ldr  w10, [x25, #TCS_TX_BASE_SEQ]
    sub  w10, w9, w10
    str  w10, [x25, #TCS_TX_SENT]
    and  w23, w23, #1
    strb w23, [x25, #TCS_SEND_FIN]
    strb wzr, [x25, #TCS_DUP_ACKS]
    str  x26, [x25, #TCS_LAST_TICK]
    mov  x0, x25
    bl   tcp_pump_tx_window
    b    8f

5:  // Nothing in flight, something to send: the window is closed. Ask for it with an ACK the peer must answer
    // (sequence SND_UNA - 1, no data), so nothing is ever sent outside the window (RFC 9293 3.8.6.1).
    ldrh w9, [x25, #TCS_PEER_WND]
    cbnz w9, 8f                 // open: it waits for a TX buffer, tcp_periodic_tick continues it
    ldrb w0, [x24, #TCX_PROBES]
    orr  w0, w0, #(TCP_MAX_PROBES << 8)
    invoke tcp_timer_decide
    cbz  x0, 8f
    cmp  x0, #2
    b.eq 6f
    ldrb w9, [x24, #TCX_PROBES]
    add  w9, w9, #1
    strb w9, [x24, #TCX_PROBES]
    str  x26, [x25, #TCS_LAST_TICK]
    mov  x0, x25
    ldr  w3, [x25, #TCS_SND_UNA]
    sub  w3, w3, #1
    mov  w5, #16
    bl   tcp_send_bare
    b    8f

6:  mov  x0, x25
    ldr  w3, [x25, #TCS_SND_NXT]
    mov  w5, #20                // RST | ACK
    bl   tcp_send_bare
7:  str  wzr, [x25, #TCS_STATE]
    str  wzr, [x25, #TCS_TX_LEN]
    strb wzr, [x25, #TCS_SEND_FIN]
    ldr  w9, [x19, #ST_NET_EXPIRED]
    add  w9, w9, #1
    str  w9, [x19, #ST_NET_EXPIRED]

75: // No connection (any more). A reset, a time limit or an eviction ends one without tls13_on_tcp_data: the keys go here.
    mov  w22, #TCP_MAX_SLOTS
    sub  w22, w22, w28
    mov  w0, w22
    bl   tls13_slot_ptr
    ldr  w9, [x0, #TLSS_STATE]
    cbz  w9, 8f
    cmp  w9, #3                 // closed: they are gone already
    b.eq 8f
    mov  w0, w22
    bl   tls13_session_reset

8:  add  x25, x25, #TCP_SLOT_SIZE
    subs w28, w28, #1
    b.ne 3b
    bl   imds_advance

    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

// Broadcast an ARP request for the gateway. Only its answer can set the gateway's MAC, and only while this is pending.
arp_ask_gateway:
    mov  w9, #1
    str  w9, [x19, #ST_ARP_PENDING]
    mrs  x9, cntvct_el0
    str  x9, [x19, #ST_ARP_TICK]
    ldr  w0, [x19, #ST_GW_IP]
    mov  x1, #0
    mov  w2, #1
    b    send_arp

// Compute IPv6 pseudo-header accumulator over 16B src (x0), 16B dst (x1), u32 upper_len (w2), next_hdr (w3):
ipv6_pseudo_sum:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  x23, x1
    mov  w24, w2
    mov  w25, w3
    str  xzr, [sp, #48]

    mov  w9, #0
1:  str  w9, [sp, #56]
    add  x0, x22, w9, uxtw
    bl   read_be32
    mov  w1, w0
    ldr  x0, [sp, #48]
    invoke csum_add
    str  x0, [sp, #48]
    ldr  w9, [sp, #56]
    add  w9, w9, #4
    cmp  w9, #16
    b.lo 1b

    mov  w9, #0
2:  str  w9, [sp, #56]
    add  x0, x23, w9, uxtw
    bl   read_be32
    mov  w1, w0
    ldr  x0, [sp, #48]
    invoke csum_add
    str  x0, [sp, #48]
    ldr  w9, [sp, #56]
    add  w9, w9, #4
    cmp  w9, #16
    b.lo 2b

    ldr  x0, [sp, #48]
    mov  w1, w24
    invoke csum_add
    mov  w1, w25
    invoke csum_add

    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// Verify the transport checksum of a received IPv4 packet. The caller has bounds-checked ip_total_len against the
// frame. TCP and UDP are summed with the IPv4 pseudo-header, ICMP without. A UDP checksum field of 0 means that the
// sender computed none (RFC 768): it passes here because DHCP servers may do that, and net_rx_dhcp is the only UDP
// consumer.
// Input: x0 = ip_hdr_ptr, w1 = ip_total_len -> w0 = 1 valid (or a protocol ip4_classify drops), 0 invalid
ip4_l4_csum_ok:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0                // ip_hdr_ptr
    add  x23, x0, #20           // l4_ptr
    subs w24, w1, #20           // l4_len
    b.lo 8f
    ldrb w25, [x22, #9]         // protocol
    mov  x0, #0
    cmp  w25, #1
    b.eq 3f                     // ICMP: no pseudo-header
    cmp  w25, #6
    b.eq 1f
    cmp  w25, #17
    b.ne 7f
    cmp  w24, #8
    b.lo 8f
    ldrh w9, [x23, #6]
    cbz  w9, 7f                 // UDP without a checksum
    b    2f
1:  cmp  w24, #20
    b.lo 8f
2:  mov  x0, #0
    add  x1, x22, #12           // source and destination address
    mov  w2, #8
    bl   net_sum
    orr  w1, w25, w24, lsl #16  // protocol | l4_len << 16
    invoke csum_add
3:  mov  x1, x23
    mov  w2, w24
    bl   net_checksum
    cmp  w0, #0
    cset w0, eq
    b    9f
7:  mov  w0, #1
    b    9f
8:  mov  w0, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// x0 = accumulator, x1 = pointer, w2 = bytes (a multiple of 4) -> x0 = accumulator
net_sum:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x1
    mov  w23, w2
1:  ldr  w1, [x22], #4
    rev  w1, w1
    invoke csum_add
    subs w23, w23, #4
    b.ne 1b
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Are the 16 bytes at x0 and x1 equal? -> w0
ip6_equal:
    ldp  x9, x10, [x0]
    ldp  x11, x12, [x1]
    cmp  x9, x11
    ccmp x10, x12, #0, eq
    cset w0, eq
    ret

// An IPv6 frame (x0 = frame, w1 = length). Only ICMPv6 echo requests and neighbor solicitations are answered; an
// extension header, fragments included, is not a protocol bf_ip6_classify knows, so such packets are dropped.
net_rx_ipv6:
    sub  sp, sp, #1600
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    str  x26, [sp, #48]
    mov  x22, x0                // eth_frame
    mov  w23, w1                // pkt_len
    cmp  w23, #54
    b.lo 99f

    ldr  x9, [x19, #ST_IPV6_PKTS]
    add  x9, x9, #1
    str  x9, [x19, #ST_IPV6_PKTS]

    add  x0, x22, #18
    bl   read_be16
    mov  w25, w0                // payload_len
    add  w9, w25, #54
    cmp  w23, w9
    b.lo 99f

    // w26 = what the addresses are, in the bits of bf_ndp_ns_decide
    mov  w26, #0
    add  x0, x22, #22           // source: unspecified (bit 2), or a group or our own address (bit 6)
    ldp  x9, x10, [x0]
    orr  x9, x9, x10
    cbnz x9, 1f
    orr  w26, w26, #4
1:  add  x1, x19, #ST_OUR_IPV6_LL
    bl   ip6_equal
    ldrb w9, [x22, #22]
    cmp  w9, #0xff
    csinc w0, w0, wzr, ne
    orr  w26, w26, w0, lsl #6
    add  x0, x22, #38           // destination: our address (bit 3), our solicited-node group (bit 4), all nodes (bit 7)
    add  x1, x19, #ST_OUR_IPV6_LL
    bl   ip6_equal
    orr  w26, w26, w0, lsl #3
    ldur x9, [x22, #38]
    ldur x10, [x22, #46]
    mov  x11, #0x02ff
    cmp  x9, x11
    b.ne 2f
    mov  x11, #0x0100000000000000
    cmp  x10, x11
    cset w9, eq
    orr  w26, w26, w9, lsl #7
    movz x11, #0x0100, lsl #16  // 00 00 00 01 ff
    movk x11, #0x00ff, lsl #32
    and  x9, x10, #0xffffffffff
    cmp  x9, x11
    b.ne 2f
    ldr  x9, [x19, #(ST_OUR_IPV6_LL + 8)]
    lsr  x9, x9, #40
    cmp  x9, x10, lsr #40
    cset w9, eq
    orr  w26, w26, w9, lsl #4

2:  ldrb w0, [x22, #14]
    lsr  w0, w0, #4             // version
    mov  w1, w25                // payload_len
    ldrb w2, [x22, #20]         // next_hdr
    mov  w9, #0x98
    tst  w26, w9
    cset w3, ne
    invoke ip6_classify
    cmp  x0, #58                // ICMPv6
    b.ne 99f
    cmp  w25, #8
    b.lo 99f

    // ICMPv6 checksum over the IPv6 pseudo-header and the message (RFC 4443 2.3): drop on mismatch
    add  x0, x22, #22
    add  x1, x22, #38
    mov  w2, w25
    mov  w3, #58
    bl   ipv6_pseudo_sum
    add  x1, x22, #54
    mov  w2, w25
    bl   net_checksum
    cbnz w0, 99f

    add  x0, x22, #54
    bl   read_be16              // (type << 8) | code
    sub  w1, w25, #8
    invoke icmp6_decide
    cmp  x0, #1
    b.eq 10f                    // ICMPv6 Echo Request
    cmp  x0, #2
    b.eq 20f                    // NDP Neighbor Solicitation
    b    99f

10: // ICMPv6 Echo Reply (type = 129, code = 0)
    mov  w0, w26
    invoke icmp6_echo_ok
    cbz  x0, 99f
    add  w24, w25, #54          // total frame len
    cmp  w24, #1514
    b.hi 99f
    add  x0, sp, #64
    mov  x1, x22
    uxtw x2, w24
    bl   mem_copy_bytes

    add  x0, sp, #64
    add  x1, x22, #6            // reply to sender MAC
    mov  w2, #0x86dd
    bl   write_eth_hdr
    mov  w9, #64
    strb w9, [sp, #(64 + 21)]   // hop limit

    // IPv6 src = ST_OUR_IPV6_LL, dst = incoming src (x22 + 22)
    add  x0, sp, #(64 + 22)
    add  x1, x19, #ST_OUR_IPV6_LL
    mov  x2, #16
    bl   mem_copy_bytes
    add  x0, sp, #(64 + 38)
    add  x1, x22, #22
    mov  x2, #16
    bl   mem_copy_bytes

    mov  w9, #129               // Echo Reply
    strb w9, [sp, #(64 + 54)]
    strb wzr, [sp, #(64 + 55)]
    strh wzr, [sp, #(64 + 56)]  // zero checksum
    b    30f

20: // NDP Neighbor Solicitation (RFC 4861 7.1.1): the target, and every option from offset 24 of the message
    add  x0, x22, #62
    add  x1, x19, #ST_OUR_IPV6_LL
    bl   ip6_equal
    orr  w26, w26, w0
    mov  w9, #24
21: cmp  w9, w25
    b.eq 22f
    add  w10, w9, #8            // an option is at least 8 bytes long
    cmp  w10, w25
    b.hi 23f
    add  x11, x22, #54
    add  x11, x11, w9, uxtw
    ldrb w12, [x11, #1]         // length in units of 8 bytes
    cbz  w12, 23f
    ldrb w11, [x11, #0]
    cmp  w11, #1                // source link-layer address
    cset w11, eq
    orr  w26, w26, w11, lsl #5
    add  w9, w9, w12, lsl #3
    cmp  w9, w25
    b.ls 21b
    b    23f
22: orr  w26, w26, #2           // every option fits
23: ldrb w0, [x22, #21]         // hop limit: 255 shows that no router forwarded it
    orr  w0, w0, w25, lsl #8
    mov  w1, w26
    invoke ndp_ns_decide
    cbz  x0, 99f
    mov  w26, w0

    // Build 86-byte NDP Neighbor Advertisement (14B Eth + 40B IPv6 + 32B ICMPv6 NA)
    add  x0, sp, #64
    mov  x1, #88
    bl   mem_zero_bytes

    // Destination: the sender, or all nodes (ff02::1, 33:33:00:00:00:01) when it has no address yet
    movz w9, #0x3333
    str  w9, [sp, #56]
    movz w9, #0x0100
    strh w9, [sp, #60]
    add  x1, sp, #56
    add  x9, x22, #6
    cmp  w26, #1
    csel x1, x9, x1, eq
    add  x0, sp, #64
    mov  w2, #0x86dd
    bl   write_eth_hdr

    mov  w9, #0x60              // IPv6 version 6
    strb w9, [sp, #(64 + 14)]
    mov  w9, #32                // payload_len = 32
    strb w9, [sp, #(64 + 19)]
    mov  w9, #58                // Next Header = ICMPv6
    strb w9, [sp, #(64 + 20)]
    mov  w9, #255               // Hop Limit = 255 (mandatory for RFC 4861 NDP!)
    strb w9, [sp, #(64 + 21)]

    add  x0, sp, #(64 + 22)
    add  x1, x19, #ST_OUR_IPV6_LL
    mov  x2, #16
    bl   mem_copy_bytes
    mov  w9, #0x20              // flags: Override, and Solicited unless it answers a duplicate-address probe
    cmp  w26, #1
    b.eq 24f
    mov  w10, #0x02ff
    strh w10, [sp, #(64 + 38)]
    mov  w10, #1
    strb w10, [sp, #(64 + 53)]
    b    25f
24: add  x0, sp, #(64 + 38)
    add  x1, x22, #22
    mov  x2, #16
    bl   mem_copy_bytes
    mov  w9, #0x60

25: // ICMPv6 NA at sp + 64 + 54: type=136, code=0, csum=0
    strb w9, [sp, #(64 + 58)]
    mov  w9, #136
    strb w9, [sp, #(64 + 54)]
    add  x0, sp, #(64 + 62)
    add  x1, x19, #ST_OUR_IPV6_LL
    mov  x2, #16
    bl   mem_copy_bytes
    // Option 2 (Target Link-Layer Address), len = 1 (8 bytes), 6B MAC
    mov  w9, #2
    strb w9, [sp, #(64 + 78)]
    mov  w9, #1
    strb w9, [sp, #(64 + 79)]
    add  x0, sp, #(64 + 80)
    add  x1, x19, #ST_OUR_MAC_BYTES
    mov  x2, #6
    bl   mem_copy_bytes
    mov  w25, #32
    mov  w24, #86

30: // Checksum and send: w25 = ICMPv6 length, w24 = frame length
    add  x0, sp, #(64 + 22)
    add  x1, sp, #(64 + 38)
    mov  w2, w25
    mov  w3, #58
    bl   ipv6_pseudo_sum
    add  x1, sp, #(64 + 54)
    mov  w2, w25
    bl   net_checksum
    mov  w1, w0
    add  x0, sp, #(64 + 56)
    bl   write_be16
    add  x0, sp, #64
    mov  w1, w24
    bl   ena_tx_frame

99: ldr  x26, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1600
    ret

// ============================================================================
// Main Ethernet Ingress Dispatcher (ARP + IPv4 + IPv6 + Firewall + Dual-Port TCP)
// ============================================================================

net_rx_packet:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x22, x0                // pkt_ptr
    mov  w23, w1                // pkt_len
    bl   net_timers
    cmp  w23, #14
    b.lo 9f

    mov  x0, x22
    bl   read_mac48
    ldr  x1, [x19, #ST_OUR_MAC48]
    invoke eth_dst_class
    mov  w24, w0
    add  x0, x22, #6
    bl   read_mac48
    ldr  x1, [x19, #ST_OUR_MAC48]
    invoke mac_is_host
    mov  x3, x0
    ldrh w0, [x22, #12]
    rev16 w0, w0                // ethertype
    mov  w1, w23
    mov  w2, w24
    invoke eth_classify
    mov  x9, x0
    mov  x0, x22
    mov  w1, w23
    mov  w2, w24
    cmp  x9, #1
    b.eq 1f
    cmp  x9, #2
    b.eq 2f
    cmp  x9, #3
    b.ne 9f
    bl   net_rx_ipv6
    b    9f
1:  bl   net_rx_arp
    b    9f
2:  bl   net_rx_ip4
9:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// x0 = frame, w1 = length, w2 = bf_eth_dst_class
net_rx_arp:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x22, x0
    mov  w23, w2
    cmp  w1, #42
    b.lo 9f
    ldur w9, [x22, #14]         // Ethernet (1), IPv4 (0x0800)
    movz w10, #0x0100
    movk w10, #0x0008, lsl #16
    cmp  w9, w10
    b.ne 9f
    ldrh w9, [x22, #18]         // address lengths 6 and 4
    mov  w10, #0x0406
    cmp  w9, w10
    b.ne 9f

    add  x0, x22, #22           // the sender must be a host other than us
    bl   read_mac48
    ldr  x1, [x19, #ST_OUR_MAC48]
    invoke mac_is_host
    cbz  x0, 9f
    ldrh w24, [x22, #20]
    rev16 w24, w24              // oper
    ldr  w25, [x22, #28]
    rev  w25, w25               // sender_ip
    ldur w26, [x22, #38]
    rev  w26, w26               // target_ip
    add  x0, x22, #32
    bl   read_mac48
    ldr  x9, [x19, #ST_OUR_MAC48]
    cmp  x0, x9
    cset w9, eq
    cmp  w23, #1
    csel w9, w9, wzr, eq        // sent to us, and names our hardware address as its target

    orr  w0, w24, w9, lsl #18
    ldr  w9, [x19, #ST_GW_MAC_VALID]
    cmp  w9, #0
    cset w9, ne
    orr  w0, w0, w9, lsl #16    // gateway_mac_known
    ldr  w9, [x19, #ST_ARP_PENDING]
    orr  w0, w0, w9, lsl #17    // request_outstanding
    orr  x1, x26, x25, lsl #32  // target_ip | sender_ip << 32
    ldr  w2, [x19, #ST_OUR_IP]
    ldr  w9, [x19, #ST_GW_IP]
    orr  x2, x2, x9, lsl #32    // our_ip | gateway_ip << 32
    invoke arp_decide
    cmp  x0, #2
    b.eq 2f
    cmp  x0, #1
    b.ne 9f
    mov  w0, w25                // a request for our address: answer it, learn nothing from it
    add  x1, x22, #22
    mov  w2, #2
    bl   send_arp
    b    9f

2:  add  x9, x19, #ST_GW_MAC_BYTES
    ldur w10, [x22, #22]
    str  w10, [x9, #0]
    ldurh w10, [x22, #26]
    strh w10, [x9, #4]
    str  wzr, [x19, #ST_ARP_PENDING]
    mov  w10, #1
    str  w10, [x19, #ST_GW_MAC_VALID]
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// x0 = frame, w1 = length, w2 = bf_eth_dst_class
net_rx_ip4:
    stp  x29, x30, [sp, #-80]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0
    mov  w23, w2
    cmp  w1, #34
    b.lo 9f
    add  x24, x22, #14          // IPv4 header
    ldrh w25, [x24, #2]
    rev16 w25, w25              // total length
    add  w9, w25, #14
    cmp  w1, w9
    b.lo 9f

    mov  x0, #0                 // 20 bytes: bf_ip4_classify takes no header with options
    mov  x1, x24
    mov  w2, #20
    bl   net_checksum
    ldrb w26, [x24, #9]         // protocol
    cmp  w0, #0
    cset w9, eq
    orr  w26, w26, w9, lsl #8   // header checksum good
    ldrh w9, [x24, #6]
    rev16 w9, w9
    tst  w9, #0x3fff            // MF or an offset: a fragment, never reassembled
    cset w9, ne
    orr  w26, w26, w9, lsl #9
    cmp  w23, #2                // link broadcast
    cset w9, eq
    orr  w26, w26, w9, lsl #11
    ldr  w27, [x24, #12]
    rev  w27, w27               // source
    ldr  w28, [x24, #16]
    rev  w28, w28               // destination
    orr  x28, x28, x27, lsl #32

    // First with the transport-checksum bit (10) assumed good: a packet the policy drops anyway is not worth a pass
    // over its payload.
    orr  w1, w26, #0x400
    bl   1f
    cbz  x0, 9f
    mov  x0, x24
    mov  w1, w25
    bl   ip4_l4_csum_ok
    cbnz w0, 2f
    ldr  w9, [x19, #ST_L4_CSUM_BAD]
    add  w9, w9, #1
    str  w9, [x19, #ST_L4_CSUM_BAD]
2:  orr  w1, w26, w0, lsl #10
    bl   1f
    mov  x9, x0
    mov  x0, x24
    mov  w1, w25
    mov  w2, w27
    mov  x3, x22
    cmp  x9, #6
    b.eq 6f
    cmp  x9, #17
    b.eq 7f
    cmp  x9, #1
    b.ne 9f
    bl   net_rx_icmp
    b    9f
6:  bl   net_rx_tcp
    b    9f
7:  bl   net_rx_dhcp
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #80
    ret

1:  stp  x29, x30, [sp, #-16]!  // w1 = protocol and checks -> x0 = bf_ip4_classify
    ldrb w0, [x24, #0]
    orr  w0, w25, w0, lsl #16
    mov  x2, x28
    ldr  w3, [x19, #ST_OUR_IP]
    invoke ip4_classify
    ldp  x29, x30, [sp], #16
    ret

// Does the CIDR rule deny source address w0? -> w0 = 1 (and the drop is counted)
fw_source_denied:
    ldr  w9, [x19, #ST_FW_DENY_MASK]
    ldr  w10, [x19, #ST_FW_DENY_IP]
    cbz  w9, 1f
    eor  w10, w10, w0
    tst  w10, w9
    b.eq 2f
1:  mov  w0, #0
    ret
2:  mov  w0, #1
fw_count_drop:
    ldr  x9, [x19, #ST_FW_DROPS]
    add  x9, x9, #1
    str  x9, [x19, #ST_FW_DROPS]
    ret

// ICMP echo: x0 = IPv4 header, w1 = total length, w2 = source, x3 = frame
net_rx_icmp:
    sub  sp, sp, #1600
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  w23, w1
    mov  w24, w2
    mov  x25, x3
    mov  w0, w2
    bl   fw_source_denied
    cbnz w0, 9f
    subs w1, w23, #28           // echo data
    b.lo 9f
    ldrh w0, [x22, #20]
    rev16 w0, w0                // type | code
    invoke icmp_decide
    cbz  x0, 9f
    add  w2, w23, #14
    cmp  w2, #1514
    b.hi 9f
    add  x0, sp, #64
    mov  x1, x25
    bl   mem_copy_bytes

    add  x0, sp, #64
    add  x1, x25, #6
    mov  w2, #0x0800
    bl   write_eth_hdr
    add  x11, sp, #(64 + 14)
    strh wzr, [x11, #4]         // identification
    mov  w9, #0x40              // DF
    strh w9, [x11, #6]
    mov  w9, #64
    strb w9, [x11, #8]          // TTL
    strh wzr, [x11, #10]
    ldr  w9, [x19, #ST_OUR_IP]
    rev  w9, w9
    str  w9, [x11, #12]
    rev  w9, w24
    str  w9, [x11, #16]
    strb wzr, [x11, #20]        // echo reply
    strh wzr, [x11, #22]
    mov  x0, #0
    mov  x1, x11
    mov  w2, #20
    bl   net_checksum
    rev16 w0, w0
    strh w0, [sp, #(64 + 14 + 10)]
    mov  x0, #0
    add  x1, sp, #(64 + 34)
    sub  w2, w23, #20
    bl   net_checksum
    rev16 w0, w0
    strh w0, [sp, #(64 + 34 + 2)]
    add  x0, sp, #64
    add  w1, w23, #14
    bl   ena_tx_frame
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1600
    ret

// DHCP: x0 = IPv4 header, w1 = total length, w2 = source.
// Everything is read into registers and the frame first; bf_dhcp_decide and bf_dhcp_lease_ok then judge the message as
// a whole. The network configuration is written once, by the ACK that ends the exchange.
net_rx_dhcp:
    stp  x29, x30, [sp, #-112]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0
    mov  w23, w2                // source
    sub  w24, w1, #20           // UDP length
    cmp  w24, #248
    b.lo 9f
    add  x25, x22, #28          // BOOTP message
    stp  wzr, wzr, [sp, #80]    // [80] subnet mask, [84] router
    stp  wzr, wzr, [sp, #88]    // [88] server identifier, [92] message type
    mov  w26, #0                // checks that hold, as in bf_dhcp_decide

    ldr  w9, [x22, #20]         // ports 67 -> 68
    movz w10, #0x4300
    movk w10, #0x4400, lsl #16
    ldrh w11, [x22, #24]        // the UDP length is that of the packet
    rev16 w11, w11
    cmp  w9, w10
    ccmp w11, w24, #0, eq
    cset w26, eq

    ldr  w9, [x25, #0]          // BOOTREPLY, Ethernet, 6 address bytes
    and  w9, w9, #0xffffff
    movz w10, #0x0102
    movk w10, #0x0006, lsl #16
    cmp  w9, w10
    b.ne 1f
    ldr  w9, [x25, #4]          // our transaction
    rev  w9, w9
    ldr  w10, [x19, #ST_DHCP_XID]
    cmp  w9, w10
    b.ne 1f
    add  x0, x25, #28           // our hardware address
    bl   read_mac48
    ldr  x9, [x19, #ST_OUR_MAC48]
    cmp  x0, x9
    b.ne 1f
    ldr  w9, [x25, #236]        // the magic cookie: options follow
    movz w10, #0x8263
    movk w10, #0x6353, lsl #16
    cmp  w9, w10
    b.ne 1f
    orr  w26, w26, #2

1:  ldr  w27, [x25, #16]
    rev  w27, w27               // address assigned
    ldr  w9, [x22, #16]
    rev  w9, w9                 // IPv4 destination
    cmp  w9, w27
    ccmn w9, #1, #4, ne
    b.ne 2f
    orr  w26, w26, #8

2:  // Options: type (53), mask (1), router (3) and server identifier (54), each at most once, up to the end option
    sub  w28, w24, #8           // bytes of the message
    mov  w10, #240
    mov  w11, #0                // options seen
3:  cmp  w10, w28
    b.hs 6f                     // no end option
    ldrb w12, [x25, w10, uxtw]
    add  w10, w10, #1
    cbz  w12, 3b
    cmp  w12, #255
    b.eq 5f
    cmp  w10, w28
    b.hs 6f
    ldrb w13, [x25, w10, uxtw]  // length
    add  w10, w10, #1
    add  w14, w10, w13
    cmp  w14, w28
    b.hi 6f
    add  x15, x25, w10, uxtw
    mov  w10, w14
    cmp  w12, #53
    b.eq 4f
    cmp  w12, #1
    mov  w16, #1                // which: bit in w11, and the word it is stored in
    mov  w17, #80
    b.eq 31f
    cmp  w12, #3
    mov  w16, #2
    mov  w17, #84
    b.eq 32f
    cmp  w12, #54
    mov  w16, #4
    mov  w17, #88
    b.ne 3b
31: cmp  w13, #4
    b.ne 6f
32: cmp  w13, #4                // the first of possibly several routers
    b.lo 6f
    tst  w13, #3
    b.ne 6f
    tst  w11, w16
    b.ne 6f
    orr  w11, w11, w16
    ldr  w9, [x15]
    rev  w9, w9
    mov  x16, sp
    str  w9, [x16, x17]
    b    3b
4:  cmp  w13, #1
    b.ne 6f
    tbnz w11, #3, 6f
    orr  w11, w11, #8
    ldrb w9, [x15]
    str  w9, [sp, #92]
    b    3b
5:  orr  w26, w26, #4

6:  ldr  w0, [x19, #ST_DHCP_STATE]
    ldr  w9, [sp, #92]
    orr  w0, w0, w9, lsl #8
    orr  w0, w0, w26, lsl #16
    ldr  w1, [x19, #ST_DHCP_SERVER_IP]
    ldr  w9, [sp, #88]
    orr  x1, x1, x9, lsl #32
    ldr  w2, [x19, #ST_OFFER_IP]
    orr  x2, x2, x27, lsl #32
    ldr  w3, [x19, #ST_DHCP_SRC_IP]
    orr  x3, x3, x23, lsl #32
    invoke dhcp_decide
    cbz  x0, 9f
    mov  w26, w0
    mov  w0, w27
    ldp  w1, w2, [sp, #80]
    invoke dhcp_lease_ok
    cbz  x0, 9f
    cmp  w26, #3
    b.eq 7f

    str  w27, [x19, #ST_OFFER_IP]
    ldr  w9, [sp, #88]
    str  w9, [x19, #ST_DHCP_SERVER_IP]
    str  w23, [x19, #ST_DHCP_SRC_IP]
    str  w26, [x19, #ST_DHCP_STATE] // 2 = REQUEST sent
    mov  w0, #3
    bl   send_dhcp
    b    9f

7:  str  w27, [x19, #ST_OUR_IP]
    ldp  w9, w10, [sp, #80]
    str  w9, [x19, #ST_SUBNET_MASK]
    str  w10, [x19, #ST_GW_IP]
    str  w26, [x19, #ST_DHCP_STATE] // 3 = bound
9:  ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #112
    ret

// ============================================================================
// TCP: stateful firewall, IMDSv2 client, 16-slot dual-port (:80 / :443) server
// ============================================================================

// A received segment, at x28 while it is handled
.equ SEG_SRC,               0
.equ SEG_SPORT,             4
.equ SEG_DPORT,             8
.equ SEG_SEQ,               12
.equ SEG_ACK,               16
.equ SEG_FLAGS,             20
.equ SEG_WND,               24
.equ SEG_LEN,               28
.equ SEG_DATA,              32

// Reset the sender of segment x28 (RFC 9293 3.10.7.1), at most NET_RST_BURST at once
tcp_reset_reply:
    ldr  w9, [x28, #SEG_FLAGS]
    tbnz w9, #2, 9f             // never answer a reset
    ldr  w10, [x19, #ST_NET_RST_TOKENS]
    cbz  w10, 9f
    sub  w10, w10, #1
    str  w10, [x19, #ST_NET_RST_TOKENS]
    ldr  w0, [x28, #SEG_SRC]
    ldr  w1, [x28, #SEG_DPORT]
    ldr  w2, [x28, #SEG_SPORT]
    ldr  w3, [x28, #SEG_ACK]
    mov  w4, #0
    mov  w5, #4                 // RST at the sequence number the sender expects
    mov  x6, #0
    mov  w7, #0
    tbnz w9, #4, send_tcp_segment
    mov  w3, #0
    ldr  w4, [x28, #SEG_SEQ]    // no ACK: acknowledge what the segment occupies, SYN and FIN included
    ldr  w10, [x28, #SEG_LEN]
    add  w4, w4, w10
    ubfx w10, w9, #1, #1
    add  w4, w4, w10
    and  w10, w9, #1
    add  w4, w4, w10
    mov  w5, #20                // RST | ACK
    b    send_tcp_segment
9:  ret

// x0 = IPv4 header, w1 = total length, w2 = source
net_rx_tcp:
    stp  x29, x30, [sp, #-128]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    add  x28, sp, #80
    add  x22, x0, #20           // TCP header; bf_ip4_classify and the checksum have proven its 20 bytes
    sub  w9, w1, #20
    ldrb w10, [x22, #12]
    lsr  w10, w10, #4
    lsl  w10, w10, #2           // header length
    cmp  w10, #20
    b.lo 99f
    subs w11, w9, w10
    b.lo 99f
    str  w2, [x28, #SEG_SRC]
    str  w11, [x28, #SEG_LEN]
    add  x12, x22, x10
    str  x12, [x28, #SEG_DATA]
    ldrh w9, [x22, #0]
    ldrh w10, [x22, #2]
    rev16 w9, w9
    rev16 w10, w10
    stp  w9, w10, [x28, #SEG_SPORT]
    ldp  w9, w10, [x22, #4]
    rev  w9, w9
    rev  w10, w10
    stp  w9, w10, [x28, #SEG_SEQ]
    ldrb w9, [x22, #13]
    and  w9, w9, #0x3f
    ldrh w10, [x22, #14]
    rev16 w10, w10
    stp  w9, w10, [x28, #SEG_FLAGS]

    // The metadata address is a peer only of our own client: nothing from it reaches the server below
    movz w9, #IMDS_IP_LO
    movk w9, #IMDS_IP_LO, lsl #16
    cmp  w2, w9
    b.ne 1f
    bl   imds_tcp_rx
    b    99f

1:  // Token bucket and CIDR rule (bf_fw_ingress_decide). Every segment with SYN draws on the bucket, whatever else it carries.
    mov  w0, w2
    bl   fw_source_denied
    cbnz w0, 99f
    ldr  w9, [x28, #SEG_FLAGS]
    ubfx w23, w9, #1, #1        // SYN
    lsl  w2, w23, #2
    ubfx x0, x21, #60, #1       // fw_enabled
    ldr  w1, [x28, #SEG_DPORT]
    ldr  w3, [x19, #ST_FW_SYN_TOKENS]
    invoke fw_ingress_decide
    cmp  x0, #1
    b.eq 2f
    mov  w24, w0
    bl   fw_count_drop
    cbnz w24, 99f               // the bucket is empty: drop silently
    bl   tcp_reset_reply        // a closed port: refuse, so that the client does not hang
    b    99f
2:  ldr  w9, [x28, #SEG_DPORT]  // with the firewall switched off nothing listens on other ports either
    cmp  w9, #80
    b.eq 3f
    cmp  w9, #443
    b.eq 3f
    bl   tcp_reset_reply
    b    99f
3:  ldr  w9, [x19, #ST_FW_SYN_TOKENS]
    cbz  w9, 4f
    sub  w9, w9, w23
    str  w9, [x19, #ST_FW_SYN_TOKENS]

4:  // The slot of this 4-tuple (our address is the only one we have)
    ldp  w9, w10, [x28, #SEG_SRC]
    ldr  w11, [x28, #SEG_DPORT]
    orr  w10, w10, w11, lsl #16 // peer port | local port << 16, as in the slot
    mov  x25, #ST_TCP_TABLE
    add  x25, x19, x25
    mov  x26, #0
5:  ldr  w12, [x25, #TCS_STATE]
    cbz  w12, 6f
    ldp  w12, w13, [x25, #TCS_PEER_IP]
    cmp  w12, w9
    ccmp w13, w10, #0, eq
    b.eq 65f
6:  add  x25, x25, #TCP_SLOT_SIZE
    add  x26, x26, #1
    cmp  x26, #TCP_MAX_SLOTS
    b.lo 5b

    // No connection: what bf_tcp_server_decide says for LISTEN (a pure SYN opens a slot, 2; a reset, 1; nothing)
    ldr  w0, [x28, #SEG_FLAGS]
    lsl  w0, w0, #8
    ldr  w1, [x28, #SEG_SEQ]
    mov  x2, #0
    mov  x3, #0
    invoke tcp_server_decide
    ubfx w9, w0, #8, #8
    cmp  w9, #2
    b.eq 7f
    cmp  w9, #1
    b.ne 99f
    bl   tcp_reset_reply
    b    99f
7:  bl   tcp_open_slot
    b    99f

65: // Decide with the present state of the slot; nothing is written before the decision.
    slot_ext x24, x25
    ldr  w9,  [x25, #TCS_TX_LEN]
    ldrb w10, [x25, #TCS_SEND_FIN]
    orr  w11, w9, w10
    ldr  w12, [x25, #TCS_TX_BASE_SEQ]
    add  w9, w9, w12
    and  w10, w10, #1
    add  w9, w9, w10            // sequence number behind the queued response, FIN included
    ldr  w13, [x28, #SEG_ACK]
    cmp  w11, #0                // a response is queued ...
    cset w23, ne
    cmp  w9, w13                // ... and this ACK does not complete it
    csel w10, wzr, w23, eq
    ldr  w3,  [x25, #TCS_SND_UNA]
    orr  x3, x3, x10, lsl #32
    ldr  w0,  [x25, #TCS_STATE]
    ldp  w9, w10, [x28, #SEG_FLAGS]
    orr  w0, w0, w9, lsl #8
    ldrh w9, [x24, #TCX_MAX_WND]
    orr  w0, w0, w9, lsl #16
    ldr  w9, [x28, #SEG_LEN]
    orr  x0, x0, x9, lsl #32
    ldr  w1, [x28, #SEG_SEQ]
    orr  x1, x1, x13, lsl #32
    ldr  w2, [x25, #TCS_RCV_NXT]
    ldr  w9, [x24, #TCX_SND_MAX]
    orr  x2, x2, x9, lsl #32
    invoke tcp_server_decide
    mov  w27, w0

    // The ACK field, the window and the time count only as far as the policy accepted them (bits 16..19)
    ldrh w22, [x25, #TCS_PEER_WND]
    tbz  w27, #16, 1f
    mrs  x9, cntvct_el0
    str  x9, [x24, #TCX_HEARD]
1:  tbz  w27, #17, 3f
    ldr  w9, [x28, #SEG_WND]
    strh w9, [x25, #TCS_PEER_WND]
    cbz  w9, 2f
    strb wzr, [x24, #TCX_PROBES]
2:  ldrh w10, [x24, #TCX_MAX_WND]
    cmp  w9, w10
    b.ls 3f
    strh w9, [x24, #TCX_MAX_WND]
3:  tbz  w27, #18, 5f
    ldr  w13, [x28, #SEG_ACK]   // new data acknowledged
    str  w13, [x25, #TCS_SND_UNA]
    strb wzr, [x25, #TCS_DUP_ACKS]
    strb wzr, [x25, #TCS_RTX_COUNT]
    mrs  x9, cntvct_el0
    str  x9, [x25, #TCS_LAST_TICK]
    ldr  w9, [x25, #TCS_SND_NXT]
    sub  w9, w13, w9
    cmp  w9, #0
    b.le 4f
    str  w13, [x25, #TCS_SND_NXT]   // it covers bytes sent before a retransmission went back: go on behind them
    ldr  w9, [x25, #TCS_TX_BASE_SEQ]
    sub  w9, w13, w9
    ldr  w10, [x25, #TCS_TX_LEN]
    cmp  w9, w10
    csel w9, w9, w10, ls
    str  w9, [x25, #TCS_TX_SENT]
4:  cbz  w23, 6f
    ldr  w9,  [x25, #TCS_TX_LEN]
    ldrb w10, [x25, #TCS_SEND_FIN]
    ldr  w11, [x25, #TCS_TX_BASE_SEQ]
    add  w9, w9, w11
    and  w10, w10, #1
    add  w9, w9, w10
    cmp  w9, w13
    b.ne 6f
    str  wzr, [x25, #TCS_TX_LEN]    // all of it, FIN included
    str  wzr, [x25, #TCS_TX_SENT]
    strb wzr, [x25, #TCS_SEND_FIN]
    ldrb w9, [x24, #TCX_KEPT]
    cbz  w9, 6f
    mrs  x9, cntvct_el0
    str  x9, [x24, #TCX_SINCE]      // the time for another request begins now, however long the answer took
    b    6f
5:  tbz  w27, #19, 6f
    ldr  w9, [x28, #SEG_WND]    // a window update is not a duplicate ACK
    cmp  w9, w22
    b.ne 6f
    ldr  w9,  [x25, #TCS_SND_UNA]
    ldr  w10, [x25, #TCS_SND_NXT]
    cmp  w9, w10
    b.eq 6f                     // nothing in flight
    ldrb w9, [x25, #TCS_DUP_ACKS]
    cmp  w9, #255
    cinc w9, w9, ne
    strb w9, [x25, #TCS_DUP_ACKS]
    cmp  w9, #3
    b.ne 6f
    mov  x0, x25
    bl   tcp_retransmit_una

6:  and  w9, w27, #0xff
    str  w9, [x25, #TCS_STATE]
    ubfx w10, w27, #8, #8
    cmp  w10, #1
    b.eq 71f
    cmp  w10, #3
    b.eq 73f
    cmp  w10, #4
    b.eq 74f
    cmp  w10, #5
    b.eq 75f
    cmp  w10, #6
    b.eq 76f
    cmp  w10, #7
    b.eq 77f
    cmp  w10, #8
    b.eq 78f
70: ldr  w9, [x25, #TCS_STATE]  // continue the response
    cmp  w9, #2
    b.lo 99f
    mov  x0, x25
    bl   tcp_pump_tx_window
    b    99f

71: bl   tcp_reset_reply
    b    99f

78: ldr  w9, [x25, #TCS_RCV_NXT]    // the peer's FIN
    add  w9, w9, #1
    str  w9, [x25, #TCS_RCV_NXT]
73: mov  x0, x25
    ldr  w3, [x25, #TCS_SND_NXT]
    mov  w5, #16
    bl   tcp_send_bare
    b    70b

75: ldr  w9, [x25, #TCS_RCV_NXT]
    add  w9, w9, #1
    str  w9, [x25, #TCS_RCV_NXT]
751:mov  x0, x25                // close: our FIN is queued like a response, so it is retransmitted and times out
    mov  x1, #0
    mov  w2, #0
    mov  w3, #1
    bl   tcp_queue_buffer
    b    99f

76: bl   tcp_send_syn_ack
    b    99f

77: ldr  x9, [x24, #TCX_CHALLENGED] // challenge ACK (RFC 5961)
    cmp  x9, #0
    cset w0, ne
    mrs  x1, cntvct_el0
    mov  x13, x1
    sub  x1, x1, x9
    ldr  x2, [x19, #ST_TIMER_HZ]
    invoke tcp_challenge_ok
    cbz  x0, 99f
    orr  x13, x13, #1
    str  x13, [x24, #TCX_CHALLENGED]
    ldr  w9, [x19, #ST_NET_CHALLENGES]
    add  w9, w9, #1
    str  w9, [x19, #ST_NET_CHALLENGES]
    mov  x0, x25
    ldr  w3, [x25, #TCS_SND_NXT]
    mov  w5, #16
    bl   tcp_send_bare
    b    99f

74: // Payload in sequence on an established connection with nothing queued
    ldr  w13, [x28, #SEG_LEN]
    ldr  w14, [x25, #TCS_RCV_NXT]
    add  w14, w14, w13
    ldr  w15, [x28, #SEG_FLAGS]
    and  w23, w15, #1           // the peer sends no more after this
    add  w14, w14, w23
    str  w14, [x25, #TCS_RCV_NXT]
    ldr  x22, [x19, #ST_WS_BASE]

    ldrb w9, [x25, #TCS_IS_TLS]
    cbz  w9, 80f

    // --- Port :443 Native TLS 1.3 Path (encrypts directly into the slot's own TX buffer, or a long one that it takes) ---
    mov  x10, #WS_TCP_TX_OFF
    add  x3, x22, x10
    add  x3, x3, x26, lsl #17
    mov  w0, w26                // slot_idx
    ldr  x1, [x28, #SEG_DATA]
    mov  w2, w13                // tcp_payload_len
    bl   tls13_on_tcp_data
    // w0 = outcome (0=MORE, 1=HANDSHAKE_KEEP_OPEN, 2=HTTP_AND_CLOSE, 3=ALERT_CLOSE), w1 = wire_tx_len, x2 = where it is
    str  x2, [sp, #72]
    cbz  w0, 89f
    cmp  w0, #1
    cset w3, ne                 // FIN behind the last segment, except after the handshake flight and when another request may follow
    csel w3, w3, w23, ne
    b.eq 82f
    str  wzr, [x25, #TCS_RX_LEN]
    b    82f

80: // --- Port :80 Plaintext HTTP/1.1 Path (128 KiB RX buffer per slot) ---
    mov  x9, #WS_TCP_RX_OFF
    add  x27, x22, x9
    add  x27, x27, x26, lsl #17
    ldr  w12, [x25, #TCS_RX_LEN]
    add  w15, w12, w13
    mov  w16, #0x20000
    sub  w16, w16, #16          // 131056B max RX per slot
    cmp  w15, w16
    b.hi 81f
    str  w15, [x25, #TCS_RX_LEN]
    add  x0, x27, w12, uxtw
    ldr  x1, [x28, #SEG_DATA]
    uxtw x2, w13
    bl   mem_copy_bytes
    ldr  w15, [x25, #TCS_RX_LEN]
    strb wzr, [x27, w15, uxtw]
    b    811f
81: mov  w15, #0x20000
    sub  w15, w15, #15
    str  w15, [x25, #TCS_RX_LEN]
811:mov  x0, x27
    mov  w1, w15
    bl   http_check_complete
    cbz  x0, 89f

    mov  x0, x27
    ldr  w1, [x25, #TCS_RX_LEN]
    str  wzr, [x25, #TCS_RX_LEN]
    mov  x9, #WS_HTTP_PLAIN_OFF
    add  x2, x22, x9
    mov  x27, x2
    mov  w3, #0                 // is_tls = 0
    bl   beacon_handle_http
    mov  w9, #HTTP_RESP_MAX     // never queue more than one response may be: close without sending instead
    cmp  w0, w9
    csel w1, wzr, w0, hi
    str  w1, [sp, #72]
    mov  w0, w26
    bl   tx_room
    ldr  w2, [sp, #72]
    cbnz x0, 821f
    mov  x0, x27                // no long buffer is free
    bl   http_say_busy
    mov  w2, w0
    str  w2, [sp, #72]
    mov  x9, #WS_TCP_TX_OFF
    add  x0, x22, x9
    add  x0, x0, x26, lsl #17
821:mov  x1, x27
    mov  x27, x0
    bl   mem_copy_bytes
    ldr  w1, [sp, #72]
    str  x27, [sp, #72]
    mov  w3, #1                 // send FIN on final segment

82: mov  w2, w1
    ldr  x1, [sp, #72]
    mov  x0, x25
    bl   tcp_queue_buffer
    b    99f

89: cbnz w23, 751b              // the request is incomplete and can no longer be completed
    b    73b

99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #128
    ret

// Where connection w0 keeps w1 bytes until they are acknowledged: x0 = address, or 0 when they are too many for the buffer of its own and
// every long one is in use.
tx_room:
    stp  x29, x30, [sp, #-16]!
    ldr  x12, [x19, #ST_WS_BASE]
    mov  w9, #TX_SHORT_BYTES
    cmp  w1, w9
    b.hi 1f
    mov  x9, #WS_TCP_TX_OFF
    add  x9, x12, x9
    lsl  w0, w0, #17
    add  x0, x9, w0, uxtw
    b    9f
1:  mov  x9, #WS_TX_LONG_OFF
    add  x12, x12, x9
    mov  x9, #ST_TCP_TABLE
    add  x9, x19, x9
    mov  w10, #TCP_MAX_SLOTS
    mov  w0, #0                 // bit n: a connection has something in long buffer n
2:  ldr  w11, [x9, #TCS_STATE]
    cbz  w11, 3f
    ldr  w11, [x9, #TCS_TX_LEN]
    cbz  w11, 3f
    ldr  x11, [x9, #TCS_TX_BUF_PTR]
    subs x11, x11, x12
    b.lo 3f
    lsr  x11, x11, #22
    mov  w13, #1
    lsl  w13, w13, w11
    orr  w0, w0, w13
3:  add  x9, x9, #TCP_SLOT_SIZE
    subs w10, w10, #1
    b.ne 2b
    invoke tcp_long_free
    cmp  x0, #TX_LONGS
    b.hs 8f
    ldr  x12, [x19, #ST_WS_BASE]
    mov  x9, #WS_TX_LONG_OFF
    add  x12, x12, x9
    add  x0, x12, x0, lsl #22
    b    9f
8:  mov  x0, #0
9:  ldp  x29, x30, [sp], #16
    ret

// Send (again) the SYN-ACK of slot x25: SND_UNA is the initial sequence number until the peer acknowledges it
tcp_send_syn_ack:
    mov  x0, x25
    ldr  w3, [x25, #TCS_SND_UNA]
    mov  w5, #18
    b    tcp_send_bare

// Open a slot for the SYN at x28 and answer it. bf_tcp_evict_rank chooses: the lowest rank wins (0 free, 1 half-open for 2 s,
// 2 closing with nothing queued, 3 idle for 8 s or a younger handshake, 4 keep), the longest idle breaks a tie. When every slot must be kept
// the SYN is dropped: an active connection is never evicted, and a source with more than its share gets no other's slot.
tcp_open_slot:
    stp  x29, x30, [sp, #-96]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x9, #ST_TCP_TABLE
    add  x22, x19, x9
    ldr  w23, [x28, #SEG_SRC]

    mov  w0, #0                 // slots of this source
    mov  w1, #0                 // free slots
    mov  x9, x22
    mov  w10, #TCP_MAX_SLOTS
1:  ldr  w11, [x9, #TCS_STATE]
    cbnz w11, 2f
    add  w1, w1, #1
    b    3f
2:  ldr  w11, [x9, #TCS_PEER_IP]
    cmp  w11, w23
    cinc w0, w0, eq
3:  add  x9, x9, #TCP_SLOT_SIZE
    subs w10, w10, #1
    b.ne 1b
    invoke tcp_over_share
    lsl  w24, w0, #9            // over_share, as bf_tcp_evict_rank takes it

    mov  w27, #4                // best rank so far
    mov  x26, #0                // its slot number
    str  xzr, [sp, #64]         // its idle ticks
    str  xzr, [sp, #72]         // slot number
    mrs  x9, cntvct_el0
    str  x9, [sp, #80]          // now
4:  ldr  x9, [sp, #72]
    add  x25, x22, x9, lsl #6
    slot_ext x10, x25
    ldr  x11, [x25, #TCS_LAST_TICK]
    ldr  x12, [x10, #TCX_HEARD]
    cmp  x11, x12
    csel x11, x11, x12, hi
    ldr  x2, [sp, #80]
    subs x2, x2, x11            // ticks since it last sent or accepted a segment
    csel x2, x2, xzr, hs
    mov  x13, x2
    ldr  w0, [x25, #TCS_STATE]
    orr  w0, w0, w24
    ldr  w9, [x25, #TCS_PEER_IP]
    cmp  w9, w23
    cset w9, eq
    orr  w0, w0, w9, lsl #8     // same_source
    ldr  w1, [x25, #TCS_TX_LEN]
    ldr  x3, [x19, #ST_TIMER_HZ]
    invoke tcp_evict_rank
    cmp  w0, #4
    b.hs 6f
    cmp  w0, w27
    b.hi 6f
    b.lo 5f
    ldr  x9, [sp, #64]
    cmp  x13, x9
    b.ls 6f
5:  mov  w27, w0
    str  x13, [sp, #64]
    ldr  x26, [sp, #72]
6:  ldr  x9, [sp, #72]
    add  x9, x9, #1
    str  x9, [sp, #72]
    cmp  x9, #TCP_MAX_SLOTS
    b.lo 4b
    cmp  w27, #4
    b.lo 7f
    bl   fw_count_drop
    b    9f

7:  add  x25, x22, x26, lsl #6
    slot_ext x24, x25
    stp  xzr, xzr, [x25, #0]
    stp  xzr, xzr, [x25, #16]
    stp  xzr, xzr, [x25, #32]
    stp  xzr, xzr, [x25, #48]
    staddr x9, (ST_PROGRAM + PRG_NEED)
    str  wzr, [x9, x26, lsl #2]
    add  x9, x24, #TCX_SINCE
    stp  xzr, xzr, [x9, #0]
    stp  xzr, xzr, [x9, #16]
    ldp  w9, w10, [x28, #SEG_SRC]
    ldr  w11, [x28, #SEG_DPORT]
    str  w9,  [x25, #TCS_PEER_IP]
    strh w10, [x25, #TCS_PEER_PORT]
    strh w11, [x25, #TCS_LOCAL_PORT]
    cmp  w11, #443
    cset w9, eq
    strb w9, [x25, #TCS_IS_TLS]
    cbz  w9, 8f
    mov  w0, w26
    bl   tls13_session_reset
8:  mov  x0, x25
    bl   tcp_initial_seq
    str  w0, [x25, #TCS_SND_UNA]
    add  w0, w0, #1
    str  w0, [x25, #TCS_SND_NXT]
    str  w0, [x24, #TCX_SND_MAX]
    ldr  w9, [x28, #SEG_SEQ]
    add  w9, w9, #1
    str  w9, [x25, #TCS_RCV_NXT]
    ldr  w9, [x28, #SEG_WND]
    strh w9, [x25, #TCS_PEER_WND]
    strh w9, [x24, #TCX_MAX_WND]
    mrs  x9, cntvct_el0
    str  x9, [x25, #TCS_LAST_TICK]
    str  x9, [x24, #TCX_SINCE]
    str  x9, [x24, #TCX_HEARD]
    mov  w9, #1
    str  w9, [x25, #TCS_STATE]
    bl   tcp_send_syn_ack
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #96
    ret

// ============================================================================
// AWS Nitro IMDSv2 Kernel-Only Client (169.254.169.254:80)
// ============================================================================
// It asks for a session token and for the instance id, which is only displayed. ST_IMDS_CONN_ST: 0 no connection,
// 1 SYN sent, 2 request sent, 3 body complete, 4 malformed or cut short, 5 refused or reset.

// Segment x28 comes from the metadata address
imds_tcp_rx:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    ldr  w22, [x19, #ST_IMDS_CONN_ST]
    sub  w9, w22, #1
    cmp  w9, #1
    b.hi 9f                     // no connection outstanding
    ldp  w9, w10, [x28, #SEG_SPORT]
    ldr  w11, [x19, #ST_IMDS_SPORT]
    cmp  w9, #80
    ccmp w10, w11, #0, eq
    b.ne 9f

    ldr  w9, [x28, #SEG_FLAGS]
    orr  w0, w22, w9, lsl #8
    ldr  w9, [x28, #SEG_LEN]
    orr  w0, w0, w9, lsl #16
    ldp  w1, w9, [x28, #SEG_SEQ]
    orr  x1, x1, x9, lsl #32
    ldr  w2, [x19, #ST_IMDS_RCV_NXT]
    ldr  w9, [x19, #ST_IMDS_SND_NXT]
    orr  x2, x2, x9, lsl #32
    ldr  w3, [x19, #ST_IMDS_SND_UNA]
    invoke imds_segment
    and  w9, w0, #0xff
    ubfx w23, w0, #8, #1        // FIN
    cmp  w9, #1
    b.eq 1f
    cmp  w9, #2
    b.eq 2f
    cmp  w9, #3
    b.eq 7f
    cmp  w9, #4
    b.ne 9f
    mov  w5, #16
    bl   imds_send_bare
    b    9f

1:  ldp  w9, w10, [x28, #SEG_SEQ]
    add  w9, w9, #1
    str  w9, [x19, #ST_IMDS_RCV_NXT]
    str  w10, [x19, #ST_IMDS_SND_UNA]
    mov  w9, #2
    str  w9, [x19, #ST_IMDS_CONN_ST]
    mov  w5, #16
    bl   imds_send_bare
    bl   imds_send_http_req
    b    9f

2:  ldp  w9, w10, [x28, #SEG_SEQ]
    str  w10, [x19, #ST_IMDS_SND_UNA]
    ldr  w24, [x28, #SEG_LEN]
    add  w9, w9, w24
    add  w9, w9, w23
    str  w9, [x19, #ST_IMDS_RCV_NXT]
    ldr  x25, [x28, #SEG_DATA]
    ldr  x26, [x19, #ST_IMDS_PARSE]
3:  cbz  w24, 5f
    ldrb w27, [x25], #1
    sub  w24, w24, #1
    mov  x0, x26
    mov  w1, w27
    invoke imds_http_step
    mov  x13, x26               // the word before this byte
    mov  x26, x0
    and  w9, w26, #15
    cmp  w9, #7
    b.ne 3b                     // still in the head, or refused
    and  w9, w13, #15
    cmp  w9, #7
    b.eq 4f
    ldr  w0, [x19, #ST_IMDS_STEP]   // the head ends here: is this a length the answer may have?
    ubfx x1, x26, #16, #16
    invoke imds_body_len_ok
    cbz  x0, 6f
    b    3b
4:  ldr  w0, [x19, #ST_IMDS_STEP]
    ubfx x1, x13, #32, #16      // its place in the body, below the length accepted above
    mov  w2, w27
    invoke imds_body_char_ok
    cbz  x0, 6f
    ubfx x1, x13, #32, #16      // policies that call others do not preserve x1..x3
    cmp  w1, #IMDS_BODY_MAX
    b.hs 6f
    add  x9, x19, #ST_IMDS_BUF
    strb w27, [x9, w1, uxtw]
    b    3b

5:  str  x26, [x19, #ST_IMDS_PARSE]
    mov  x0, x26
    invoke imds_http_state
    cmp  x0, #2
    b.eq 6f
    cmp  x0, #1
    mov  w22, #3
    b.eq 8f
    cbnz w23, 6f                // it ended before the body was complete
    mov  w5, #16
    bl   imds_send_bare
    b    9f
6:  mov  w22, #4
    b    8f
7:  mov  w22, #5
8:  str  w22, [x19, #ST_IMDS_CONN_ST]
9:  ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

// A segment without payload to the metadata service, w5 = flags
imds_send_bare:
    mov  x6, #0
    mov  w7, #0
imds_send:
    movz w0, #IMDS_IP_LO
    movk w0, #IMDS_IP_LO, lsl #16
    ldr  w1, [x19, #ST_IMDS_SPORT]
    mov  w2, #80
    ldr  w3, [x19, #ST_IMDS_SND_NXT]
    ldr  w4, [x19, #ST_IMDS_RCV_NXT]
    b    send_tcp_segment

imds_send_http_req:
    sub  sp, sp, #544
    stp  x29, x30, [sp, #0]
    add  x0, sp, #32
    ldr  w9, [x19, #ST_IMDS_STEP]
    cmp  w9, #1
    b.ne 1f
    addr x1, str_imds_put_tok
    bl   buf_puts
    b    2f
1:  addr x1, str_imds_get_iid
    bl   buf_puts
    add  x1, x19, #ST_IMDS_TOK_STR
    ldr  w2, [x19, #ST_IMDS_TOK_LEN]
    bl   buf_putn
    addr x1, str_imds_tail
    bl   buf_puts
2:  add  x6, sp, #32
    sub  x7, x0, x6
    str  x7, [sp, #16]
    mov  w5, #24
    bl   imds_send
    ldr  w9, [x19, #ST_IMDS_SND_NXT]
    ldr  w10, [sp, #16]
    add  w9, w9, w10
    str  w9, [x19, #ST_IMDS_SND_NXT]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #544
    ret

// x0 = the counter w0 milliseconds from now
net_deadline:
    ldr  x9, [x19, #ST_TIMER_HZ]
    mul  x9, x9, x0
    mov  x10, #1000
    udiv x9, x9, x10
    mrs  x10, cntvct_el0
    add  x0, x10, x9
    ret

// Receive until the word at x1 is at least w2 or w0 milliseconds have passed -> w0 = 1 when it is
net_receive_until:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    str  x24, [sp, #32]
    mov  x23, x1
    mov  w24, w2
    bl   net_deadline
    mov  x22, x0
1:  bl   imds_advance
    ldr  w9, [x23]
    cmp  w9, w24
    b.hs 3f
    mrs  x9, cntvct_el0
    cmp  x9, x22
    b.hs 4f
    bl   ena_poll_rx
    cbz  w1, 2f
    bl   net_rx_packet
    bl   ena_refill_rx
    b    1b
2:  mov  w0, #100
    bl   delay_us
    b    1b
3:  mov  w0, #1
    b    5f
4:  mov  w0, #0
5:  ldr  x24, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// The next step of the metadata client if one is due; it never waits. net_receive_until calls it during the start and
// net_timers afterwards: on EC2 the service can refuse or fail while a machine starts, so it is asked until the id is known
// or ST_IMDS_TRIES connections are used up. Each has a random port and sequence number of its own, so an answer to an
// earlier one fits no later one, and 800 ms. After any failure the token is wiped and, after a pause, asked for again;
// nothing of a malformed answer is used.
imds_advance:
    ldr  w9, [x19, #ST_IID_LEN]
    cbnz w9, 1f                 // known
    ldr  w9, [x19, #ST_IMDS_CONN_ST]
    ldr  w10, [x19, #ST_IMDS_TRIES]
    orr  w10, w10, w9
    cbz  w10, 1f                // not begun, or given up
    ldr  w10, [x19, #ST_GW_MAC_VALID]
    cbz  w10, 1f
    cmp  w9, #3
    b.hs 2f                     // the connection has ended
    mrs  x10, cntvct_el0
    ldr  x11, [x19, #ST_IMDS_DUE]
    cmp  x10, x11
    b.hs 2f
1:  ret

2:  stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    mov  w22, w9
    mov  w23, #1                // PUT /latest/api/token
    cbz  w22, 5f                // the pause is over
    str  wzr, [x19, #ST_IMDS_CONN_ST]
    cmp  w22, #5
    b.eq 4f
    mov  w5, #17                // done: FIN | ACK, given up: RST | ACK
    mov  w9, #20
    cmp  w22, #3
    csel w5, w5, w9, eq
    bl   imds_send_bare
    cmp  w22, #3
    b.ne 4f

    ldr  x9, [x19, #ST_IMDS_PARSE]
    ubfx x2, x9, #16, #16       // length of the body in ST_IMDS_BUF
    add  x1, x19, #ST_IMDS_BUF
    ldr  w9, [x19, #ST_IMDS_STEP]
    cmp  w9, #2
    b.eq 3f
    str  w2, [x19, #ST_IMDS_TOK_LEN]
    add  x0, x19, #ST_IMDS_TOK_STR
    bl   mem_copy_bytes
    mov  w23, #2                // GET /latest/meta-data/instance-id
    ldr  w9, [x19, #ST_IMDS_TRIES]
    cbnz w9, 5f
    b    4f

3:  str  w2, [x19, #ST_IID_LEN]
    add  x0, x19, #ST_IID_STR
    strb wzr, [x0, x2]
    bl   mem_copy_bytes
    bl   imds_forget
    mov  x0, x21
    mov  x1, #9                 // stage 9 = LIVE
    mov  x2, #128               // bit 7 = imds health ok
    mov  x3, #1
    invoke os_boot_advance
    mov  x21, x0
    ldr  w9, [x19, #ST_IMDS_SETTLED]
    cbz  w9, 41f
    bl   prog_tell_id
    addr x0, str_net_late       // the [NET] line of this start was printed without it
    bl   uart_puts
    addr x0, str_boot_iid
    bl   uart_puts
    add  x0, x19, #ST_IID_STR
    bl   uart_puts
    addr x0, str_crlf
    bl   uart_puts
    b    9f

4:  bl   imds_forget
    cmp  w22, #4
    cset w1, eq
    ldr  w0, [x19, #ST_IMDS_PAUSE]
    invoke imds_pause
    str  w0, [x19, #ST_IMDS_PAUSE]
    bl   net_deadline
    str  x0, [x19, #ST_IMDS_DUE]
    cmp  w22, #4
    b.ne 9f                     // the start does not wait for the long pause after a malformed answer
41: mov  w9, #1
    str  w9, [x19, #ST_IMDS_SETTLED]
    b    9f

5:  str  w23, [x19, #ST_IMDS_STEP]
    ldr  w9, [x19, #ST_IMDS_TRIES]
    sub  w9, w9, #1
    str  w9, [x19, #ST_IMDS_TRIES]
    add  x0, sp, #32
    mov  x1, #8
    bl   crypto_random
    ldp  w9, w3, [sp, #32]
    orr  w9, w9, #0xffffc000    // port 49152..65535
    and  w9, w9, #0xffff
    str  w9, [x19, #ST_IMDS_SPORT]
    str  w3, [x19, #ST_IMDS_SND_UNA]
    str  w3, [x19, #ST_IMDS_SND_NXT]
    str  wzr, [x19, #ST_IMDS_RCV_NXT]
    str  xzr, [x19, #ST_IMDS_PARSE]
    mov  w9, #1
    str  w9, [x19, #ST_IMDS_CONN_ST]
    mov  w5, #2
    bl   imds_send_bare
    ldr  w9, [x19, #ST_IMDS_SND_UNA]
    add  w9, w9, #1
    str  w9, [x19, #ST_IMDS_SND_NXT]
    mov  w0, #800
    bl   net_deadline
    str  x0, [x19, #ST_IMDS_DUE]
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Wipe the session token and the last answer
imds_forget:
    str  x30, [sp, #-16]!
    str  wzr, [x19, #ST_IMDS_TOK_LEN]
    add  x0, x19, #ST_IMDS_TOK_STR
    mov  x1, #128
    bl   mem_zero_bytes
    add  x0, x19, #ST_IMDS_BUF
    mov  x1, #128
    bl   mem_zero_bytes
    ldr  x30, [sp], #16
    ret

// DHCP, the gateway's MAC and the instance id. Every wait is bounded; what fails here leaves the machine without a
// network or without a name, never with a credential.
net_boot_bringup:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]

    ldr  x9, [x19, #ST_ENA_REGS]
    cbz  x9, 9f
    mov  x0, #ST_NET_ISN_KEY
    add  x0, x19, x0
    mov  x1, #32
    bl   crypto_random
    str  wzr, [x19, #ST_IID_LEN]
    strb wzr, [x19, #ST_IID_STR]
    str  wzr, [x19, #ST_IMDS_TOK_LEN]
    str  wzr, [x19, #ST_IMDS_CONN_ST]
    str  wzr, [x19, #ST_IMDS_TRIES]
    str  wzr, [x19, #ST_IMDS_PAUSE]
    str  xzr, [x19, #ST_IMDS_DUE]
    str  wzr, [x19, #ST_IMDS_SETTLED]

    mov  w22, #5
1:  mov  x0, #ST_DHCP_XID       // a transaction id nobody can guess, a new one for every attempt
    add  x0, x19, x0
    mov  x1, #4
    bl   crypto_random
    mov  w9, #1
    str  w9, [x19, #ST_DHCP_STATE]
    str  wzr, [x19, #ST_DHCP_SERVER_IP]
    str  wzr, [x19, #ST_OFFER_IP]
    mov  w0, #1
    bl   send_dhcp
    mov  w0, #1000
    add  x1, x19, #ST_DHCP_STATE
    mov  w2, #3
    bl   net_receive_until
    cbnz w0, 2f
    subs w22, w22, #1
    b.ne 1b
    str  wzr, [x19, #ST_DHCP_STATE] // no exchange is open any more
    b    9f

2:  mov  w9, #IMDS_CONNECTIONS
    str  w9, [x19, #ST_IMDS_TRIES]  // imds_advance asks as soon as the gateway is known
    mov  w22, #5
3:  bl   arp_ask_gateway
    mov  w0, #300
    add  x1, x19, #ST_GW_MAC_VALID
    mov  w2, #1
    bl   net_receive_until
    cbnz w0, 4f
    subs w22, w22, #1
    b.ne 3b
    b    5f                     // net_timers keeps asking

4:  mov  w0, #IMDS_BOOT_WAIT_MS
    staddr x1, ST_IMDS_SETTLED
    mov  w2, #1
    bl   net_receive_until
5:  mov  w9, #1
    str  w9, [x19, #ST_IMDS_SETTLED]

    mov  x0, x21
    mov  x1, #9                 // stage 9 = LIVE
    mov  x2, #128               // imds_advance sets bit 7 when it has the id
    mov  x3, #0
    invoke os_boot_advance
    mov  x21, x0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret
