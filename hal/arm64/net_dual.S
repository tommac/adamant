// ============================================================================
// Adamant OS 1.0 — Dual-Stack IPv4/IPv6, ICMPv6/NDP, Stateful DDoS Firewall,
// DHCPv4, ARP, AWS Nitro IMDSv2 & 16-Slot Dual-Port (:80 HTTP / :443 TLS 1.3) TCP
// ============================================================================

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
    ldr  w1, [x19, #ST_IP_ID]
    add  w1, w1, #1
    str  w1, [x19, #ST_IP_ID]
    add  x0, sp, #(32 + 14 + 4)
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

    add  x10, sp, #80
    ldr  w9, [x19, #ST_GW_MAC_VALID]
    add  x1, x19, #ST_GW_MAC_BYTES
    cbnz w9, 1f
    mov  x1, #0
1:  mov  x0, x10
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
    ldr  w1, [x19, #ST_IP_ID]
    add  w1, w1, #1
    str  w1, [x19, #ST_IP_ID]
    add  x0, sp, #(94 + 4)
    bl   write_be16
    add  x11, sp, #94
    mov  w9, #0x40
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

    ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1600
    ret

// Queue & ACK-pace a buffer (up to 4 MiB) over an active TCP slot:
// Input: x0 = tcp_slot_ptr, x1 = buf_ptr, w2 = total_len, w3 = send_fin_on_last (0/1)
tcp_send_buffer:
tcp_queue_buffer:
    stp  x29, x30, [sp, #-32]!
    str  x25, [sp, #16]
    mov  x25, x0                // slot_ptr

    ldr  w9, [x25, #TCS_SND_NXT]
    str  w9, [x25, #TCS_SND_UNA]
    str  w9, [x25, #TCS_TX_BASE_SEQ]
    str  x1, [x25, #TCS_TX_BUF_PTR]
    str  w2, [x25, #TCS_TX_LEN]
    str  wzr, [x25, #TCS_TX_SENT]
    and  w3, w3, #1
    strb w3, [x25, #TCS_SEND_FIN]
    strb wzr, [x25, #TCS_DUP_ACKS]
    mrs  x10, cntpct_el0
    str  x10, [x25, #TCS_LAST_TICK]

    cbnz w2, 1f
    cbz  w3, 9f
    mov  w10, #3
    strb w10, [x25, #TCS_SEND_FIN]
    str  w10, [x25, #TCS_STATE]
    ldr  w0, [x25, #TCS_PEER_IP]
    ldrh w1, [x25, #TCS_LOCAL_PORT]
    ldrh w2, [x25, #TCS_PEER_PORT]
    mov  w3, w9
    add  w9, w9, #1
    str  w9, [x25, #TCS_SND_NXT]
    ldr  w4, [x25, #TCS_RCV_NXT]
    mov  w5, #17                // FIN | ACK
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    b    9f

1:  mov  x0, x25
    bl   tcp_pump_tx_window

9:  ldr  x25, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Pump unsent TCP segments within min(peer_wnd, 16320) & ENA TX ring headroom via BAIFAI bf_tcp_tx_window_step!
// Input: x0 = tcp_slot_ptr
tcp_pump_tx_window:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    mov  x25, x0                // slot_ptr

1:  bl   ena_reap_tx
    ldr  w9,  [x19, #ST_ENA_TX_PROD]
    ldr  w10, [x19, #ST_ENA_TX_CONS]
    sub  w11, w9, w10
    cmp  w11, #14               // keep <= 14 segments in ENA's 16-slot TX bounce ring
    b.hs 9f

    ldr  w23, [x25, #TCS_TX_LEN]
    cbz  w23, 9f
    ldr  w26, [x25, #TCS_TX_SENT]
    cmp  w26, w23
    b.hs 9f

    ldr  w9,  [x25, #TCS_SND_NXT]
    ldr  w10, [x25, #TCS_SND_UNA]
    sub  w2,  w9, w10           // in_flight_bytes
    ldrh w3,  [x25, #TCS_PEER_WND]
    cbnz w3,  11f
    mov  w3,  #1360
11: mov  w11, #16320            // 12 * 1360B max per window burst
    cmp  w3,  w11
    csel w3,  w3, w11, ls

    mov  w0, w23                // total_len
    mov  w1, w26                // sent_off
    invoke tcp_tx_window_step
    and  w27, w0, #0xffff       // next_chunk_len
    cbz  w27, 9f
    ubfx w24, w0, #16, #1       // is_final_segment

    mov  w5, #24                // PSH | ACK
    cbz  w24, 2f
    ldrb w9, [x25, #TCS_SEND_FIN]
    tbz  w9, #0, 2f
    mov  w5, #25                // FIN | PSH | ACK on final segment!
    orr  w9, w9, #2             // mark FIN_SENT
    strb w9, [x25, #TCS_SEND_FIN]
    mov  w10, #3                // transition ESTAB -> CLOSING once final segment + FIN leaves
    str  w10, [x25, #TCS_STATE]

2:  ldr  x22, [x25, #TCS_TX_BUF_PTR]
    add  x6,  x22, w26, uxtw    // payload_ptr
    ldr  w11, [x25, #TCS_TX_BASE_SEQ]
    add  w3,  w11, w26          // seg_seq = base_seq + sent_off
    add  w26, w26, w27
    str  w26, [x25, #TCS_TX_SENT]
    and  w9,  w5, #1
    add  w10, w11, w26
    add  w10, w10, w9
    str  w10, [x25, #TCS_SND_NXT]
    mrs  x9,  cntpct_el0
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

// Retransmit 1 segment at TCS_SND_UNA on 3 duplicate ACKs (RFC 5681 Fast Retransmit)
tcp_retransmit_una:
    stp  x29, x30, [sp, #-32]!
    str  x25, [sp, #16]
    mov  x25, x0

    ldr  w9,  [x25, #TCS_TX_LEN]
    cbz  w9,  9f
    ldr  w3,  [x25, #TCS_SND_UNA]
    ldr  w10, [x25, #TCS_TX_BASE_SEQ]
    sub  w11, w3, w10           // una_off
    cmp  w11, w9
    b.hi 9f
    b.lo 1f
    // una_off == TCS_TX_LEN: only FIN remains unacknowledged
    ldrb w12, [x25, #TCS_SEND_FIN]
    tbz  w12, #0, 9f
    mov  w5, #17                // FIN | ACK
    mov  x6, #0
    mov  w7, #0
    b    2f

1:  sub  w12, w9, w11           // rem
    mov  w13, #1360
    cmp  w12, w13
    csel w7,  w12, w13, ls      // chunk_len
    mov  w5,  #24               // PSH | ACK
    add  w14, w11, w7
    cmp  w14, w9
    b.lo 15f
    ldrb w15, [x25, #TCS_SEND_FIN]
    tbz  w15, #0, 15f
    mov  w5,  #25               // FIN | PSH | ACK
15: ldr  x16, [x25, #TCS_TX_BUF_PTR]
    add  x6,  x16, w11, uxtw

2:  mrs  x14, cntpct_el0
    str  x14, [x25, #TCS_LAST_TICK]
    ldr  w0,  [x25, #TCS_PEER_IP]
    ldrh w1,  [x25, #TCS_LOCAL_PORT]
    ldrh w2,  [x25, #TCS_PEER_PORT]
    ldr  w4,  [x25, #TCS_RCV_NXT]
    bl   send_tcp_segment

9:  ldr  x25, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret

// Periodic TCP TX drain & hardware EL1 250 ms RTO loss recovery / 8s dead-slot reaper
tcp_periodic_tick:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]

    bl   ena_reap_tx
    mov  x22, #ST_TCP_TABLE
    add  x22, x19, x22
    mov  x23, #0                // slot index

1:  add  x25, x22, x23, lsl #6
    ldr  w9,  [x25, #TCS_STATE]
    cbz  w9,  8f
    ldr  w10, [x25, #TCS_TX_LEN]
    cbz  w10, 8f

    ldr  w11, [x25, #TCS_TX_SENT]
    cmp  w11, w10
    b.hs 2f
    mov  x0,  x25
    bl   tcp_pump_tx_window

2:  // Hardware EL1/EL2 timer RTO (250 ms) & dead-peer expiry (8 s)
    mrs  x9,  CurrentEL
    ubfx x9,  x9, #2, #2
    cbz  x9,  8f                // skip wall-clock RTO under user-mode EL0 Unicorn
    ldr  x24, [x19, #ST_TIMER_HZ]
    cbz  x24, 8f
    ldr  w9,  [x25, #TCS_SND_UNA]
    ldr  w10, [x25, #TCS_SND_NXT]
    cmp  w9,  w10
    b.eq 8f

    mrs  x11, cntpct_el0
    ldr  x12, [x25, #TCS_LAST_TICK]
    sub  x11, x11, x12          // elapsed ticks
    lsl  x13, x24, #3           // 8 seconds
    cmp  x11, x13
    b.lo 3f
    str  wzr, [x25, #TCS_TX_LEN]
    str  wzr, [x25, #TCS_STATE]
    b    8f

3:  lsr  x13, x24, #2           // 250 ms RTO
    cmp  x11, x13
    b.lo 8f
    ldr  w14, [x25, #TCS_TX_BASE_SEQ]
    sub  w15, w9, w14           // una_off
    ldr  w16, [x25, #TCS_TX_LEN]
    cmp  w15, w16
    b.hi 8f
    str  w15, [x25, #TCS_TX_SENT]
    str  w9,  [x25, #TCS_SND_NXT]
    ldrb w17, [x25, #TCS_SEND_FIN]
    and  w17, w17, #1
    strb w17, [x25, #TCS_SEND_FIN]
    strb wzr, [x25, #TCS_DUP_ACKS]
    mrs  x11, cntpct_el0
    str  x11, [x25, #TCS_LAST_TICK]
    mov  x0,  x25
    bl   tcp_pump_tx_window

8:  add  x23, x23, #1
    cmp  x23, #TCP_MAX_SLOTS
    b.lo 1b

    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

// Compute 128-bit double-FNV digest via BAIFAI bf_fnv64_step:
// Input: x0 = ptr, w1 = len -> Output: x0 = hash_lo, x1 = hash_hi
hash_token_128:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0
    mov  w23, w1

    movz x24, #0x2325
    movk x24, #0x8422, lsl #16
    movk x24, #0x9ce4, lsl #32
    movk x24, #0xcbf2, lsl #48
    mov  x9, #0x5555
    eor  x25, x24, x9

    mov  w9, #0
1:  cmp  w9, w23
    b.hs 2f
    str  w9, [sp, #-16]!
    ldrb w1, [x22, w9, uxtw]
    mov  x0, x24
    invoke fnv64_step
    mov  x24, x0
    ldr  w9, [sp]
    ldrb w1, [x22, w9, uxtw]
    mov  w10, #0xa5
    eor  w1, w1, w10
    mov  x0, x25
    invoke fnv64_step
    mov  x25, x0
    ldr  w9, [sp], #16
    add  w9, w9, #1
    b    1b

2:  mov  x0, x24
    mov  x1, x25
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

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

// Handle incoming IPv6 packet (x0 = eth_frame_ptr, w1 = pkt_len)
// Verified by BAIFAI bf_ip6_classify & bf_icmp6_decide!
net_rx_ipv6:
    sub  sp, sp, #1600
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  x22, x0                // eth_frame
    mov  w23, w1                // pkt_len
    cmp  w23, #54
    b.lo 99f

    ldr  x9, [x19, #ST_IPV6_PKTS]
    add  x9, x9, #1
    str  x9, [x19, #ST_IPV6_PKTS]

    ldrb w24, [x22, #14]
    lsr  w24, w24, #4           // ver
    add  x0, x22, #18
    bl   read_be16
    mov  w25, w0                // payload_len
    add  w9, w25, #54
    cmp  w23, w9
    b.lo 99f

    // Check dst_for_us: matches ST_OUR_IPV6_LL (16B at x22+38) OR link-local multicast ff02::/16
    ldrb w9,  [x22, #38]
    ldrb w10, [x22, #39]
    cmp  w9, #0xff
    b.ne 1f
    cmp  w10, #0x02
    b.ne 1f
    mov  w3, #1
    b    2f
1:  add  x9, x19, #ST_OUR_IPV6_LL
    ldur x10, [x22, #38]
    ldur x11, [x9, #0]
    eor  x10, x10, x11
    ldur x12, [x22, #46]
    ldur x13, [x9, #8]
    eor  x12, x12, x13
    orr  x10, x10, x12
    cmp  x10, #0
    cset w3, eq

2:  mov  w0, w24                // ver
    mov  w1, w25                // payload_len
    ldrb w2, [x22, #20]         // next_hdr
    invoke ip6_classify
    cmp  x0, #58                // ICMPv6
    b.ne 99f
    cmp  w25, #8
    b.lo 99f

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
    b    99f

20: // NDP Neighbor Solicitation (RFC 4861): verify 16B Target Address (x22 + 62) == ST_OUR_IPV6_LL
    cmp  w25, #24
    b.lo 99f
    add  x9, x19, #ST_OUR_IPV6_LL
    ldur x10, [x22, #62]
    ldur x11, [x9, #0]
    eor  x10, x10, x11
    ldur x12, [x22, #70]
    ldur x13, [x9, #8]
    eor  x12, x12, x13
    orr  x10, x10, x12
    cbnz x10, 99f

    // Build 86-byte NDP Neighbor Advertisement (14B Eth + 40B IPv6 + 32B ICMPv6 NA)
    add  x0, sp, #64
    mov  x1, #88
    bl   mem_zero_bytes

    add  x0, sp, #64
    add  x1, x22, #6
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
    add  x0, sp, #(64 + 38)
    add  x1, x22, #22
    mov  x2, #16
    bl   mem_copy_bytes

    // ICMPv6 NA at sp + 64 + 54: type=136, code=0, csum=0, flags=0x60000000 (Solicited|Override)
    mov  w9, #136
    strb w9, [sp, #(64 + 54)]
    mov  w9, #0x60
    strb w9, [sp, #(64 + 58)]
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

    add  x0, sp, #(64 + 22)
    add  x1, sp, #(64 + 38)
    mov  w2, #32
    mov  w3, #58
    bl   ipv6_pseudo_sum
    add  x1, sp, #(64 + 54)
    mov  w2, #32
    bl   net_checksum
    mov  w1, w0
    add  x0, sp, #(64 + 56)
    bl   write_be16

    add  x0, sp, #64
    mov  w1, #86
    bl   ena_tx_frame

99: ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1600
    ret

// ============================================================================
// Main Ethernet Ingress Dispatcher (ARP + IPv4 + IPv6 + Firewall + Dual-Port TCP)
// ============================================================================

net_rx_packet:
    sub  sp, sp, #1600
    stp  x29, x30, [sp, #0]
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    stp  x26, x27, [sp, #48]
    str  x28, [sp, #64]
    mov  x22, x0                // pkt_ptr
    mov  w23, w1                // pkt_len
    cmp  w23, #14
    b.lo 99f

    add  x0, x22, #12
    bl   read_be16              // ethertype
    mov  w1, w23                // pkt_len
    invoke eth_classify
    cmp  x0, #1
    b.eq 10f                    // ARP
    cmp  x0, #2
    b.eq 20f                    // IPv4
    cmp  x0, #3
    b.ne 99f
    mov  x0, x22
    mov  w1, w23
    bl   net_rx_ipv6
    b    99f

// --- ARP Handler (verified by BAIFAI bf_arp_decide) ---
10: cmp  w23, #42
    b.lo 99f
    add  x0, x22, #14
    bl   read_be16
    cmp  w0, #1
    b.ne 99f
    add  x0, x22, #16
    bl   read_be16
    cmp  w0, #0x0800
    b.ne 99f
    ldrb w9, [x22, #18]
    cmp  w9, #6
    b.ne 99f
    ldrb w9, [x22, #19]
    cmp  w9, #4
    b.ne 99f

    add  x0, x22, #20
    bl   read_be16
    mov  w24, w0                // oper
    add  x0, x22, #28
    bl   read_be32
    mov  w25, w0                // sender_ip
    add  x0, x22, #38
    bl   read_be32
    mov  w26, w0                // target_ip

    mov  w0, w24
    mov  w1, w26
    ldr  w2, [x19, #ST_OUR_IP]
    invoke arp_decide
    cmp  x0, #2
    b.eq 11f
    cmp  x0, #1
    b.eq 12f
    b    99f

11: // ARP Reply: if sender_ip == ST_GW_IP (or GW MAC not yet learned), record GW MAC!
    ldr  w9, [x19, #ST_GW_IP]
    cbz  w9, 115f
    cmp  w25, w9
    b.ne 99f
115:add  x9, x19, #ST_GW_MAC_BYTES
    ldur w10, [x22, #22]
    str  w10, [x9, #0]
    ldurh w10, [x22, #26]
    strh w10, [x9, #4]
    mov  w10, #1
    str  w10, [x19, #ST_GW_MAC_VALID]
    b    99f

12: // ARP Request for our IP: send ARP Reply (oper = 2)
    mov  w0, w25
    add  x1, x22, #22
    mov  w2, #2
    bl   send_arp
    b    99f

// --- IPv4 Handler (verified by BAIFAI bf_ip4_classify) ---
20: cmp  w23, #34
    b.lo 99f
    add  x24, x22, #14
    ldrb w9, [x24, #0]
    lsr  w25, w9, #4            // ver
    and  w26, w9, #15           // ihl
    lsl  w27, w26, #2           // ip_hdr_bytes
    add  w9, w27, #14
    cmp  w23, w9
    b.lo 99f

    add  x0, x24, #2
    bl   read_be16
    mov  w28, w0                // ip_total_len
    add  w9, w28, #14
    cmp  w23, w9
    b.lo 99f

    mov  x0, #0
    mov  x1, x24
    mov  w2, w27
    bl   net_checksum
    cmp  w0, #0
    cset w9, eq
    ldrb w10, [x24, #9]
    orr  w10, w10, w9, lsl #8
    str  w10, [sp, #72]

    add  x0, x24, #12
    bl   read_be32
    str  w0, [sp, #76]          // src_ip
    add  x0, x24, #16
    bl   read_be32
    mov  w2, w0                 // dst_ip

    lsl  w0, w25, #20
    orr  w0, w0, w26, lsl #16
    orr  w0, w0, w28
    ldr  w1, [sp, #72]
    ldr  w3, [x19, #ST_OUR_IP]
    invoke ip4_classify
    cmp  x0, #1
    b.eq 30f                    // ICMPv4
    cmp  x0, #17
    b.eq 40f                    // UDP (DHCPv4)
    cmp  x0, #6
    b.eq 50f                    // TCP (:80, :443, IMDSv2)
    b    99f

// --- ICMPv4 Echo Handler ---
30: // Also enforce CIDR deny rule on ICMP if blocked!
    ldr  w9, [x19, #ST_FW_DENY_MASK]
    cbz  w9, 305f
    ldr  w10, [sp, #76]
    ldr  w11, [x19, #ST_FW_DENY_IP]
    and  w10, w10, w9
    and  w11, w11, w9
    cmp  w10, w11
    b.ne 305f
    ldr  x9, [x19, #ST_FW_DROPS]
    add  x9, x9, #1
    str  x9, [x19, #ST_FW_DROPS]
    b    99f

305:sub  w25, w28, w27
    cmp  w25, #8
    b.lo 99f
    add  x26, x24, w27, uxtw
    mov  x0, x26
    bl   read_be16
    sub  w1, w25, #8
    invoke icmp_decide
    cbz  x0, 99f

    add  x10, sp, #80
    add  w11, w28, #14
    cmp  w11, #1514
    b.hi 99f
    mov  x0, x10
    mov  x1, x22
    uxtw x2, w11
    bl   mem_copy_bytes

    add  x0, sp, #80
    add  x1, x22, #6
    mov  w2, #0x0800
    bl   write_eth_hdr
    add  x0, sp, #(80 + 14 + 12)
    ldr  w1, [x19, #ST_OUR_IP]
    bl   write_be32
    add  x0, sp, #(80 + 14 + 16)
    ldr  w1, [sp, #76]
    bl   write_be32
    add  x11, sp, #(80 + 14)
    strh wzr, [x11, #10]
    mov  x0, #0
    mov  x1, x11
    mov  w2, w27
    bl   net_checksum
    mov  w1, w0
    add  x0, sp, #(80 + 14 + 10)
    bl   write_be16

    add  x12, sp, #(80 + 14)
    add  x12, x12, w27, uxtw
    strb wzr, [x12, #0]
    strh wzr, [x12, #2]
    mov  x0, #0
    mov  x1, x12
    mov  w2, w25
    bl   net_checksum
    mov  w1, w0
    add  x12, sp, #(80 + 14)
    add  x12, x12, w27, uxtw
    add  x0, x12, #2
    bl   write_be16

    add  x0, sp, #80
    add  w1, w28, #14
    bl   ena_tx_frame
    b    99f

// --- UDP / DHCPv4 Handler ---
40: sub  w25, w28, w27
    cmp  w25, #248
    b.lo 99f
    add  x26, x24, w27, uxtw
    add  x0, x26, #2
    bl   read_be16
    cmp  w0, #68
    b.ne 99f
    add  x26, x26, #8
    ldrb w9, [x26, #0]
    cmp  w9, #2
    b.ne 99f
    add  x0, x26, #236
    bl   read_be32
    movz w9, #0x5363
    movk w9, #0x6382, lsl #16
    cmp  w0, w9
    b.ne 99f

    add  x0, x26, #4
    bl   read_be32
    str  w0, [sp, #80]
    add  x0, x26, #16
    bl   read_be32
    str  w0, [sp, #84]

    str  wzr, [sp, #88]
    str  wzr, [sp, #92]
    str  wzr, [sp, #96]
    str  wzr, [sp, #100]
    sub  w9, w25, #8
    mov  w10, #240
41: cmp  w10, w9
    b.hs 45f
    ldrb w11, [x26, w10, uxtw]
    add  w10, w10, #1
    cbz  w11, 41b
    cmp  w11, #255
    b.eq 45f
    cmp  w10, w9
    b.hs 45f
    ldrb w12, [x26, w10, uxtw]
    add  w10, w10, #1
    add  w13, w10, w12
    cmp  w13, w9
    b.hi 45f

    cmp  w11, #53
    b.ne 42f
    cmp  w12, #1
    b.lo 44f
    ldrb w14, [x26, w10, uxtw]
    str  w14, [sp, #88]
    b    44f
42: cmp  w11, #1
    b.ne 43f
    cmp  w12, #4
    b.lo 44f
    stp  x9, x10, [sp, #112]
    str  x13, [sp, #128]
    add  x0, x26, w10, uxtw
    bl   read_be32
    str  w0, [sp, #92]
    ldp  x9, x10, [sp, #112]
    ldr  x13, [sp, #128]
    b    44f
43: cmp  w11, #3
    b.ne 435f
    cmp  w12, #4
    b.lo 44f
    stp  x9, x10, [sp, #112]
    str  x13, [sp, #128]
    add  x0, x26, w10, uxtw
    bl   read_be32
    str  w0, [sp, #96]
    ldp  x9, x10, [sp, #112]
    ldr  x13, [sp, #128]
    b    44f
435:cmp  w11, #54
    b.ne 44f
    cmp  w12, #4
    b.lo 44f
    stp  x9, x10, [sp, #112]
    str  x13, [sp, #128]
    add  x0, x26, w10, uxtw
    bl   read_be32
    str  w0, [sp, #100]
    ldp  x9, x10, [sp, #112]
    ldr  x13, [sp, #128]
44: mov  w10, w13
    b    41b

45: ldr  w0, [x19, #ST_DHCP_STATE]
    ldr  w1, [sp, #88]
    ldr  w2, [sp, #80]
    ldr  w3, [x19, #ST_DHCP_XID]
    invoke dhcp_decide
    cmp  x0, #2
    b.eq 46f
    cmp  x0, #3
    b.eq 47f
    b    99f

46: ldr  w9, [sp, #84]
    cbz  w9, 99f
    str  w9, [x19, #ST_OFFER_IP]
    ldr  w9, [sp, #100]
    cbz  w9, 461f
    str  w9, [x19, #ST_DHCP_SERVER_IP]
461:ldr  w9, [sp, #92]
    cbz  w9, 462f
    str  w9, [x19, #ST_SUBNET_MASK]
462:ldr  w9, [sp, #96]
    cbz  w9, 463f
    str  w9, [x19, #ST_GW_IP]
463:mov  w9, #2
    str  w9, [x19, #ST_DHCP_STATE]
    mov  w0, #3
    bl   send_dhcp
    b    99f

47: ldr  w9, [sp, #84]
    cbz  w9, 99f
    str  w9, [x19, #ST_OUR_IP]
    ldr  w9, [sp, #92]
    cbz  w9, 471f
    str  w9, [x19, #ST_SUBNET_MASK]
471:ldr  w9, [sp, #96]
    cbz  w9, 472f
    str  w9, [x19, #ST_GW_IP]
472:mov  w9, #3
    str  w9, [x19, #ST_DHCP_STATE]
    b    99f

// --- TCP Handler (IMDSv2 Client + Stateful Firewall + 16-Slot Dual-Port :80 / :443 Server) ---
50: sub  w25, w28, w27
    cmp  w25, #20
    b.lo 99f
    add  x26, x24, w27, uxtw
    ldrb w9, [x26, #12]
    lsr  w9, w9, #4
    lsl  w9, w9, #2
    cmp  w9, #20
    b.lo 99f
    cmp  w25, w9
    b.lo 99f
    sub  w27, w25, w9           // tcp_payload_len
    add  x28, x26, w9, uxtw     // tcp_payload_ptr
    str  w27, [sp, #80]

    mov  x0, x26
    bl   read_be16
    str  w0, [sp, #84]          // sport
    add  x0, x26, #2
    bl   read_be16
    str  w0, [sp, #88]          // dport
    add  x0, x26, #4
    bl   read_be32
    str  w0, [sp, #92]          // seg_seq
    add  x0, x26, #8
    bl   read_be32
    str  w0, [sp, #96]          // seg_ack
    ldrb w9, [x26, #13]
    str  w9, [sp, #100]         // tcp_flags
    add  x0, x26, #14
    bl   read_be16
    str  w0, [sp, #108]         // peer_wnd

    // 1. Check kernel-only IMDSv2 client response (169.254.169.254:80 -> ST_IMDS_SPORT)
    ldr  w9, [sp, #76]
    movz w10, #0xa9fe
    movk w10, #0xa9fe, lsl #16
    cmp  w9, w10
    b.ne 55f
    ldr  w9, [x19, #ST_IMDS_SPORT]
    ldr  w10, [sp, #88]
    cmp  w9, w10
    b.ne 55f
    bl   imds_tcp_rx
    b    99f

55: // 2. Stateful Token-Bucket DDoS & CIDR Ingress Firewall (bf_fw_ingress_decide)!
    mov  w2, #0                 // fw_flags: bit0=cidr_denied, bit1=whitelisted, bit2=is_tcp_syn
    ldr  w9, [x19, #ST_FW_DENY_MASK]
    cbz  w9, 551f
    ldr  w10, [sp, #76]
    ldr  w11, [x19, #ST_FW_DENY_IP]
    and  w10, w10, w9
    and  w11, w11, w9
    cmp  w10, w11
    cset w12, eq
    orr  w2, w2, w12
551:ldr  w9, [sp, #100]         // tcp_flags
    mov  w10, #0x12
    and  w10, w9, w10           // SYN | ACK bits
    cmp  w10, #0x02             // pure SYN?
    cset w11, eq
    orr  w2, w2, w11, lsl #2
    str  w11, [sp, #104]        // is_pure_syn

    ubfx x0, x21, #60, #1       // fw_enabled
    ldr  w1, [sp, #88]          // dport
    ldr  w3, [x19, #ST_FW_SYN_TOKENS]
    invoke fw_ingress_decide
    cmp  x0, #1
    b.eq 56f

    // Firewall dropped packet! Increment ST_FW_DROPS.
    // If port closed (neither 80 nor 443) and NOT CIDR-denied and !RST, send polite TCP RST|ACK
    // so scanners/clients fail fast rather than hanging, while CIDR-denied & SYN-flooded packets drop silently!
    ldr  x9, [x19, #ST_FW_DROPS]
    add  x9, x9, #1
    str  x9, [x19, #ST_FW_DROPS]
    cmp  x0, #2                 // rate-limited SYN -> silent drop
    b.eq 99f
    ldr  w9, [x19, #ST_FW_DENY_MASK]
    cbz  w9, 555f
    ldr  w10, [sp, #76]
    ldr  w11, [x19, #ST_FW_DENY_IP]
    and  w10, w10, w9
    and  w11, w11, w9
    cmp  w10, w11
    b.eq 99f                    // CIDR-denied -> silent stealth drop!
555:ldr  w9, [sp, #100]
    tbnz w9, #2, 99f
    ldr  w0, [sp, #76]
    ldr  w1, [sp, #88]
    ldr  w2, [sp, #84]
    ldr  w3, [sp, #96]
    ldr  w4, [sp, #92]
    add  w4, w4, #1
    mov  w5, #20                // RST | ACK
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    b    99f

56: // Firewall accepted! Consume 1 SYN token if pure SYN (and double-check dport in {80, 443})
    ldr  w9, [sp, #88]
    cmp  w9, #80
    b.eq 561f
    cmp  w9, #443
    b.ne 555b
561:ldr  w11, [sp, #104]
    cbz  w11, 61f
    ldr  w9, [x19, #ST_FW_SYN_TOKENS]
    cbz  w9, 61f
    sub  w9, w9, #1
    str  w9, [x19, #ST_FW_SYN_TOKENS]

61: // Lookup existing TCP slot matching (peer_ip, peer_port, local_port)
    ldr  w9,  [sp, #76]         // peer_ip
    ldr  w10, [sp, #84]         // peer_port
    ldr  w11, [sp, #88]         // local_port (80 or 443)
    mov  x12, #ST_TCP_TABLE
    add  x12, x19, x12
    mov  x25, #0
    mov  x26, #0
    mov  x13, #0
62: add  x14, x12, x13, lsl #6
    ldr  w15, [x14, #TCS_STATE]
    cbz  w15, 63f
    ldr  w15, [x14, #TCS_PEER_IP]
    cmp  w15, w9
    b.ne 63f
    ldrh w15, [x14, #TCS_PEER_PORT]
    cmp  w15, w10
    b.ne 63f
    ldrh w15, [x14, #TCS_LOCAL_PORT]
    cmp  w15, w11
    b.ne 63f
    mov  x25, x14
    mov  x26, x13
    b    65f
63: add  x13, x13, #1
    cmp  x13, #TCP_MAX_SLOTS
    b.lo 62b

    // No existing slot: if SYN, allocate free or oldest CLOSING/LRU slot!
    ldr  w14, [sp, #100]
    tbz  w14, #1, 64f
    mov  x13, #0
    mov  x25, x12
    mov  x26, #0
    mov  x16, #-1
    mov  w17, #0                // found_closing
631:add  x14, x12, x13, lsl #6
    ldr  w15, [x14, #TCS_STATE]
    cbnz w15, 632f
    mov  x25, x14
    mov  x26, x13
    b    633f
632:cmp  w15, #3
    b.ne 6325f
    cbnz w17, 6322f
    mov  w17, #1
    ldr  x16, [x14, #TCS_LAST_TICK]
    mov  x25, x14
    mov  x26, x13
    b    634f
6322:ldr x0, [x14, #TCS_LAST_TICK]
    cmp  x0, x16
    b.hs 634f
    mov  x16, x0
    mov  x25, x14
    mov  x26, x13
    b    634f
6325:cbnz w17, 634f
    ldr  x0, [x14, #TCS_LAST_TICK]
    cmp  x0, x16
    b.hs 634f
    mov  x16, x0
    mov  x25, x14
    mov  x26, x13
634:add  x13, x13, #1
    cmp  x13, #TCP_MAX_SLOTS
    b.lo 631b
633:ldr  w9,  [sp, #76]
    ldr  w10, [sp, #84]
    ldr  w11, [sp, #88]
    stp  xzr, xzr, [x25, #0]
    stp  xzr, xzr, [x25, #16]
    stp  xzr, xzr, [x25, #32]
    stp  xzr, xzr, [x25, #48]
    str  w9,  [x25, #TCS_PEER_IP]
    strh w10, [x25, #TCS_PEER_PORT]
    strh w11, [x25, #TCS_LOCAL_PORT]
    cmp  w11, #443
    cset w15, eq
    str  w15, [x25, #TCS_IS_TLS]
    cbz  w15, 65f
    mov  w0, w26
    bl   tls13_session_reset
    b    65f

64: tbnz w14, #2, 99f
    ldr  w0, [sp, #76]
    ldr  w1, [sp, #88]
    ldr  w2, [sp, #84]
    ldr  w3, [sp, #96]
    ldr  w4, [sp, #92]
    mov  w5, #4                 // RST
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    b    99f

65: ldr  w9, [sp, #108]
    strh w9, [x25, #TCS_PEER_WND]
    mrs  x9, cntpct_el0
    str  x9, [x25, #TCS_LAST_TICK]

    // Process incoming ACK progress & RFC 5681 3-Dup-ACK Fast Retransmit on active TX buffer
    ldr  w10, [sp, #100]        // tcp_flags
    tbz  w10, #4, 659f          // skip if !ACK
    tbnz w10, #2, 659f          // skip if RST
    ldr  w11, [x25, #TCS_TX_LEN]
    cbz  w11, 659f
    ldr  w12, [sp, #96]         // seg_ack
    ldr  w13, [x25, #TCS_SND_UNA]
    ldr  w14, [x25, #TCS_SND_NXT]
    sub  w15, w12, w13          // ack_delta
    sub  w16, w14, w13          // in_flight
    cbz  w15, 655f
    cmp  w15, w16
    b.hi 659f
    // Forward ACK! Advance SND_UNA and clear dup_acks
    str  w12, [x25, #TCS_SND_UNA]
    strb wzr, [x25, #TCS_DUP_ACKS]
    cmp  w12, w14
    b.ne 659f
    ldr  w17, [x25, #TCS_TX_SENT]
    cmp  w17, w11
    b.lo 659f
    // Entire queued buffer (and FIN if sent) is now fully ACKed!
    str  wzr, [x25, #TCS_TX_LEN]
    str  wzr, [x25, #TCS_TX_SENT]
    ldrb w17, [x25, #TCS_SEND_FIN]
    tbz  w17, #1, 659f
    str  wzr, [x25, #TCS_STATE]
    b    99f

655:// ack_delta == 0: check for pure duplicate ACK when bytes are in flight
    cbz  w16, 659f
    ldr  w17, [sp, #80]         // payload_len
    cbnz w17, 659f
    tst  w10, #7                // FIN | SYN | RST
    b.ne 659f
    ldrb w17, [x25, #TCS_DUP_ACKS]
    add  w17, w17, #1
    strb w17, [x25, #TCS_DUP_ACKS]
    cmp  w17, #3
    b.ne 659f
    mov  x0, x25
    bl   tcp_retransmit_una
    b    99f

659:ldr  w9,  [x25, #TCS_STATE]
    ldr  w10, [sp, #100]
    orr  w0, w9, w10, lsl #8
    orr  w0, w0, #0x10000       // port_ok = 1
    ldr  w1, [sp, #92]
    ldr  w2, [x25, #TCS_RCV_NXT]
    ldr  w3, [sp, #80]
    invoke tcp_server_decide

    and  w9, w0, #0xff
    ubfx w10, w0, #8, #8
    // Keep CLOSING slot alive on partial ACK while TX bytes / FIN remain unacknowledged (unless RST)
    cbnz w9, 661f
    ldr  w11, [sp, #100]
    tbnz w11, #2, 661f
    ldr  w12, [x25, #TCS_TX_LEN]
    cbz  w12, 661f
    mov  w9, #3
661:str  w9, [x25, #TCS_STATE]

    cmp  w10, #2
    b.eq 70f                    // TX_SYN_ACK
    cmp  w10, #3
    b.eq 71f                    // TX_ACK_ONLY
    cmp  w10, #4
    b.eq 72f                    // TX_APP_EVAL (:80 HTTP or :443 TLS 1.3!)
    cmp  w10, #5
    b.eq 75f                    // TX_FIN_ACK
    cmp  w10, #1
    b.eq 665f
    // Action 0 (e.g. pure ACK advancing send window): pump next window burst if TX bytes remain!
    ldr  w11, [x25, #TCS_TX_LEN]
    cbz  w11, 99f
    ldr  w12, [x25, #TCS_TX_SENT]
    cmp  w12, w11
    b.hs 99f
    mov  x0, x25
    bl   tcp_pump_tx_window
    b    99f

665:str  wzr, [x25, #TCS_STATE]
    ldr  w0, [x25, #TCS_PEER_IP]
    ldrh w1, [x25, #TCS_LOCAL_PORT]
    ldrh w2, [x25, #TCS_PEER_PORT]
    ldr  w3, [sp, #96]
    ldr  w4, [sp, #92]
    mov  w5, #4
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    b    99f

70: // SYN | ACK
    mrs  x9, cntpct_el0
    movz w10, #0x4d41
    movk w10, #0x4441, lsl #16
    eor  w3, w10, w9
    add  w11, w3, #1
    str  w11, [x25, #TCS_SND_UNA]
    str  w11, [x25, #TCS_SND_NXT]
    ldr  w4, [sp, #92]
    add  w4, w4, #1
    str  w4, [x25, #TCS_RCV_NXT]
    str  wzr, [x25, #TCS_RX_LEN]
    str  wzr, [x25, #TCS_TX_LEN]

    ldr  w0, [x25, #TCS_PEER_IP]
    ldrh w1, [x25, #TCS_LOCAL_PORT]
    ldrh w2, [x25, #TCS_PEER_PORT]
    mov  w5, #18                // SYN | ACK
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    b    99f

71: // Bare ACK (and pump pending TX window if streaming)
    ldr  w0, [x25, #TCS_PEER_IP]
    ldrh w1, [x25, #TCS_LOCAL_PORT]
    ldrh w2, [x25, #TCS_PEER_PORT]
    ldr  w3, [x25, #TCS_SND_NXT]
    ldr  w4, [x25, #TCS_RCV_NXT]
    mov  w5, #16                // ACK
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    ldr  w11, [x25, #TCS_TX_LEN]
    cbz  w11, 99f
    ldr  w12, [x25, #TCS_TX_SENT]
    cmp  w12, w11
    b.hs 99f
    mov  x0, x25
    bl   tcp_pump_tx_window
    b    99f

72: // Advance RCV_NXT by payload_len + (FIN ? 1 : 0)
    ldr  w13, [sp, #80]
    ldr  w14, [x25, #TCS_RCV_NXT]
    add  w14, w14, w13
    ldr  w15, [sp, #100]
    and  w15, w15, #1
    add  w14, w14, w15
    str  w14, [x25, #TCS_RCV_NXT]

    // Branch if this is a Native TLS 1.3 (:443) session!
    ldr  w9, [x25, #TCS_IS_TLS]
    cbz  w9, 720f

    // --- Port :443 Native TLS 1.3 Path (encrypts directly into slot's 4 MiB WS_TCP_TX_OFF buffer!) ---
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TCP_TX_OFF
    add  x3, x9, x10
    add  x3, x3, x26, lsl #22   // dedicated 4 MiB per-slot wire TX buffer
    mov  w0, w26                // slot_idx
    mov  x1, x28                // tcp_payload_ptr
    mov  w2, w13                // tcp_payload_len
    bl   tls13_on_tcp_data
    // w0 = outcome (0=MORE, 1=HANDSHAKE_KEEP_OPEN, 2=HTTP_AND_CLOSE, 3=ALERT_CLOSE), w1 = wire_tx_len
    cmp  w0, #0
    b.ne 715f
    mov  w9, #2
    str  w9, [x25, #TCS_STATE]  // stay ESTABLISHED
    b    71b
715:cmp  w0, #1
    b.ne 716f
    mov  w9, #2
    str  w9, [x25, #TCS_STATE]  // stay ESTABLISHED after sending ServerHello..Finished!
    mov  w2, w1
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TCP_TX_OFF
    add  x1, x9, x10
    add  x1, x1, x26, lsl #22
    mov  x0, x25
    mov  w3, #0                 // NO FIN!
    bl   tcp_queue_buffer
    b    99f
716:// Outcome 2 or 3: ACK-paced multi-megabyte TLS response + FIN on final segment!
    mov  w9, #2
    str  w9, [x25, #TCS_STATE]  // stays ESTAB while streaming, transitions to CLOSING when FIN leaves
    str  wzr, [x25, #TCS_RX_LEN]
    mov  w2, w1
    ldr  x9, [x19, #ST_WS_BASE]
    mov  x10, #WS_TCP_TX_OFF
    add  x1, x9, x10
    add  x1, x1, x26, lsl #22
    mov  x0, x25
    mov  w3, #1                 // send FIN on final segment!
    bl   tcp_queue_buffer
    b    99f

720:// --- Port :80 Plaintext HTTP/1.1 Path (128 KiB RX buffer + 4 MiB TX buffer per slot) ---
    ldr  x11, [x19, #ST_WS_BASE]
    mov  x9, #WS_TCP_RX_OFF
    add  x11, x11, x9
    add  x11, x11, x26, lsl #17
    ldr  w12, [x25, #TCS_RX_LEN]
    add  w15, w12, w13
    mov  w16, #0x20000
    sub  w16, w16, #16          // 131056B max RX per slot
    cmp  w15, w16
    b.hi 725f
    add  x0, x11, w12, uxtw
    mov  x1, x28
    uxtw x2, w13
    str  w15, [x25, #TCS_RX_LEN]
    str  x11, [sp, #-16]!
    bl   mem_copy_bytes
    ldr  x11, [sp], #16
    ldr  w15, [x25, #TCS_RX_LEN]
    strb wzr, [x11, w15, uxtw]
    b    726f
725:mov  w15, #0x20000
    sub  w15, w15, #15
    str  w15, [x25, #TCS_RX_LEN]

726:mov  x0, x11
    mov  w1, w15
    bl   http_check_complete
    cbnz x0, 73f
    mov  w9, #2
    str  w9, [x25, #TCS_STATE]
    b    71b

73: ldr  x11, [x19, #ST_WS_BASE]
    mov  x9, #WS_TCP_RX_OFF
    add  x0, x11, x9
    add  x0, x0, x26, lsl #17
    ldr  w1, [x25, #TCS_RX_LEN]
    str  wzr, [x25, #TCS_RX_LEN]
    mov  x9, #WS_TCP_TX_OFF
    add  x2, x11, x9
    add  x2, x2, x26, lsl #22   // dedicated 4 MiB per-slot TX buffer
    mov  w3, #0                 // is_tls = 0
    bl   beacon_handle_http

    mov  w9, #2
    str  w9, [x25, #TCS_STATE]
    mov  w2, w0
    ldr  x11, [x19, #ST_WS_BASE]
    mov  x9, #WS_TCP_TX_OFF
    add  x1, x11, x9
    add  x1, x1, x26, lsl #22
    mov  x0, x25
    mov  w3, #1                 // send FIN on final segment
    bl   tcp_queue_buffer
    b    99f

75: ldr  w4, [x25, #TCS_RCV_NXT]
    add  w4, w4, #1
    str  w4, [x25, #TCS_RCV_NXT]
    ldr  w0, [x25, #TCS_PEER_IP]
    ldrh w1, [x25, #TCS_LOCAL_PORT]
    ldrh w2, [x25, #TCS_PEER_PORT]
    ldr  w3, [x25, #TCS_SND_NXT]
    mov  w5, #17
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    str  wzr, [x25, #TCS_STATE]

99: ldr  x28, [sp, #64]
    ldp  x26, x27, [sp, #48]
    ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #1600
    ret

// ============================================================================
// AWS Nitro IMDSv2 Kernel-Only Boot Client (169.254.169.254:80)
// ============================================================================

imds_tcp_rx:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]

    ldr  w9, [x19, #ST_IMDS_CONN_ST]
    cbz  w9, 9f
    ldr  w10, [sp, #(48 + 100)]
    orr  w0, w9, w10, lsl #8
    ldr  w1, [sp, #(48 + 92)]
    ldr  w2, [x19, #ST_IMDS_RCV_NXT]
    ldr  w3, [sp, #(48 + 80)]

    cmp  w9, #1
    b.ne 1f
    mov  w12, #18
    and  w11, w10, w12
    cmp  w11, #18
    b.ne 1f
    add  w12, w1, #1
    str  w12, [x19, #ST_IMDS_RCV_NXT]
    mov  w2, w1
1:  invoke tcp_imds_decide
    and  w9, w0, #0xff
    ubfx w10, w0, #8, #8
    str  w9, [x19, #ST_IMDS_CONN_ST]

    cmp  w10, #1
    b.eq 2f
    cmp  w10, #2
    b.eq 3f
    cmp  w10, #3
    b.eq 3f
    cmp  w10, #4
    b.ne 9f
    mov  w9, #3
    str  w9, [x19, #ST_IMDS_CONN_ST]
    b    9f

2:  movz w0, #0xa9fe
    movk w0, #0xa9fe, lsl #16
    ldr  w1, [x19, #ST_IMDS_SPORT]
    mov  w2, #80
    ldr  w3, [x19, #ST_IMDS_SND_NXT]
    ldr  w4, [x19, #ST_IMDS_RCV_NXT]
    mov  w5, #16
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    bl   imds_send_http_req
    b    9f

3:  str  w10, [sp, #32]
    ldr  w11, [sp, #(48 + 80)]
    ldr  w12, [x19, #ST_IMDS_RCV_NXT]
    add  w12, w12, w11
    ldr  w13, [sp, #(48 + 100)]
    and  w13, w13, #1
    add  w12, w12, w13
    str  w12, [x19, #ST_IMDS_RCV_NXT]

    ldr  w14, [x19, #ST_IMDS_RX_LEN]
    add  x15, x19, #ST_IMDS_BUF
    mov  w16, #0
31: cmp  w16, w11
    b.hs 32f
    add  w17, w14, w16
    cmp  w17, #4080
    b.hs 32f
    ldrb w0, [x28, w16, uxtw]
    strb w0, [x15, w17, uxtw]
    add  w16, w16, #1
    b    31b
32: add  w14, w14, w16
    str  w14, [x19, #ST_IMDS_RX_LEN]
    strb wzr, [x15, w14, uxtw]

    ldr  w10, [sp, #32]
    movz w0, #0xa9fe
    movk w0, #0xa9fe, lsl #16
    ldr  w1, [x19, #ST_IMDS_SPORT]
    mov  w2, #80
    ldr  w3, [x19, #ST_IMDS_SND_NXT]
    ldr  w4, [x19, #ST_IMDS_RCV_NXT]
    mov  w5, #16
    mov  w11, #17
    cmp  w10, #3
    csel w5, w11, w5, eq
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment
    ldr  w10, [sp, #32]
    cmp  w10, #3
    b.ne 9f
    mov  w9, #3
    str  w9, [x19, #ST_IMDS_CONN_ST]

9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

imds_send_http_req:
    sub  sp, sp, #544
    stp  x29, x30, [sp, #0]
    add  x10, sp, #32
    ldr  w9, [x19, #ST_IMDS_STEP]
    cmp  w9, #1
    b.ne 1f
    addr x1, str_imds_put_tok
    mov  x0, x10
    bl   buf_puts
    b    4f
1:  cmp  w9, #2
    b.ne 2f
    addr x1, str_imds_get_iid
    b    3f
2:  addr x1, str_imds_get_ud
3:  mov  x0, x10
    bl   buf_puts
    add  x1, x19, #ST_IMDS_TOK_STR
    ldr  w2, [x19, #ST_IMDS_TOK_LEN]
    bl   buf_putn
    addr x1, str_imds_tail
    bl   buf_puts

4:  add  x6, sp, #32
    sub  x7, x0, x6
    movz w0, #0xa9fe
    movk w0, #0xa9fe, lsl #16
    ldr  w1, [x19, #ST_IMDS_SPORT]
    mov  w2, #80
    ldr  w3, [x19, #ST_IMDS_SND_NXT]
    add  w9, w3, w7
    str  w9, [x19, #ST_IMDS_SND_NXT]
    ldr  w4, [x19, #ST_IMDS_RCV_NXT]
    mov  w5, #24
    bl   send_tcp_segment
    ldp  x29, x30, [sp, #0]
    add  sp, sp, #544
    ret

imds_run_step:
    stp  x29, x30, [sp, #-48]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]
    mov  w24, w0
    mov  w25, #0

0:  str  w24, [x19, #ST_IMDS_STEP]
    mov  w10, #49151
    add  w9, w24, w10
    add  w9, w9, w25, lsl #3
    str  w9, [x19, #ST_IMDS_SPORT]
    mov  w10, #1
    str  w10, [x19, #ST_IMDS_CONN_ST]
    str  wzr, [x19, #ST_IMDS_RX_LEN]
    mrs  x11, cntpct_el0
    mov  w10, #0x1357
    eor  w3, w11, w10
    add  w12, w3, #1
    str  w12, [x19, #ST_IMDS_SND_NXT]
    str  wzr, [x19, #ST_IMDS_RCV_NXT]

    movz w0, #0xa9fe
    movk w0, #0xa9fe, lsl #16
    mov  w1, w9
    mov  w2, #80
    mov  w4, #0
    mov  w5, #2
    mov  x6, #0
    mov  w7, #0
    bl   send_tcp_segment

    mov  w22, #1600
1:  bl   ena_poll_rx
    cbz  w1, 2f
    bl   net_rx_packet
    bl   ena_refill_rx
    ldr  w9, [x19, #ST_IMDS_CONN_ST]
    cmp  w9, #3
    b.eq 3f
    b    1b
2:  ldr  w9, [x19, #ST_IMDS_CONN_ST]
    cmp  w9, #3
    b.eq 3f
    mov  w0, #500
    bl   delay_us
    subs w22, w22, #1
    b.ne 1b
    b    8f

3:  str  wzr, [x19, #ST_IMDS_CONN_ST]
    add  x10, x19, #ST_IMDS_BUF
    ldr  w11, [x19, #ST_IMDS_RX_LEN]
    cmp  w11, #16
    b.lo 8f
    ldrb w12, [x10, #9]
    ldrb w13, [x10, #10]
    ldrb w14, [x10, #11]
    sub  w12, w12, #'0'
    sub  w13, w13, #'0'
    sub  w14, w14, #'0'
    mov  w15, #100
    mul  w12, w12, w15
    mov  w15, #10
    madd w12, w13, w15, w12
    add  w23, w12, w14

    cmp  w23, #200
    b.eq 31f
    cmp  w24, #3
    b.ne 8f

31: mov  x0, x10
    mov  w1, w11
    bl   find_header_end
    cbz  x0, 8f
    add  x10, x19, #ST_IMDS_BUF
    ldr  w11, [x19, #ST_IMDS_RX_LEN]
    add  x1, x10, x0
    sub  w2, w11, w0
    cmp  w24, #3
    b.eq 32f
    cbz  w2, 8f
32: mov  w0, w23
    b    9f
8:  str  wzr, [x19, #ST_IMDS_CONN_ST]
    add  w25, w25, #1
    cmp  w25, #24
    b.hs 81f
    movz w0, #0xd090
    movk w0, #0x0003, lsl #16
    bl   delay_us
    b    0b
81: mov  x0, #0
    mov  x1, #0
    mov  w2, #0
9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #48
    ret

net_boot_bringup:
    stp  x29, x30, [sp, #-64]!
    stp  x22, x23, [sp, #16]
    stp  x24, x25, [sp, #32]

    ldr  x9, [x19, #ST_ENA_REGS]
    cbz  x9, 9f

    mrs  x9, cntpct_el0
    movz w10, #0x4e4d
    movk w10, #0x4441, lsl #16
    eor  w9, w9, w10
    str  w9, [x19, #ST_DHCP_XID]
    mov  w9, #1
    str  w9, [x19, #ST_DHCP_STATE]

    mov  w22, #5
1:  ldr  w9, [x19, #ST_DHCP_STATE]
    cmp  w9, #3
    b.eq 2f
    mov  w0, #1
    cmp  w9, #2
    mov  w10, #3
    csel w0, w10, w0, eq
    bl   send_dhcp

    mov  w23, #1000
11: bl   ena_poll_rx
    cbz  w1, 12f
    bl   net_rx_packet
    bl   ena_refill_rx
    ldr  w9, [x19, #ST_DHCP_STATE]
    cmp  w9, #3
    b.eq 2f
    b    11b
12: mov  w0, #500
    bl   delay_us
    subs w23, w23, #1
    b.ne 11b
    subs w22, w22, #1
    b.ne 1b
    b    9f

2:  mov  w22, #5
21: ldr  w9, [x19, #ST_GW_MAC_VALID]
    cbnz w9, 3f
    ldr  w0, [x19, #ST_GW_IP]
    cbz  w0, 3f
    mov  x1, #0
    mov  w2, #1
    bl   send_arp

    mov  w23, #600
22: bl   ena_poll_rx
    cbz  w1, 23f
    bl   net_rx_packet
    bl   ena_refill_rx
    ldr  w9, [x19, #ST_GW_MAC_VALID]
    cbnz w9, 3f
    b    22b
23: mov  w0, #500
    bl   delay_us
    subs w23, w23, #1
    b.ne 22b
    subs w22, w22, #1
    b.ne 21b

3:  // AWS Nitro IMDSv2 step 1: PUT /latest/api/token
    mov  w0, #1
    bl   imds_run_step
    cmp  w0, #200
    b.ne 8f
    cmp  w2, #1
    b.lo 8f
    cmp  w2, #120
    mov  w9, #120
    csel w2, w2, w9, ls
    str  w2, [x19, #ST_IMDS_TOK_LEN]
    add  x0, x19, #ST_IMDS_TOK_STR
    uxtw x2, w2
    bl   mem_copy_bytes
    ldr  w2, [x19, #ST_IMDS_TOK_LEN]
    add  x9, x19, #ST_IMDS_TOK_STR
    strb wzr, [x9, w2, uxtw]

    // Step 2: GET /latest/meta-data/instance-id
    mov  w0, #2
    bl   imds_run_step
    cmp  w0, #200
    b.ne 8f
33: cbz  w2, 8f
    sub  w9, w2, #1
    ldrb w10, [x1, w9, uxtw]
    cmp  w10, #32
    b.hi 34f
    mov  w2, w9
    b    33b
34: cmp  w2, #38
    mov  w9, #38
    csel w2, w2, w9, ls
    str  w2, [x19, #ST_IID_LEN]
    add  x0, x19, #ST_IID_STR
    uxtw x2, w2
    bl   mem_copy_bytes
    ldr  w2, [x19, #ST_IID_LEN]
    add  x9, x19, #ST_IID_STR
    strb wzr, [x9, w2, uxtw]

    ubfx x9, x21, #20, #4       // auth_mode in bits [20:24]
    cmp  x9, #3
    b.eq 37f
    add  x0, x19, #ST_IID_STR
    mov  w1, w2
    bl   hash_token_128
    str  x0, [x19, #ST_TOK_LO]
    str  x1, [x19, #ST_TOK_HI]
    mov  w9, #1
    str  w9, [x19, #ST_AUTH_READY]
    mov  x9, #1
    bfi  x21, x9, #20, #4       // auth_mode = 1 (IMDS_IID)

37: // Step 3: GET /latest/user-data (supports ADAMANT_TOKEN= or BAIFAI_TOKEN=)
    mov  w0, #3
    bl   imds_run_step
    cmp  w0, #200
    b.ne 7f
    ubfx x9, x21, #20, #4
    cmp  x9, #3
    b.eq 7f
    mov  x0, x1
    mov  w1, w2
    bl   apply_userdata_token
    cbz  x0, 7f
    mov  x9, #2
    bfi  x21, x9, #20, #4       // auth_mode = 2 (USER_DATA)

7:  mov  x0, x21
    mov  x1, #9                 // stage 9 = LIVE
    mov  x2, #128               // bit 7 = imds health ok
    mov  x3, #1
    invoke os_boot_advance
    mov  x21, x0
    b    9f

8:  mov  x0, x21
    mov  x1, #9
    mov  x2, #128
    mov  x3, #0
    invoke os_boot_advance
    mov  x21, x0

9:  ldp  x24, x25, [sp, #32]
    ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #64
    ret

apply_userdata_token:
    stp  x29, x30, [sp, #-32]!
    stp  x22, x23, [sp, #16]
    mov  x22, x0
    mov  w23, w1
    addr x2, str_adamant_tok_key
    mov  w3, #14                // len("ADAMANT_TOKEN=")
    bl   find_substr
    cbnz x0, 1f
    mov  x0, x22
    mov  w1, w23
    addr x2, str_baifai_tok_key
    mov  w3, #13                // len("BAIFAI_TOKEN=")
    bl   find_substr
    cbz  x0, 8f
1:  add  x10, x22, w23, uxtw
    mov  x11, x0
2:  cmp  x11, x10
    b.hs 3f
    ldrb w12, [x11]
    cmp  w12, #32
    b.ls 3f
    cmp  w12, #'"'
    b.eq 3f
    cmp  w12, #'\''
    b.eq 3f
    add  x11, x11, #1
    b    2b
3:  sub  x1, x11, x0
    cmp  x1, #4
    b.lo 8f
    bl   hash_token_128
    str  x0, [x19, #ST_TOK_LO]
    str  x1, [x19, #ST_TOK_HI]
    mov  w9, #1
    str  w9, [x19, #ST_AUTH_READY]
    mov  x0, #1
    b    9f
8:  mov  x0, #0
9:  ldp  x22, x23, [sp, #16]
    ldp  x29, x30, [sp], #32
    ret
