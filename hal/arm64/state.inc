// ============================================================================
// Adamant OS 1.2 — 127 MiB Physical Workspace & Control Block Offsets (AArch64)
// Preserved Executive Registers across all BAIFAI & HAL calls:
//   x19 = STATE Control Block physical base (WS + WS_STATE_OFF)
//   x20 = Active BAIFAI Generation-2 RO+X code delta (stage2 - kernel_begin)
//   x21 = BAIFAI 64-bit Adamant OS Executive State word
// ============================================================================

.equ WS_GUARD0_OFF,         0x00000000      // 4 KiB UNMAPPED Kernel Stack Guard Page!
.equ WS_STACK_BASE,         0x00001000      // 252 KiB Kernel Stack (RW+NX)
.equ WS_STACK_TOP,          0x00040000
.equ WS_STAGE1_OFF,         0x00040000      // 256 KiB Gen-1 scratch bank (UNMAPPED after boot!)
.equ WS_STAGE2_OFF,         0x00080000      // 256 KiB Gen-2 verified BAIFAI kernel (Remapped RO+X!)
.equ WS_STATE_OFF,          0x000C0000      // 64 KiB OS Control Block (x19, RW+NX)
.equ WS_NVME_OFF,           0x000D0000      // 64 KiB NVMe Admin/IO DMA queues + bounce page
.equ WS_ENA_OFF,            0x000E0000      // 128 KiB ENA Admin/IO DMA queues + packet buffers
.equ WS_PTABLES_OFF,        0x00100000      // 1 MiB (256 * 4 KiB) ARMv8 4-Level MMU Page Tables
.equ WS_EL0_GUARD_LO,       0x00200000      // 4 KiB UNMAPPED EL0 Sandbox Lower Guard Page!
.equ WS_EL0_CODE_OFF,       0x00201000      // 8 KiB handler code, readable and executable at EL0 only
.equ WS_EL0_CODE_BYTES,     0x2000
.equ WS_EL0_STACK_OFF,      0x00204000      // 4 KiB EL0 stack, unmapped pages on both sides
.equ WS_EL0_STACK_BYTES,    0x1000
.equ WS_EL0_CHECKED_OFF,    0x00206000      // up to 228 KiB: the Gen-2 code of the kernel once more, for the program, which EL1 can't execute
.equ WS_EL0_CHECKED_BYTES,  0x39000
.equ WS_EL0_GUARD_HI,       0x0023F000      // 4 KiB UNMAPPED EL0 Sandbox Upper Guard Page!
.equ WS_POST_GUARD_OFF,     0x00240000      // Start of post-guard RW+NX kernel data arena
.equ WS_SCRATCH_OFF,        0x00240000      // 768 KiB: firmware's memory map, heads of the disk, partition table
.equ WS_STAGE_COW_OFF,      WS_SCRATCH_OFF
.equ WS_SCRATCH_COW_OFF,    WS_SCRATCH_OFF
.equ WS_TCP_RX_OFF,         0x00300000      // 16 * 128 KiB requests, one for each connection
.equ WS_TLS_SESS_OFF,       0x00500000      // 16 * 32 KiB TLS sessions
.equ WS_HTTP_PLAIN_OFF,     0x00600000      // 4 MiB response before it is sealed
.equ WS_TCP_TX_OFF,         0x00A00000      // 16 * 128 KiB responses as they are sent, one for each connection
.equ WS_TX_LONG_OFF,        0x00C00000      // 6 * 4 MiB for longer ones, whoever has one until all of it is acknowledged (tx_room)
.equ WS_ZERO_BYTES,         WS_TCP_TX_OFF   // what the start clears
.equ WS_KERNEL_END,         0x02400000
.equ WS_PRG_STACK_OFF,      0x02410000      // the program's stack, unmapped memory on both sides
.equ WS_PRG_STACK_BYTES,    0x00200000
.equ WS_ARENA_OFF,          0x02700000      // the program's memory
.equ WS_ARENA_BYTES,        0x05800000
.equ WS_BYTES,              0x07F00000
.equ TX_SHORT_BYTES,        0x20000
.equ TX_LONGS,              6               // tcp_long_free knows it too
.equ WS_PAGES,              WS_BYTES >> 12

// One HTTP response, headers included, as beacon_handle_http may build it in its out buffer. On :80 it is
// copied from there; on :443 it is sealed in 8192-byte TLS records
// (+22 bytes each, +24 for close_notify): 0x3F0000 + 504 * 22 + 24 = 4,139,880 <= 0x400000.
.equ HTTP_RESP_MAX,         0x003F0000
.equ HTTP_FILE_MAX,         0x003E0000      // largest file served in one response (64 KiB left for the headers)

// Persistent GPT Partition 2 LBAs (512-byte sectors on root NVMe disk)
.equ NVME_RING_A_LBA,       0x20000         // LBA 131072 (6 MiB CoW Root A + Inodes + KV + Audit)
.equ NVME_RING_B_LBA,       0x30000         // LBA 196608 (6 MiB CoW Root B + Inodes + KV + Audit)
.equ NVME_SNAP0_LBA,        0x40000         // 8 * 8 MiB CoW Snapshot Banks on NVMe (LBA 0x40000..0x60000)
.equ NVME_COW_END_LBA,      0x60000         // first block after them: the driver writes nowhere outside A..end
.equ NVME_CMD_MS,           5000            // one command
.equ NVME_MMIO_BYTES,       0x10000         // how much of the BAR is mapped

// CoW volume, format 2 (each bank is 6 MiB = 0x600000). tools/cow_format.py is the same layout in Python.
//   0x000000 .. 0x0000FF : superblock (COWH_*), authenticated by an HMAC-SHA-256 over its first 224 bytes
//   0x000100 .. 0x0060FF : 128 * 192B inode directory
//   0x006100 .. 0x00A0FF :  64 * 256B KV directory
//   0x00A100 .. 0x00B0FF :  16 * 256B service table (/api/*)
//   0x00B100 .. 0x00D0FF :  64 * 128B audit ring
//   0x00D100 .. 0x00F0FF : instance area: certificate chain, audit base, snapshot registry, sealed credentials.
//                          Written by the commit itself; all zero in a snapshot and in the factory volume.
//   0x00F100 .. 0x5EF0FF : file and value extents
.equ COW_HDR_BYTES,         0x0100
.equ COW_INODE_OFF,         0x0100
.equ COW_INODE_MAX,         128
.equ COW_INODE_STRIDE,      192
.equ COW_KV_OFF,            0x6100
.equ COW_KV_MAX,            64
.equ COW_KV_STRIDE,         256
.equ COW_SVC_OFF,           0xA100
.equ COW_SVC_MAX,           16
.equ COW_SVC_STRIDE,        256
.equ SVC_FLAGS,             0x1C            // u32 what the owner granted this service, 0 = nothing
.equ SVC_F_PUBLIC,          1               // may be called without a credential
.equ SVC_F_PLUMB,           2               // accepts /plumb/send
.equ SVC_F_KV_READ,         4               // may read its bound key
.equ SVC_F_KV_WRITE,        8               // may write its bound key
.equ SVC_CODE_SHA256,       0xA0            // 32B digest of the handler code admitted at deployment
.equ COW_AUDIT_OFF,         0xB100
.equ COW_AUDIT_MAX,         64
.equ COW_AUDIT_STRIDE,      128
.equ COW_TLS_OFF,           0xD100
.equ COW_TLS_MAX_LIST,      6144
.equ COW_DATA_OFF,          0xF100
.equ COW_META_SPAN,         0xF000          // bytes from 0x0100..0xF100 covered before arena
.equ COW_ARENA_CAP,         0x5E0000
.equ COW_BANK_BYTES,        0x600000
.equ COW_FILE_MAX,          0x400000        // longest file, cow_inode_admit
.equ COW_KV_VAL_MAX,        16384
.equ COW_AUDIT_MSG_MAX,     79              // text at +0x20; +0x70 principal, +0x78 request
.equ COW_AUDBASE_OFF,       0xE920          // 32B chain value before the oldest record of the ring
.equ COW_SNAPREG_OFF,       0xEA00          // 8 * 32B superblock MAC of the snapshot in each slot, zero = free
.equ COW_SEAL_OFF,          0xEB00          // sealed credentials: +0 u32 1, +4 u32 128, +0x10 salt, +0x30 ct, +0xB0 tag
.equ COW_SEAL_PLAIN,        128             // +0 u32 1, +4 u32 auth mode, +0x10 verifier, +0x30 P-256 scalar
.equ COW_SEAL_BYTES,        0xC0

// Superblock, format 2
.equ COW_SCHEMA,            2
.equ COWH_META,             0x08            // cow_root_pack word
.equ COWH_ARENA,            0x10            // u64 bytes of the arena in use
.equ COWH_GEN,              0x18            // u64 generation, above that of every commit before; one that failed may have had it too
.equ COWH_SCHEMA,           0x20            // u32
.equ COWH_BANK,             0x24            // u32 where this copy belongs (COW_BANK_*)
.equ COWH_SVC,              0x2C            // u32 active services
.equ COWH_KVRES,            0x30            // u64 no record version above this one was ever issued
.equ COWH_IMAGE,            0x38            // 32B SHA-256 of the image that wrote it
.equ COWH_AUDCNT,           0x58            // u32 audit records ever written
.equ COWH_FWIP,             0x5C
.equ COWH_SLOTA,            0x68
.equ COWH_SLOTB,            0x70
.equ COWH_FWMASK,           0x78
.equ COWH_FWCAP,            0x7C            // u32 SYN burst limit, 16..65535, or 0 = the default (FW_SYN_CAP_DEFAULT)
.equ COWH_DIGEST,           0x80            // 32B SHA-256 of every byte after the superblock
.equ COWH_AUDHEAD,          0xA0            // 32B head of the audit chain
.equ COWH_MAC,              0xE0            // 32B HMAC-SHA-256(ST_SEAL_KMAC, superblock[0..0xE0))
.equ COW_BANK_FACTORY,      0
.equ COW_BANK_RING_A,       1
.equ COW_BANK_RING_B,       2
.equ COW_BANK_SNAP0,        0x10

// NVMe & ENA Queue Sub-Offsets
.equ NVME_ASQ_OFF,          0x0000
.equ NVME_ACQ_OFF,          0x1000
.equ NVME_IOSQ_OFF,         0x2000
.equ NVME_IOCQ_OFF,         0x3000
.equ NVME_DMA_OFF,          0x4000

.equ ENA_AQ_OFF,            0x0000
.equ ENA_ACQ_OFF,           0x1000
.equ ENA_AENQ_OFF,          0x2000
.equ ENA_HOST_OFF,          0x3000
.equ ENA_LLQ_BOUNCE,        0x3E00
.equ ENA_MMIO_RESP,         0x3F00
.equ ENA_TX_CQ_OFF,         0x4000
.equ ENA_TX_SQ_OFF,         0x5000
.equ ENA_RX_CQ_OFF,         0x6000
.equ ENA_RX_SQ_OFF,         0x7000
.equ ENA_RX_BUFS_OFF,       0x8000
.equ ENA_TX_BUFS_OFF,       0x18000
.equ ENA_Q_DEPTH,           32
.equ ENA_AQ_DEPTH,          16
.equ ENA_RX_POSTED,         28              // of 32 buffers: one just completed is not posted again at once,
.equ ENA_TX_POSTED,         14              // of 16: so a duplicate completion finds it not outstanding
.equ ENA_TX_STREAM,         12              // a TCP response leaves two TX buffers for everything else
.equ ENA_RX_BUF_LEN,        1600
.equ ENA_REGS_END,          0x6C            // the control registers end here, doorbells lie above
.equ ENA_REGS_SPAN,         0x10000         // what is mapped of the register BAR
.equ ENA_MEM_SPAN,          0x100000        // ... of the memory BAR
.equ ENA_LLQ_BYTES,         4096            // 32 entries of 128 bytes

// STATE Control Block Offsets (relative to x19)
.equ ST_WS_BASE,            0x0000
.equ ST_UART_BASE,          0x0008
.equ ST_ENA_REGS,           0x0010
.equ ST_ENA_MEM,            0x0018
.equ ST_NVME_REGS,          0x0020
.equ ST_TIMER_HZ,           0x0028
.equ ST_BOOT_TICKS,         0x0030
.equ ST_ENA_BDF,            0x0038
.equ ST_ENA_READLESS,       0x003C
.equ ST_ENA_MMIO_SEQ,       0x0040
.equ ST_ENA_AQ_PROD,        0x0044
.equ ST_ENA_AQ_PHASE,       0x0048
.equ ST_ENA_ACQ_CONS,       0x004C
.equ ST_ENA_ACQ_PHASE,      0x0050
.equ ST_ENA_TX_DB,          0x0054
.equ ST_ENA_RX_DB,          0x0058
.equ ST_ENA_TX_LLQ_OFF,     0x005C
.equ ST_ENA_USE_LLQ,        0x0060
.equ ST_ENA_TX_PROD,        0x0064
.equ ST_ENA_TX_PHASE,       0x0068
.equ ST_ENA_TX_CONS,        0x006C
.equ ST_ENA_TX_CPHASE,      0x0070
.equ ST_ENA_RX_PROD,        0x0074
.equ ST_ENA_RX_PHASE,       0x0078
.equ ST_ENA_RX_CONS,        0x007C
.equ ST_ENA_RX_CPHASE,      0x0080
.equ ST_ENA_MTU,            0x0084
.equ ST_UART_KIND,          0x0088
.equ ST_UART_STRIDE,        0x008C

.equ ST_NVME_DSTRD,         0x0090
.equ ST_NVME_LBA_SHIFT,     0x0094
.equ ST_NVME_ASQ_TAIL,      0x0098
.equ ST_NVME_ACQ_HEAD,      0x009C
.equ ST_NVME_ACQ_PHASE,     0x00A0
.equ ST_NVME_SQ_TAIL,       0x00A4
.equ ST_NVME_CQ_HEAD,       0x00A8
.equ ST_NVME_CQ_PHASE,      0x00AC
.equ ST_NVME_CID,           0x00B0
.equ ST_NVME_ACTIVE_RING,   0x00B4
.equ ST_NVME_READY,         0x00B8
.equ ST_NVME_COMMITS,       0x00BC

// Network & Dual-Stack IPv4/IPv6 Identity
.equ ST_OUR_MAC48,          0x00C0
.equ ST_OUR_MAC_BYTES,      0x00C8
.equ ST_GW_MAC_BYTES,       0x00D0
.equ ST_GW_MAC_VALID,       0x00D8
.equ ST_DHCP_STATE,         0x00DC
.equ ST_OUR_IP,             0x00E0
.equ ST_SUBNET_MASK,        0x00E4
.equ ST_GW_IP,              0x00E8
.equ ST_DHCP_SERVER_IP,     0x00EC
.equ ST_OFFER_IP,           0x00F0
.equ ST_DHCP_XID,           0x00F4
.equ ST_IP_ID,              0x00F8
.equ ST_ENA_RX_DROPS,       0x00FC          // u32 RX completions refused by ena_poll_rx (not one whole frame in bounds)
.equ ST_RX_PKTS,            0x0100
.equ ST_TX_PKTS,            0x0108
.equ ST_HTTP_REQS,          0x0110

// Auth, Capability Master Key & IMDSv2
.equ ST_IID_LEN,            0x0130
.equ ST_IID_STR,            0x0138
.equ ST_IMDS_TOK_LEN,       0x0160
.equ ST_IMDS_TOK_STR,       0x0168
.equ ST_OUR_IPV6_LL,        0x01F8          // 16B IPv6 link-local fe80:: (EUI-64) at 0x01F8..0x0207

// IMDSv2 Client Slot (0x0210 .. 0x0240)
.equ ST_IMDS_CONN_ST,       0x0210
.equ ST_IMDS_SPORT,         0x0214
.equ ST_IMDS_SND_NXT,       0x0218
.equ ST_IMDS_RCV_NXT,       0x021C
.equ ST_IMDS_STEP,          0x0224

// Hardware MMU, Exceptions, PSCI, SMP, Firewall, TLS 1.3 & Supervisor Telemetry (0x0240 .. 0x03F0)
.equ ST_EFI_IMAGE_BASE,     0x0240
.equ ST_EFI_IMAGE_SIZE,     0x0248
.equ ST_PT_NEXT_PAGE,       0x0250          // u32 pages of WS_PTABLES_OFF handed out so far (0..256)
.equ ST_MMU_WX_ACTIVE,      0x0254          // u32 1 when 4-level W^X page tables verified & active
.equ ST_MMU_PTE_CHECKED,    0x0258          // u32 count of PTEs verified by bf_mmu_wx_valid
.equ ST_PSCI_USE_HVC,       0x025C          // u32 1=HVC #0 (Nitro/KVM), 0=SMC #0
.equ ST_SMP_CORES,          0x0260          // u32 discovered Graviton cores from ACPI MADT
.equ ST_VBAR_ACTIVE,        0x0264          // u32 1 when VBAR_EL1 installed
.equ ST_TIMER_IRQS,         0x0268          // u64 preemption timer tick counter
.equ ST_SVC_CALLS,          0x0270          // u64 EL0 capability syscall counter
.equ ST_FAULT_ISOLATIONS,   0x0278          // u64 isolated worker faults recovered without panic
.equ ST_IN_SANDBOX,         0x0280          // u32 1 while executing sandboxed dynamic worker
.equ ST_SANDBOX_RECOV_SP,   0x0288          // u64 supervisor recovery SP on worker fault
.equ ST_SANDBOX_RECOV_PC,   0x0290          // u64 supervisor recovery PC on worker fault
.equ ST_PENDING_POWER_OP,   0x0298          // u32 0=none, 2=PSCI_OFF, 3=PSCI_RESET (executed post-TX!)

// TLS 1.3 Server Identity & Session Counters
.equ ST_TLS_HANDSHAKES,     0x0300          // u64 completed TLS 1.3 handshakes (:443)
.equ ST_TLS_RECORDS_RX,     0x0308          // u64 decrypted ChaCha20-Poly1305 TLS 1.3 records
.equ ST_TLS_RECORDS_TX,     0x0310          // u64 encrypted ChaCha20-Poly1305 TLS 1.3 records
.equ ST_CRYPTO_POST_OK,     0x0318          // u32 1 when boot RFC SHA-256 + ChaCha20-Poly1305 self-test passes

// Firewall, Snapshots, KV, Services, Audit & Signed A/B Boot State
.equ ST_FW_SYN_TOKENS,      0x0320          // u32 current SYN burst token bucket
.equ ST_FW_SYN_CAP,         0x0324          // u32 max SYN burst tokens (default 256)
.equ FW_SYN_CAP_DEFAULT,    256
.equ ST_FW_DENY_IP,         0x0328          // u32 blocked IPv4 CIDR prefix
.equ ST_FW_DENY_MASK,       0x032C          // u32 blocked IPv4 CIDR mask
.equ ST_FW_DROPS,           0x0330          // u64 total packets dropped by firewall
.equ ST_SNAP_MASK,          0x0338          // u32 8-bit active CoW snapshot bitmask
.equ ST_KV_COUNT,           0x033C          // u32 active KV records
.equ ST_SVC_COUNT,          0x0340          // u32 active deployed BAIFAI microservices (/api/*)
.equ ST_AUDIT_COUNT,        0x0344          // u32 audit log entries recorded
.equ ST_AUDIT_CHAIN,        0x0348          // u64 current tamper-evident hash chain head
.equ ST_AB_SLOT_A_META,     0x0350          // u64 Slot A boot metadata
.equ ST_AB_SLOT_B_META,     0x0358          // u64 Slot B boot metadata
.equ ST_IPV6_PKTS,          0x0360          // u64 IPv6 packets processed
.equ ST_CALLER_ROOT,       0x0368          // u32 1 while serving a request authenticated by the root token

// IMDSv2 response body: a session token or an instance id (0x0400 .. 0x047F)
.equ ST_IMDS_BUF,           0x0400
.equ IMDS_BODY_MAX,         120

// What a TCP slot does not hold itself: 32 bytes per slot at half its offset, see slot_ext (0x0C00 .. 0x0DFF)
.equ TCX_SINCE,             0x0200          // u64 counter when the slot opened or its present response was queued
.equ TCX_HEARD,             0x0208          // u64 counter when the peer last sent something in sequence
.equ TCX_CHALLENGED,        0x0210          // u64 counter at the last challenge ACK, 0 = none yet
.equ TCX_SND_MAX,           0x0218          // u32 highest SND.NXT so far (SND_NXT goes back to retransmit)
.equ TCX_MAX_WND,           0x021C          // u16 largest window the peer offered
.equ TCX_PROBES,            0x021E          // u8 window probes since its window last opened
.equ TCX_KEPT,              0x021F          // u8 answers after which the connection has stayed open for another request

// 16 Concurrent Dual-Port (:80 HTTP & :443 TLS 1.3 HTTPS) TCP Slots at 0x1400 (64B each = 1024B)
.equ ST_TCP_TABLE,          0x1400
.equ TCP_SLOT_SIZE,         64
.equ TCP_MAX_SLOTS,         16
.equ TCP_SEG_BYTES,         1240            // most payload in one segment: 1280 bytes with both headers. The peer's MSS is not read, and tunnels go down to 1280
.equ TCS_STATE,             0x00            // u32 0=FREE 1=SYN_RCVD 2=ESTAB 3=CLOSING
.equ TCS_PEER_IP,           0x04            // u32
.equ TCS_PEER_PORT,         0x08            // u16 peer port, +0x0A u16 local port (80 or 443!)
.equ TCS_LOCAL_PORT,        0x0A
.equ TCS_SND_UNA,           0x0C
.equ TCS_SND_NXT,           0x10
.equ TCS_RCV_NXT,           0x14
.equ TCS_RX_LEN,            0x18
.equ TCS_TX_LEN,            0x1C
.equ TCS_TX_SENT,           0x20
.equ TCS_IS_TLS,            0x24            // u8 1 if port 443 TLS 1.3 session
.equ TCS_RTX_COUNT,         0x25            // u8 RTO retransmissions since the last forward ACK
.equ TCP_MAX_RTX,           8               // give a slot up after this many unanswered RTO bursts: 39.75 s, or its deadline
.equ TCP_MAX_PROBES,        8               // ... or window probes
.equ TCS_LAST_TICK,         0x28
.equ TCS_TX_BUF_PTR,        0x30
.equ TCS_TX_BASE_SEQ,       0x38
.equ TCS_PEER_WND,          0x3C
.equ TCS_SEND_FIN,          0x3E
.equ TCS_DUP_ACKS,          0x3F

// Extended TLS 1.3 Server Certificate, Factotum P-256 Enclave & ACME HTTP-01 State (0x1800 .. 0x3800)
.equ ST_TLS_CERT_LEN,       0x1840          // u32 DER X.509v3 leaf certificate byte length
.equ ST_TLS_CERT_DER,       0x1848          // 512B DER X.509v3 boot leaf certificate
.equ ST_ACME_TOK_LEN,       0x1A50          // u32 ACME HTTP-01 token len
.equ ST_ACME_VAL_LEN,       0x1A54          // u32 ACME HTTP-01 key-authorization len
.equ ST_ACME_TOK_STR,       0x1A58          // 128B ACME HTTP-01 token
.equ ST_ACME_VAL_STR,       0x1AD8          // 256B ACME HTTP-01 key-authorization
.equ ST_TLS_P256_PRIV,      0x1C00          // 32B Factotum NIST P-256 private scalar (BE32, non-exportable)
.equ ST_TLS_P256_PUB,       0x1C20          // 65B Factotum NIST P-256 uncompressed public key (04||Qx||Qy)
.equ ST_TLS_CERT_ALG,       0x1C68          // u32 active TLS 1.3 CertificateVerify alg (0=P256 0x0403, 1=Ed25519 0x0807)
.equ ST_TLS_CERT_CUSTOM,    0x1C6C          // u32 1 when public CA / ACME cert chain is installed
.equ ST_TLS_CERT_COUNT,     0x1C70          // u32 number of X.509v3 certificates in ST_TLS_CERT_LIST (1..4)
.equ ST_TLS_CERT_LIST_LEN,  0x1C74          // u32 byte length of RFC 8446 certificate_list (128..6144)
.equ ST_TLS_CERT_LIST,      0x2000          // 6144B active RFC 8446 TLS 1.3 certificate_list (0x2000..0x37FF)

// Sealed storage, entropy, credentials and per-subsystem state (0x3800 .. 0xFFFF)
.equ ST_SEAL_MODE,          0x3800          // u32 0=no variable store (memory-only commits) 1=key created this boot 2=key loaded
.equ ST_STORAGE_MODE,       0x3804          // u32 0=memory only 1=durable 2=volume rejected (commits refused)
.equ ST_STORAGE_REASON,     0x3808          // u32 why the last volume was rejected (STR_* below), 0 = none
.equ ST_SEAL_KMAC,          0x3810          // 32B HMAC-SHA-256 key of the CoW superblock
.equ ST_SEAL_KENC,          0x3830          // 32B key-derivation key of the sealed secrets block
.equ ST_SEAL_KAUD,          0x3850          // 32B HMAC-SHA-256 key of the audit chain
.equ ST_SEAL_FLOOR,         0x3870          // u64 lowest acceptable generation; of that one only the volume with ST_FLOOR_MAC
.equ ST_COW_GEN64,          0x3878          // u64 generation of the active volume
.equ ST_DRBG_KEY,           0x3890          // 32B generator key, replaced on every request
.equ ST_DRBG_READY,         0x38B0          // u32 1 once seeded from at least one hardware or firmware source
.equ ST_ENTROPY_SRC,        0x38B4          // u32 bit0=EFI_RNG_PROTOCOL bit1=RNDR bit2=sealed seed
.equ ST_ENTROPY_POOL,       0x38C0          // 64B collected before ExitBootServices, wiped after seeding
.equ ST_AUTH_MODE,          0x3900          // u32 0=no credential 1=one-time bootstrap token 3=owner token
.equ ST_REQ_TLS,            0x3904          // u32 1 while the request being served arrived over TLS
.equ ST_REQ_ID,             0x3908          // u64 request counter
.equ ST_ROOT_VERIFIER,      0x3910          // 32B SHA-256("ADAMANT-ROOT-v1" || 0x00 || token)
.equ ST_CAP_EPOCH64,        0x3950          // u64 revocation epoch
.equ ST_CALLER_ID,          0x3958          // u64 principal of the current request: 0=anonymous 1=owner, else the seal's id
.equ ST_CALLER_META,        0x3960          // u64 capability word of the current request (owner: all ones)
.equ ST_IMAGE_SHA256,       0x3970          // 32B SHA-256 of the running image
.equ ST_NVME_BAR_LEN,       0x3A10          // u64 BAR lengths reported by the firmware
.equ ST_ENA_BAR_LEN,        0x3A18
.equ ST_ENA_MEM_LEN,        0x3A20
.equ ST_RT_READY,           0x3A28          // u32 1 while firmware's SetVariable can be called after ExitBootServices
.equ ST_RT_SETVAR,          0x3A30          // u64 its address
// Private areas, one owner each
.equ ST_NET_PRIV,           0x3B00          // 256B metal/tcp.bfc, metal/ena.bfc
.equ ST_NET_ISN_KEY,        0x3B00          // 32B boot secret of the TCP initial sequence numbers (RFC 6528)
.equ ST_NET_TICK,           0x3B20          // u64 counter when the network timers last ran
.equ ST_ARP_TICK,           0x3B28          // u64 counter when the gateway was last asked for its MAC
.equ ST_ARP_PENDING,        0x3B30          // u32 1 while that request is unanswered
.equ ST_NET_RST_TOKENS,     0x3B34          // u32 resets that may still go to segments without a connection
.equ ST_NET_EXPIRED,        0x3B38          // u32 slots freed by a deadline
.equ ST_NET_CHALLENGES,     0x3B3C          // u32 challenge ACKs sent
.equ ST_DHCP_SRC_IP,        0x3B40          // u32 source address of the OFFER taken
.equ ST_IMDS_SND_UNA,       0x3B44          // u32
.equ ST_IMDS_PARSE,         0x3B48          // u64 parser word of imds_http_step
.equ ST_IMDS_TRIES,         0x3B50          // u32 connections left for this boot
.equ ST_ENA_RX_OWNED,       0x3B54          // u32 RX buffers the device holds, one bit per request id
.equ ST_ENA_TX_OWNED,       0x3B58          // u32 TX buffers the device holds
.equ ST_ENA_RX_NEXT,        0x3B5C          // u32 where the search for a free RX buffer starts
.equ ST_ENA_TX_NEXT,        0x3B60          // u32 ... TX buffer
.equ ST_ENA_BAD_CQE,        0x3B64          // u32 completions for a request id that was not outstanding
.equ ST_L4_CSUM_BAD,        0x3B68          // u32 IPv4 packets for us whose TCP, UDP or ICMP checksum was wrong
.equ ST_IMDS_PAUSE,         0x3B6C          // u32 ms between the last failure and the next connection (bf_imds_pause)
.equ ST_IMDS_DUE,           0x3B70          // u64 counter: the open connection is given up then, or the next one opened
.equ ST_IMDS_SETTLED,       0x3B78          // u32 1 once the start no longer waits for the instance id
.equ ST_GICD,               0x3B80          // u64 interrupt controller, 0 = the firmware names none that we can use
.equ ST_GICR,               0x3B88          // u64 redistributors, u64 length of all of them
.equ ST_TIMER_IRQ,          0x3B98          // u32 1 once an interrupt of the timer has arrived
.equ ST_DHCP_GOT,           0x3BA0          // 4 * u32 what the message at hand says: mask, router, server, type; then which of them it had
.equ ST_DHCP_SEEN,          0x3BB0
.equ ST_TLS_OUT_LEN,        0x3BB4          // u32 bytes that tls13_on_tcp_data and tls13_goodbye want sent
.equ ST_TLS_OUT_AT,         0x3BB8          // u64 and where they are
.equ ST_SEG_SRC,            0x3BC0          // the TCP segment at hand, 8 * u32: every field of it is read once
.equ ST_SEG_PORTS,          0x3BC4          // the sender's port | ours << 16, as in a slot
.equ ST_SEG_SEQ,            0x3BC8
.equ ST_SEG_ACK,            0x3BCC
.equ ST_SEG_FLAGS,          0x3BD0
.equ ST_SEG_WND,            0x3BD4
.equ ST_SEG_LEN,            0x3BD8
.equ ST_SEG_DATA,           0x3BDC          // where its bytes are among the buffers of the network card
.equ GICR_RANGE_MAX,        0x1000000       // 128 CPUs
.equ ST_NVME_PRIV,          0x3C00          // 256B metal/nvme.bfc, uefi_seal.S
.equ ST_AUDIT_HEAD,         0x3C00          // 32B head of the audit chain; ST_AUDIT_CHAIN shows its first 8 bytes
.equ ST_KV_ISSUED,          0x3C20          // u64 highest record version given out since boot
.equ ST_KV_FLOOR,           0x3C28          // u64 the next version is above this one
.equ ST_KV_RESERVED,        0x3C30          // u64 COWH_KVRES of the last durable volume
.equ ST_NVME_NSZE,          0x3C38          // u64 blocks of namespace 1
.equ ST_NVME_TICKS,         0x3C40          // u64 how long to wait for the controller to change state
.equ ST_NVME_DEPTH,         0x3C48          // u32 entries of every queue
.equ ST_NVME_STATE,         0x3C4C          // u32 0=no device 1=unusable 2=ready 3=did not stop: its DMA pages stay unused
.equ ST_NVME_LAYOUT,        0x3C50          // u32 1 once the partition table is ours: nothing is written before
.equ ST_FLOOR_PENDING,      0x3C54          // u32 1 while the firmware's rollback floor is behind the last commit
.equ ST_SNAP_LOADED,        0x3C58          // u32 snapshot banks in memory that have been verified
.equ FLOOR_BYTES,           40
.equ ST_FLOOR_MAC,          0x3C60          // 32B COWH_MAC of the volume of generation ST_SEAL_FLOOR
.equ ST_SVC_PRIV,           0x3D00          // 256B caller of the last request, as tests/security/program.py shows it
.equ SVP_CLASS,             0x3D00          // u32 caller of this request: 0 nobody 1 owner 2 seal 3 bootstrap token
.equ SVP_DIRTY,             0x3D04          // u32 namespaces with uncommitted changes (authz_cell bits), SVP_DIRTY_SVC
.equ SVP_DIRTY_SVC,         0x100           // uncommitted results of services: anybody who may commit may commit these too
.equ SVP_SERIAL,            0x3D08          // u64 id of the last seal minted
.equ SVP_CALLER_EXP,        0x3D10          // u32 expiry of the caller's seal in seconds of uptime, 0 = none
.equ SVP_SUPPRESSED,        0x3D14          // u32 refusals that were counted but not recorded one by one
.equ SVP_DENY_TOKENS,       0x3D18          // u32 refusals that may still be recorded now
.equ SVP_DENY_SEC,          0x3D1C          // u32 when that budget was last refilled
.equ SVP_REASON,            0x3D20          // u32 authz_decide reason of the last refusal
.equ SVP_LIMIT_LEN,         0x3D24          // u32 length of the path that limits the caller's seal, 0 = none
.equ SVP_PUBLISHED,         0x3D28          // u32 files that the last commit published
.equ SVP_LIMIT,             0x4C00          // 48B that path
.equ SEAL_PATH_MAX,         48
.equ SVP_PEERS,             0x3D40          // 8 * 16B: peer IPv4, failed attempts left, seconds of uptime, 0
.equ SVP_HEAD,              0x3DC0          // 64B parsed HTTP head (HD_*)
.equ ST_CPU_PRIV,           0x3E00          // 512B metal/exc.bfc, metal/mmu.bfc
// This CPU. TPIDR_EL1 holds the STATE address while the kernel runs, so an exception never has to trust a register.
.equ CPU_X20,               ST_CPU_PRIV + 0x00      // u64 Gen2 code delta
.equ CPU_MODE,              ST_CPU_PRIV + 0x08      // u32 CPU_M_*: what is running, decides who owns an exception
.equ CPU_EL0_READY,         ST_CPU_PRIV + 0x0C      // u32 1 once the EL0 self-test passed on this CPU
.equ CPU_SAVED_SP,          ST_CPU_PRIV + 0x10      // u64 kernel stack to return to
.equ CPU_STEPS,             ST_CPU_PRIV + 0x18      // u64 instructions the worker has retired
.equ CPU_ENTRY_CLASS,       ST_CPU_PRIV + 0x20      // u32 1 = firmware handed over at EL1, 2 = at EL2
.equ CPU_EL0_TEST,          ST_CPU_PRIV + 0x24      // u32 self-test cases that failed, one bit each
.equ CPU_ESR,               ST_CPU_PRIV + 0x28      // u64 last fault: syndrome, address, instruction
.equ CPU_FAR,               ST_CPU_PRIV + 0x30
.equ CPU_ELR,               ST_CPU_PRIV + 0x38
.equ CPU_EL0_STATUS,        ST_CPU_PRIV + 0x40      // u32 how the last el0_enter ended: 0 = done, 1 = a fault, 2 = too many instructions
.equ CPU_RT_COUNT,          ST_CPU_PRIV + 0x48      // u32 entries in ST_RT_REGIONS
.equ CPU_CTX,               ST_CPU_PRIV + 0x50      // u64 registers of the program that runs at EL0: ST_PROGRAM or ST_JOB
.equ CPU_TTBR,              ST_CPU_PRIV + 0x58      // u64 the kernel's page tables, which are the program's too
.equ ST_OS_WORD,            ST_CPU_PRIV + 0x60      // u64 executive state (bf_os_boot_advance): bit 60 = the firewall is on
.equ CPU_M_KERNEL,          0
.equ CPU_M_WORKER,          1
.equ CPU_M_FIRMWARE,        2
.equ CPU_M_PANIC,           3
.equ CPU_M_PROGRAM,         4
.equ EL0_FUEL,              1024                    // instructions one handler run may retire
.equ ST_ROOM,               0x7100          // 1 KiB: what the start asks the firmware for
.equ ST_WORKER,             0x7800          // 0x560 bytes: the registers of the code that el0_enter runs, as at ST_PROGRAM
// That code, as metal/steps.bfc makes it: where each piece stands in the EL0 code pages, and the instructions of the last one
.equ EL0_STUB_LOAD,         8
.equ EL0_STUB_STORE,        16
.equ EL0_STUB_SYSREG,       24
.equ EL0_STUB_FP,           32
.equ EL0_STUB_SPIN,         40
.equ EL0_STUB_REGS,         44
.equ EL0_STUB_REGS_COUNT,   34
.equ EL0_STUBS_BYTES,       180
.equ ST_RT_REGIONS,         0xE000          // 256 * {u64 base | region kind, u64 pages}: firmware runtime memory
.equ RT_REGIONS_MAX,        256
.equ ST_EXC_STACK_TOP,      0x10000         // 4 KiB stack for exceptions taken in EL1, whose own stack may be the problem

// Requests that wait for a job (metal/tcp.bfc)
.equ ST_REST,               0x6F00          // 16 * u64 the counter when the request in this slot began to wait, 0 = it does not
.equ ST_REST_DUE,           0x6F80          // u32 bit i: the one in slot i is asked again next
.equ ST_REST_NEXT,          0x6F88          // u64 the counter when it is looked again whether a job has ended
.equ REST_MOST,             8               // this many wait at the same time, so that slots go round
.equ REST_SECONDS,          8               // this long, for a connection on which nothing is heard for ten seconds is given up
.equ ST_ENA_ANSWER,         0x7000          // 64B answer of the network card's last command
.equ ST_CRYPTO_PRIV,        0x4000          // 2048B crypto_runtime.S, uefi_entropy.S
// The program at EL0 and what it asked for (metal/program.bfc), 0x560 bytes at 0x6000
.equ ST_PROGRAM,            0x6000
.equ PRG_X,                 0x000           // 31 * u64 its registers while the kernel runs
.equ PRG_SP,                0x0F8
.equ PRG_PC,                0x100
.equ PRG_PSTATE,            0x108
.equ PRG_FPCR,              0x110           // u32, then FPSR
.equ PRG_REGS_BYTES,        0x118
.equ PRG_ARENA,             0x118           // u64 address of its memory
.equ PRG_TOP,               0x120           // u64 end of its stack
.equ PRG_START_STATE,       0x128           // u64 PSTATE that it starts with
.equ PRG_UNIX_MS,           0x130           // u64 Unix time at ST_BOOT_TICKS, 0 = unknown; +8 the counter when the firmware was asked
.equ PRG_READY,             0x140           // u32 1 while it waits for a message
.equ PRG_DONE,              0x144           // u32 what became of the message: 0 nothing yet, 1 answered, 2 no answer
.equ PRG_TRAPS,             0x148           // u32 traps that it went on from
.equ PRG_LOST,              0x14C           // u32 times that it had to start again from its disk
.equ PRG_DISK,              0x150           // u32 bf_prog_disk
.equ PRG_IID_SENT,          0x154           // u32 length of the instance id that it knows
.equ PRG_ANSWER,            0x158           // u64 address in its memory, u64 length
.equ PRG_ANSWER_LEN,        0x160
.equ PRG_BODY,              0x168           // u64 address of the second part of the message, u64 length
.equ PRG_BODY_LEN,          0x170
.equ PRG_HEAD_LEN,          0x178           // u64 length of the first part, which is in PRG_HEAD
.equ PRG_FACTS,             0x180           // 64B what it last told the drivers
.equ PRG_SECRET,            0x1C0           // 48B zero but for a moment
.equ PRG_ROOT,              0x1F0           // 32B root key of the storage keys: it has to get it again when it starts again
.equ PRG_NEED,              0x210           // 16 * u32 bytes that the request in this slot must have
.equ PRG_HEAD,              0x250
.equ PRG_HEAD_BYTES,        0x110
.equ PRG_V,                 0x360           // 32 * 16B its vector registers
.equ PRG_LIMIT,             0x560           // u64 ticks that it may compute for one message
.equ PRG_LEFT,              0x568           // u64 ticks that are left
.equ PRG_UNTIL,             0x570           // u64 counter when it is interrupted
.equ PRG_OVER,              0x578           // u32 1 = it was stopped for this message, and tidies up
.equ PRG_GRACE,             0x57C           // u32 times that it may still go on for a millisecond, because the collector is at the state
.equ PRG_STOPS,             0x580           // u32 messages that took too long
.equ PRG_TTBR,              0x588           // u64 page tables that it runs under, 0 = the kernel's
.equ PRG_STAYS,             0x594           // u32 1 = the last answer says that its connection stays open, which PRG_KEEP allowed
.equ PRG_KEEP,              0x590           // u32 flags of the last request that it got; bit 4 = its connection may stay open

// A job (metal/jobs.bfc): the same fields for its registers and its time, and these. Each processor that runs jobs has them in a STATE of its own (metal/cores.bfc). While
// JOB_STATE is 1 they are that processor's, but for JOB_STOP; otherwise they are the first one's, but for JOB_DIRT and JOB_ALIVE.
.equ ST_JOB,                0x6800
.equ JOB_STATE,             0x590           // u32 0 = there is none, 1 = it runs, 2 = it has ended
.equ JOB_WHY,               0x594           // u32 0 = with an answer, 1..64 = with that trap, 65 = its time was over, 66 = it did something it may not
.equ JOB_LEN,               0x598           // u64 bytes in the box: the task until it was taken, then the answer
.equ JOB_USED,              0x5A0           // u64 ticks that it has computed
.equ JOB_TOOL,              0x5A8           // u32 which program
.equ JOB_NUMBER,            0x5AC           // u32 which job it is, from 1 on, 0 = there was none yet
.equ JOB_TAKEN,             0x5B0           // u32 1 once it has its task
.equ JOB_STOP,              0x5B4           // u32 1 = it is not wanted any more
.equ JOB_BASE,              0x5B8           // u64 its memory, divisible by 2 MiB, 0 = the machine has none for jobs
.equ JOB_ARENA_BYTES,       0x5C0           // u64
.equ JOB_DIRT,              0x5C8           // u64 address from which on its memory is still to be cleared, 0 = clean
.equ JOB_READY,             0x5D0           // u32 1 = a job can be started
.equ JOB_ALIVE,             0x5D4           // u32 how far the start of its processor is: 1 = it has its own page tables, and every barrier around EL0 holds there, 2 = its timer interrupts, 3 = a call wakes it
.equ JOB_BEAT,              0x5D8           // u64 the counter when it last worked on a job
.equ JOB_CPU,               0x5E0           // u64 its processor (MPIDR), 0 = the first one, between two packets
.equ JOB_GO,                0x5E8           // u32 1 = its interrupts are set up
// Only the first processor uses these, but every STATE has the first of them
.equ ST_SLOT,               ST_JOB + 0x5F0  // u64 address of the STATE whose job is meant
.equ JOB_SLOTS,             0x5F8           // u32 how many can run at the same time
.equ JOB_STARTS,            0x5FC           // u32 jobs since the start of the machine
.equ JOB_AT,                0x600           // 7 * u64 the STATE of each
.equ JOB_MOST,              7
.equ JOB_BLOCKS,            0x638           // u32 blocks of memory for jobs that the firmware gave, then their addresses
.equ JOB_CORES,             0x63C           // u32 other processors that the firmware names, at most 7, then MPIDR and place of the redistributor of each
.equ JOB_BLOCK_AT,          0x640
.equ JOB_CORE_AT,           0x680
.equ JOB_PSCI,              0x6F0           // u32 1 = the firmware says that PSCI is there
.equ JOB_GICR,              0x6F8           // u64 the redistributor that is being set up

// Its memory, in blocks of 2 MiB. The unmapped ones are guards.
.equ JOB_BLOCK,             0x200000
.equ JOB_BOX_BYTES,         0x2000000       // 32 MiB for the task and the answer: only the kernel reaches them
.equ JOB_STACK_OFF,         0x2200000
.equ JOB_STACK_BYTES,       0x800000
.equ JOB_CPU_OFF,           0x2C00000       // what its processor has for itself, at the places of the workspace: stack, STATE, and what the self-test runs at EL0
.equ JOB_CPU_BYTES,         0x400000
.equ JOB_ARENA_OFF,         0x3000000
.equ CORE_ENTRY,            0x18A0          // where another processor starts in the supervisor's code

.equ ST_KV_AUTHOR,          0x5000          // 64 * u64: who wrote record i since the last commit, principal + 1; 0 = committed

// Parsed HTTP head at SVP_HEAD; offsets are relative to the start of the request
.equ HD_STATUS,             0x00            // u32 0 = more bytes needed, 200, or the status to refuse with
.equ HD_LEN,                0x04            // u32 bytes up to and including the empty line
.equ HD_CLEN,               0x08            // u64 Content-Length, 0 when absent
.equ HD_METHOD,             0x10            // u32 1 GET 2 HEAD 3 POST 4 PUT 5 DELETE 6 OPTIONS, 0 = another token
.equ HD_TARGET,             0x14            // u32 offset, then length, of the request target
.equ HD_TARGET_LEN,         0x18
.equ HD_AUTH,               0x1C            // u32 offset, then length, of the Authorization value (offset 0 = no such field)
.equ HD_AUTH_LEN,           0x20
.equ HD_HOST,               0x24
.equ HD_HOST_LEN,           0x28
.equ HD_FACTS,              0x2C            // u32 http_head_admit facts
.equ HD_COUNTS,             0x30            // u32 Host | Content-Length << 8 | Authorization << 16

// ST_STORAGE_REASON
.equ STR_NONE,              0
.equ STR_BAD_MAC,           1               // superblock not authentic for this instance
.equ STR_ROLLBACK,          2               // authentic, but older than ST_SEAL_FLOOR, or not the volume that has this number
.equ STR_BAD_DIGEST,        3               // payload does not match the authenticated digest
.equ STR_BAD_STRUCTURE,     4               // an extent, count or length is out of range
.equ STR_BAD_LAYOUT,        5               // namespace, GPT or partition does not match
.equ STR_IO_ERROR,          6

// Per-Slot 32 KiB TLS 1.3 Session Context Offsets (within WS + WS_TLS_SESS_OFF + slot * 0x8000)
.equ TLSS_STATE,            0x0000          // u32 0=WAIT_CH 1=WAIT_CFIN 2=ESTABLISHED 3=CLOSED 4=WAIT_CH2 (after HelloRetryRequest)
.equ TLSS_ENC_LEN,          0x0004          // u32 bytes of the current record in TLSS_ENC_BUF
.equ TLSS_CLI_SEQ,          0x0008          // u64 client record sequence number
.equ TLSS_SRV_SEQ,          0x0010          // u64 server record sequence number
.equ TLSS_HS_LEN,           0x0018          // u32 bytes of the current handshake message in TLSS_HS_BUF
.equ TLSS_FLAGS,            0x001C          // u32 TLSF_*
.equ TLSS_SKIPPED,          0x0020          // u32 bytes of early data skipped
.equ TLSS_IDLE,             0x0024          // u32 records in a row that moved nothing forward
.equ TLSS_TRANSCRIPT,       0x0030          // 112B SHA-256 context over the handshake messages
.equ TLSS_C_AP_TRAFFIC,     0x00A0          // 32B client_application_traffic_secret_N
.equ TLSS_S_AP_TRAFFIC,     0x00C0          // 32B server_application_traffic_secret_N
.equ TLSS_RX_KEY,           0x00E0          // 32B active client ChaCha20-Poly1305 key
.equ TLSS_RX_IV,            0x0100          // 12B its IV, always 32 bytes after the key
.equ TLSS_TX_KEY,           0x0110          // 32B active server ChaCha20-Poly1305 key
.equ TLSS_TX_IV,            0x0130          // 12B its IV
.equ TLSS_CLI_FIN,          0x0140          // 32B verify_data the client's Finished must carry
.equ TLSS_HS_BUF,           0x0200          // 12 KiB handshake message reassembly (0x0200..0x31FF)
.equ TLSS_HS_MAX,           0x3000
.equ TLSS_ENC_BUF,          0x3200          // 19.5 KiB record buffer; records are opened in place (0x3200..0x7FFF)

.macro addr reg, sym
    adrp \reg, \sym
    add  \reg, \reg, :lo12:\sym
.endm

// Address of a field of STATE that is too far for one immediate offset
.macro staddr reg, off
    add  \reg, x19, #((\off) & 0xFFF)
    add  \reg, \reg, #((\off) & 0xF000)
.endm

.macro mov32 reg, value
    movz \reg, #((\value) & 0xffff)
    movk \reg, #((\value) >> 16), lsl #16
.endm

.macro invoke symbol
    adrp x12, bf_\symbol
    add  x12, x12, :lo12:bf_\symbol
    add  x12, x12, x20
    blr  x12
.endm

// Per-slot extension record (TCX_*) of the TCP slot at \slot
.macro slot_ext reg, slot
    sub  \reg, \slot, x19
    add  \reg, x19, \reg, lsr #1
.endm

// Translate with the page tables at \tables from now on. Both have the kernel's code, its stack and its state at the same places.
.macro use_tables tables
    msr  ttbr0_el1, \tables
    isb
    tlbi vmalle1
    dsb  nsh
    isb
.endm
