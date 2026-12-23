// ============================================================================
// Adamant OS 1.1 — 160 MiB Physical Workspace & Control Block Offsets (AArch64)
// Preserved Executive Registers across all BAIFAI & HAL calls:
//   x19 = STATE Control Block physical base (WS + WS_STATE_OFF)
//   x20 = Active BAIFAI Generation-2 RO+X code delta (stage2 - kernel_begin)
//   x21 = BAIFAI 64-bit Adamant OS Executive State word
// ============================================================================

.equ WS_PAGES,              40960           // 160 MiB (40960 * 4 KiB = 0xA000 pages)
.equ WS_BYTES,              0x0A000000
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
.equ WS_EL0_SANDBOX_OFF,    0x00201000      // 248 KiB EL0 Worker Sandbox Execution Arena
.equ WS_EL0_GUARD_HI,       0x0023F000      // 4 KiB UNMAPPED EL0 Sandbox Upper Guard Page!
.equ WS_POST_GUARD_OFF,     0x00240000      // Start of post-guard RW+NX kernel data arena
.equ WS_TCP_RX_OFF,         0x00300000      // 16 * 128 KiB = 2 MiB Concurrent TCP (:80/:443) RX Buffers
.equ WS_TLS_SESS_OFF,       0x00500000      // 512 KiB (16 * 32 KiB) Native TLS 1.3 Session Contexts
.equ WS_AUDIT_OFF,          0x00580000      // 256 KiB Hash-Chained Security Audit Ledger + Services
.equ WS_SNAP_ARENA_OFF,     0x005C0000      // 256 KiB Snapshot Metadata & Dynamic .bf Worker Table
.equ WS_HTTP_PLAIN_OFF,     0x00600000      // 6 MiB TLS 1.3 Plaintext HTTP Response Scratch
.equ WS_HTTP_TX_OFF,        0x00C00000      // 6 MiB Beacon JSON / MCP / Decode Scratch Arena
.equ WS_LIVE_COW_OFF,       0x01200000      // 6 MiB Live Merkle CoW Filesystem + ACID KV Store
.equ WS_STAGE_COW_OFF,      0x01800000      // 6 MiB Staged Merkle CoW Filesystem + ACID KV Store
.equ WS_SCRATCH_COW_OFF,    0x01E00000      // 6 MiB NVMe Readback & TLS Record/AEAD Scratch
.equ WS_SNAP_BANKS_OFF,     0x02400000      // 8 * 6 MiB = 48 MiB O(1) CoW In-Memory/NVMe Snapshots
.equ WS_TCP_TX_OFF,         0x05400000      // 16 * 4 MiB = 64 MiB ACK-Paced Concurrent TCP/TLS TX Buffers

// Persistent GPT Partition 2 LBAs (512-byte sectors on root NVMe disk)
.equ NVME_RING_A_LBA,       0x20000         // LBA 131072 (6 MiB CoW Root A + Inodes + KV + Audit)
.equ NVME_RING_B_LBA,       0x30000         // LBA 196608 (6 MiB CoW Root B + Inodes + KV + Audit)
.equ NVME_SNAP0_LBA,        0x40000         // 8 * 8 MiB CoW Snapshot Banks on NVMe (LBA 0x40000..0x60000)

// CoW Volume Internal Layout (within each 6 MiB = 0x600000 CoW Bank):
//   0x000000 .. 0x0000FF : 256-byte Merkle CoW Superblock (Magic "ADMNTCOW", MetaWord, 32B SHA-256 Merkle Root, 32B Sealed P-256 Key)
//   0x000100 .. 0x0060FF : 128 * 192B = 24,576B Inode Directory
//   0x006100 .. 0x00A0FF :  64 * 256B = 16,384B ACID KV Table Directory
//   0x00A100 .. 0x00B0FF :  16 * 256B =  4,096B Verified .bf Dynamic Microservice Table (/api/*)
//   0x00B100 .. 0x00D0FF :  64 * 128B =  8,192B Tamper-Evident Hash-Chained Security Audit Ring
//   0x00D100 .. 0x00F0FF :               8,192B Persisted TLS 1.3 X.509v3 Certificate Chain (ACME / Let's Encrypt)
//   0x00F100 .. 0x5FFFFF : ~5.88 MiB Copy-on-Write File + KV Value Extent Arena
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
.equ COW_AUDIT_OFF,         0xB100
.equ COW_AUDIT_MAX,         64
.equ COW_AUDIT_STRIDE,      128
.equ COW_TLS_OFF,           0xD100
.equ COW_TLS_MAX_LIST,      6144
.equ COW_DATA_OFF,          0xF100
.equ COW_META_SPAN,         0xF000          // bytes from 0x0100..0xF100 covered before arena
.equ COW_ARENA_CAP,         0x5E0000
.equ COW_BANK_BYTES,        0x600000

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
.equ ST_RX_PKTS,            0x0100
.equ ST_TX_PKTS,            0x0108
.equ ST_HTTP_REQS,          0x0110

// Auth, Capability Master Key & IMDSv2
.equ ST_AUTH_READY,         0x0118
.equ ST_CAP_EPOCH,          0x011C
.equ ST_TOK_LO,             0x0120
.equ ST_TOK_HI,             0x0128
.equ ST_IID_LEN,            0x0130
.equ ST_IID_STR,            0x0138
.equ ST_IMDS_TOK_LEN,       0x0160
.equ ST_IMDS_TOK_STR,       0x0168
.equ ST_CAP_K0,             0x01E8
.equ ST_CAP_K1,             0x01F0
.equ ST_OUR_IPV6_LL,        0x01F8          // 16B IPv6 link-local fe80:: (EUI-64) at 0x01F8..0x0207

// IMDSv2 Client Slot (0x0210 .. 0x0240)
.equ ST_IMDS_CONN_ST,       0x0210
.equ ST_IMDS_SPORT,         0x0214
.equ ST_IMDS_SND_NXT,       0x0218
.equ ST_IMDS_RCV_NXT,       0x021C
.equ ST_IMDS_RX_LEN,        0x0220
.equ ST_IMDS_STEP,          0x0224

// Hardware MMU, Exceptions, PSCI, SMP, Firewall, TLS 1.3 & Supervisor Telemetry (0x0240 .. 0x03F0)
.equ ST_EFI_IMAGE_BASE,     0x0240
.equ ST_EFI_IMAGE_SIZE,     0x0248
.equ ST_PT_NEXT_PAGE,       0x0250          // u32 bump allocator index in WS_PTABLES_OFF (0..63)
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
.equ ST_TLS_PRIV_SCALAR,    0x02A0          // 32B ephemeral server X25519/Ed25519 seed (RAM-only, CSPRNG)
.equ ST_TLS_X25519_PUB,     0x02C0          // 32B server X25519 public key
.equ ST_TLS_ED25519_PUB,    0x02E0          // 32B server Ed25519 public key
.equ ST_TLS_HANDSHAKES,     0x0300          // u64 completed TLS 1.3 handshakes (:443)
.equ ST_TLS_RECORDS_RX,     0x0308          // u64 decrypted ChaCha20-Poly1305 TLS 1.3 records
.equ ST_TLS_RECORDS_TX,     0x0310          // u64 encrypted ChaCha20-Poly1305 TLS 1.3 records
.equ ST_CRYPTO_POST_OK,     0x0318          // u32 1 when boot RFC SHA-256 + ChaCha20-Poly1305 self-test passes

// Firewall, Snapshots, KV, Services, Audit & Signed A/B Boot State
.equ ST_FW_SYN_TOKENS,      0x0320          // u32 current SYN burst token bucket
.equ ST_FW_SYN_CAP,         0x0324          // u32 max SYN burst tokens (default 256)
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

// IMDSv2 4 KiB HTTP Buffer (0x0400 .. 0x13FF)
.equ ST_IMDS_BUF,           0x0400

// 16 Concurrent Dual-Port (:80 HTTP & :443 TLS 1.3 HTTPS) TCP Slots at 0x1400 (64B each = 1024B)
.equ ST_TCP_TABLE,          0x1400
.equ TCP_SLOT_SIZE,         64
.equ TCP_MAX_SLOTS,         16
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
.equ TCS_IS_TLS,            0x24            // u32 1 if port 443 TLS 1.3 session
.equ TCS_LAST_TICK,         0x28
.equ TCS_TX_BUF_PTR,        0x30
.equ TCS_TX_BASE_SEQ,       0x38
.equ TCS_PEER_WND,          0x3C
.equ TCS_SEND_FIN,          0x3E
.equ TCS_DUP_ACKS,          0x3F

// Extended TLS 1.3 Server Certificate, Factotum P-256 Enclave & ACME HTTP-01 State (0x1800 .. 0x3800)
.equ ST_TLS_ED25519_EXP,    0x1800          // 64B SHA-512 expanded Ed25519 secret scalar || prefix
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

// Per-Slot 32 KiB TLS 1.3 Session Context Offsets (within WS + WS_TLS_SESS_OFF + slot * 0x8000)
.equ TLSS_STATE,            0x0000          // u32 0=WAIT_CH 1=WAIT_CFIN 2=ESTABLISHED 3=CLOSED
.equ TLSS_ENC_LEN,          0x0004          // u32 buffered raw TLS record bytes
.equ TLSS_CLI_SEQ,          0x0008          // u64 client record sequence number
.equ TLSS_SRV_SEQ,          0x0010          // u64 server record sequence number
.equ TLSS_TRANS_LEN,        0x0018          // u32 handshake transcript byte length
.equ TLSS_HS_SECRET,        0x0020          // 32B handshake_secret
.equ TLSS_C_HS_TRAFFIC,     0x0040          // 32B client_handshake_traffic_secret
.equ TLSS_S_HS_TRAFFIC,     0x0060          // 32B server_handshake_traffic_secret
.equ TLSS_C_AP_TRAFFIC,     0x0080          // 32B client_application_traffic_secret_0
.equ TLSS_S_AP_TRAFFIC,     0x00A0          // 32B server_application_traffic_secret_0
.equ TLSS_RX_KEY,           0x00C0          // 32B active client ChaCha20-Poly1305 key
.equ TLSS_RX_IV,            0x00E0          // 12B active client ChaCha20-Poly1305 IV
.equ TLSS_TX_KEY,           0x00F0          // 32B active server ChaCha20-Poly1305 key
.equ TLSS_TX_IV,            0x0110          // 12B active server ChaCha20-Poly1305 IV
.equ TLSS_CLI_FIN_KEY,      0x0120          // 32B client finished HMAC key
.equ TLSS_TRANS_BUF,        0x0200          // 12 KiB Handshake Transcript Buffer (0x0200..0x31FF)
.equ TLSS_ENC_BUF,          0x3200          // 19.5 KiB Raw TLS Record Reassembly Buffer (0x3200..0x7FFF)

.macro addr reg, sym
    adrp \reg, \sym
    add  \reg, \reg, :lo12:\sym
.endm

.macro invoke symbol
    adrp x12, bf_\symbol
    add  x12, x12, :lo12:bf_\symbol
    add  x12, x12, x20
    blr  x12
.endm
