# Adamant OS 1.0 — Zero-Shell AI Agent Protocol (`ACP` & `MCP`)

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

Adamant exposes **no SSH port, no PTY, and no shell**. Authorized AI agents
interact with any Adamant instance over Native TLS 1.3 (`https://<host>:443`)
through two complementary machine interfaces:

1. **Auto-Discovery**: `GET https://<host>/.well-known/adamant.json` (and `/llms.txt`)
2. **Binary Machine-to-Machine ACP (`POST https://<host>/_acp`)**: Fixed 64-byte
   binary state-vector & SHA-256 Merkle root frames (`0` bytes of JSON/ASCII).
3. **22-Tool Namespace MCP Portal (`POST https://<host>/mcp`)**: Standard
   Streamable HTTP Model Context Protocol (`2025-03-26`) for zero-client-code
   agent onboarding.

---

## 1. Binary Agent Capsule Protocol (`POST /_acp`)

### 64-Byte Little-Endian Request Header (`ADMNTACP`)

| Offset | Type | Field | Description |
| :--- | :--- | :--- | :--- |
| `+0x00` | `u64` | `magic` | `0x504341544E4D4441` (`"ADMNTACP"`) |
| `+0x08` | `u32` | `opcode` | `1=STATE_VEC`, `2=KV_GET_BIN`, `3=KV_PUT_CAS_BIN`, `4=RCPU_EVAL_BIN`, `5=FACTOTUM_SIGN_BIN`, `6=COMMIT_MERKLE` |
| `+0x0C` | `u32` | `flags` | `bit 0`: auto-commit to NVMe; `bits [2:1]`: `cas_mode` (`0=any`, `1=if_ver_eq`, `2=if_absent`) |
| `+0x10` | `u64` | `cap_meta` | Inline Factotum capability metadata word (or `0` when using HTTP `Bearer` header) |
| `+0x18` | `u64` | `cap_mac` | Inline Factotum capability 64-bit keyed seal tag |
| `+0x20` | `u64` | `arg0` | `key_len` (opcode `3`) or `handler_op` (`1..7`, opcode `4`) |
| `+0x28` | `u64` | `arg1` | `expected_version` (opcode `3`) or `req_param` (opcode `4`) |
| `+0x30` | `u64` | `reserved0` | `0` |
| `+0x38` | `u64` | `payload_len` | Byte length (`0..16384`) immediately following the 64-byte header |

### 64-Byte Little-Endian Response Header + Raw Binary Payload

| Offset | Type | Field | Description |
| :--- | :--- | :--- | :--- |
| `+0x00` | `u64` | `magic` | `0x504341544E4D4441` (`"ADMNTACP"`) |
| `+0x08` | `u32` | `status` | `200`, `201`, `400`, `401`, `403`, `404`, `409`, `413`, `500` |
| `+0x0C` | `u32` | `result_len` | Trailing binary payload length (`48` for `STATE_VEC`, `64` for Ed25519 signature, or `val_len`) |
| `+0x10` | `u64` | `exec_state` | Live 64-bit BAIFAI executive register (`x21`) |
| `+0x18` | `u64` | `result_u64` | Tuple CAS version, capsule return register, committed generation, or audit chain head |
| `+0x20` | `32B` | `merkle_root` | Live **256-bit SHA-256 Merkle Root** over all files, KV tuples, services, and audit entries |

---

## 2. 22-Tool Namespace MCP Portal (`POST /mcp`)

| Tool | Required `rfork` Namespace | Required Right | Purpose |
| :--- | :--- | :--- | :--- |
| `adamant_status` | Public / `/sys` | — | Full MMU `W^X`, TLS 1.3, SHA-256 Merkle root, SMP, & health telemetry |
| `adamant_ns_walk` | Target tree (`1..8`) | `READ` / `WRITE` | Walk `/web/*`, `/kv/*`, `/dump/<0..7>/*` (Venti time-travel), `/factotum/pub`, `/net`, `/srv`, `/plumb`, `/sys` |
| `adamant_factotum` | `/factotum` (`bit 3`) | `SIGN` / `ADMIN` | Read Ed25519/X25519/P-256 public keys, sign challenges (`Ed25519`) or CSRs (`sign_p256`) in-enclave, mint scoped `cap_*` seals, or `revoke_all` in `O(1)` |
| `adamant_tls_cert` | `/factotum` (`bit 3`) | `WRITE\|ADMIN` (`66`) | Hot-load & persist a public CA / Let's Encrypt X.509v3 TLS 1.3 certificate chain bound to Factotum's non-exportable P-256 key |
| `adamant_rcpu_eval` | `/srv` (`bit 5`) | `EXEC` (`4`) | Execute a totality-verified `.bf` compute/DB capsule inside an `rfork` sandbox (`ns_mask & 111`) |
| `adamant_plumb` | `/plumb` (`bit 6`) | `WRITE` (`2`) | Route typed event directly to live `/srv/<dst_port>` worker capsule |
| `adamant_list_files` | `/web` (`bit 0`) | `READ` (`1`) | List committed web assets, sizes, FNV-64 ETags, and SHA-256 Merkle root |
| `adamant_get_file` | `/web` (`bit 0`) | `READ` (`1`) | Read asset from `live` or `staged` CoW volume |
| `adamant_put_file` | `/web` (`bit 0`) | `WRITE` (`2`) | Stage (and optionally commit) web asset validated by `bf_cow_inode_admit` |
| `adamant_delete_file` | `/web` (`bit 0`) | `WRITE` (`2`) | Excise asset extent without fragmentation |
| `adamant_kv_get` | `/kv` (`bit 1`) | `READ` (`1`) | Point read tuple + 32-bit CAS version |
| `adamant_kv_put` | `/kv` (`bit 1`) | `WRITE` (`2`) | Transactional write or Compare-And-Swap (`409` on version mismatch) |
| `adamant_kv_scan` | `/kv` (`bit 1`) | `READ` (`1`) | Prefix/range scan across ACID KV database tuples |
| `adamant_service_deploy`| `/srv` (`bit 5`) | `EXEC` (`4`) | Mount a built-in server/DB handler at `/api/<name>` (`422` unless the caller sets `proven_total`) |
| `adamant_snapshot_create`| `/dump` (`bit 2`) | `COMMIT` (`8`) | Capture `O(1)` SHA-256 Merkle CoW snapshot (`0..7`) in RAM & NVMe |
| `adamant_snapshot_restore`| `/dump` (`bit 2`) | `COMMIT\|ADMIN` | Atomically roll back files, KV DB, and services to snapshot `<slot>` |
| `adamant_commit` | `/web\|/kv\|/srv\|/sys`| `COMMIT` (`8`) | Two-phase NVMe commit with 256-bit SHA-256 Merkle readback verification |
| `adamant_rollback` | `/web\|/kv\|/srv\|/sys`| `COMMIT` (`8`) | Revert staged mutations to live committed Merkle root |
| `adamant_configure` | `/sys` (`bit 7`) | `ADMIN` (`64`) | Configure CSP, cache policy, firewall or ACME HTTP-01. `rotate_token` is accepted from the root token only (`403` for any delegated seal) |
| `adamant_firewall_rule` | `/net` (`bit 4`) | `ADMIN` (`64`) | Update live IPv4 CIDR blocklist and SYN burst token bucket |
| `adamant_audit_logs` | `/sys` (`bit 7`) | `READ` (`1`) | Read hash-chained security audit ring |
| `adamant_system_power` | `/sys` (`bit 7`) | `UPGRADE` (`128`)| Flush NVMe CoW state and trigger instant ARM PSCI `reboot`/`shutdown` or signed A/B upgrade |
