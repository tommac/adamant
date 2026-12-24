# Adamant OS 1.1 — Zero-Shell AI Agent Protocol (`ACP` & `MCP`)

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

Adamant exposes **no SSH port, no PTY, and no shell**. Authorized AI agents
interact with any Adamant instance over Native TLS 1.3 (`https://<host>:443`)
through two complementary machine interfaces:

1. **Auto-Discovery**: `GET https://<host>/.well-known/adamant.json` (and `/llms.txt`)
2. **Binary Machine-to-Machine ACP (`POST https://<host>/_acp`)**: Fixed 64-byte
   binary state-vector & volume digest frames (`0` bytes of JSON/ASCII).
3. **23-Tool Namespace MCP Portal (`POST https://<host>/mcp`)**: Standard
   Streamable HTTP Model Context Protocol (`2025-03-26`) for zero-client-code
   agent onboarding.

Where only AI uses the machine, [`parley/`](../parley/README.md) offers the MCP
tools without a web server, over standard input and output. It is a program for
macOS so far, not a part of the bare-metal image; sections 1 and 2 are about the image.

Port 80 answers discovery and `adamant_about` only. Every other control request
there, and every request with an `Authorization` header, gets `403`
(`tls_required`). A request carries one credential, once: the owner token or a
seal `cap_<32 hex>_<32 hex>`. A request has at most 131,056 bytes, head included;
a longer one gets `413`. In JSON a file counts with its escapes.

---

## 1. Binary Agent Capsule Protocol (`POST /_acp`)

### 64-Byte Little-Endian Request Header (`ADMNTACP`)

| Offset | Type | Field | Description |
| :--- | :--- | :--- | :--- |
| `+0x00` | `u64` | `magic` | `0x504341544E4D4441` (`"ADMNTACP"`) |
| `+0x08` | `u32` | `opcode` | `1=STATE_VEC`, `2=KV_GET_BIN`, `3=KV_PUT_CAS_BIN`, `4=RCPU_EVAL_BIN`, `5=FACTOTUM_SIGN_BIN`, `6=COMMIT_MERKLE` |
| `+0x0C` | `u32` | `flags` | `bit 0`: auto-commit to NVMe (needs `COMMIT`); `bits [2:1]`: `cas_mode` (`0=any`, `1=if_ver_eq`, `2=if_absent`) |
| `+0x10` | `u64` | `cap_word` | The first 16 hex digits of a seal inside the frame, as a number, or `0` when the credential is in the `Authorization` header |
| `+0x18` | `u64` | `cap_ext` | The next 16 hex digits of that seal (serial and expiry), or `0` |
| `+0x20` | `u64` | `arg0` | `key_len` (opcode `3`) or `handler_op` (`1..7`, opcode `4`) |
| `+0x28` | `u64` | `arg1` | `expected_version` (opcode `3`) or `req_param` (opcode `4`) |
| `+0x30` | `u64` | `reserved0` | `0` |
| `+0x38` | `u64` | `payload_len` | Byte length (`0..16384`) immediately following the 64-byte header |
| after the payload | `16B` | `cap_tag` | The 32 hex digits behind the second `_`, as bytes, only if `cap_word` is not `0`. The length of the request has to be exact |

`STATE_VEC` (`1`) is public. The other opcodes need the tree and the right of the MCP tool they mirror: `/kv` `READ`
(`2`), `/kv` `WRITE` (`3`), `/srv` `EXEC` (`4`), `/factotum` `SIGN` (`5`), and `COMMIT` with every tree that has staged
changes (`6`). Opcode `5` signs `"ADAMANT-ATTEST-v1"`, a zero byte, the length as `u32` and the payload (at most 4096
bytes) with the attestation key; a verifier has to add that prefix.

### 64-Byte Little-Endian Response Header + Raw Binary Payload

| Offset | Type | Field | Description |
| :--- | :--- | :--- | :--- |
| `+0x00` | `u64` | `magic` | `0x504341544E4D4441` (`"ADMNTACP"`) |
| `+0x08` | `u32` | `status` | HTTP status: `200`, `400`, `401`, `403`, `404`, `409`, `413`, `429`, `503` (storage refused), `507` (commit failed) and others |
| `+0x0C` | `u32` | `result_len` | Trailing binary payload length (`48` for `STATE_VEC`, `64` for Ed25519 signature, or `val_len`) |
| `+0x10` | `u64` | `exec_state` | Live 64-bit BAIFAI executive register (`x21`) |
| `+0x18` | `u64` | `result_u64` | Tuple CAS version, capsule return register, committed generation, or audit chain head |
| `+0x20` | `32B` | `merkle_root` | SHA-256 digest of the live volume |

---

## 2. 23-Tool Namespace MCP Portal (`POST /mcp`)

`tools/list` answers with the tools that the caller's credential can use: all 23 for the owner, the ones below that fit
for a seal, the public ones for nobody. A tool that is missing from the list is still refused when it is called.

| Tool | Required `rfork` Namespace | Required Right | Purpose |
| :--- | :--- | :--- | :--- |
| `adamant_about` | Public, also on port 80 | — | Documentation by topic |
| `adamant_status` | Public | — | MMU, TLS, storage state (`durable`, `storage`, `storage_reason`), volume digest and health. `service_handlers` lists the `module_sha256` of every handler |
| `adamant_ns_walk` | The tree of the path; in `/dump/<0..7>/web` and `/kv` also `/web` or `/kv` | `READ` (`1`), for `"op": "write"` also `WRITE` | Walk `/web/*`, `/kv/*`, `/dump/<0..7>/*` (snapshots), `/factotum/pub`, `/net`, `/srv`, `/plumb`, `/sys` |
| `adamant_factotum` | `/factotum` (`bit 3`) | `pubkeys`: `READ`; `sign`, `sign_p256`: `SIGN` (`256`); `mint_cap`: `ADMIN` (`64`); `revoke_all`: owner only | Public keys, attestation signatures (prefixed as above), certificate requests for the machine's own TLS key, seals (`ns_mask`, `rights`, `ttl_s`; any other limit is refused as `unknown_argument`), revocation of all seals |
| `adamant_tls_cert` | `/factotum` (`bit 3`) | `WRITE\|ADMIN` (`66`) | Install a certificate chain for the machine's P-256 key |
| `adamant_rcpu_eval` | `/srv` (`bit 5`), with a key also `/kv` | `EXEC` (`4`), with a key also `READ`, and `WRITE` if the handler stores its result | Run a built-in handler once at EL0 with an instruction limit |
| `adamant_plumb` | `/plumb` (`bit 6`), and `/kv` if the service uses a key | `WRITE` (`2`), and the rights on `/kv` the service would use | Send an event to a service deployed with `plumb` |
| `adamant_list_files` | `/web` (`bit 0`) | `READ` (`1`) | List committed web assets, sizes and FNV-64 ETags |
| `adamant_get_file` | `/web` (`bit 0`) | `READ` (`1`) | Read a text asset from the `live` or `staged` volume. A binary one answers `415`: fetch it with `GET` |
| `adamant_put_file` | `/web` (`bit 0`) | `WRITE` (`2`) | Stage a web asset |
| `adamant_delete_file` | `/web` (`bit 0`) | `WRITE` (`2`) | Stage the removal of a web asset |
| `adamant_kv_get` | `/kv` (`bit 1`) | `READ` (`1`) | Read a record and its 32-bit version |
| `adamant_kv_put` | `/kv` (`bit 1`) | `WRITE` (`2`) | Write or Compare-And-Swap (`409` on version mismatch) |
| `adamant_kv_scan` | `/kv` (`bit 1`) | `READ` (`1`) | List records by prefix |
| `adamant_service_deploy`| `/srv` (`bit 5`) | `EXEC` (`4`); `public`: `ADMIN`; `plumb`: `EXEC` on `/plumb`; `kv_read`, `kv_write`: `READ`, `WRITE` on `/kv` | Mount a built-in handler at `/api/<name>`. `module_sha256` has to be the digest of its code |
| `adamant_snapshot_create`| `/dump` (`bit 2`) and every tree with staged changes | `COMMIT` (`8`) | Commit, and keep the state in one of 8 slots |
| `adamant_snapshot_restore`| `/web`, `/kv`, `/dump`, `/srv`, and `/sys` if it has staged changes | `COMMIT\|ADMIN` (`72`) | Return files, records and services to slot `<slot>` |
| `adamant_commit` | Every tree with staged changes | `COMMIT` (`8`) | Write, flush, read back. `durable` says whether it is on the disk |
| `adamant_rollback` | Every tree with staged changes | `COMMIT` (`8`) | Discard what is staged |
| `adamant_configure` | `/sys` (`bit 7`), for the firewall also `/net` | `ADMIN` (`64`); `rotate_token`: owner only | CSP, cache policy, firewall, ACME HTTP-01, or a new owner token |
| `adamant_firewall_rule` | `/net` (`bit 4`) | `ADMIN` (`64`) | IPv4 CIDR block and SYN burst limit |
| `adamant_audit_logs` | `/sys` (`bit 7`) | `READ` (`1`) | Read the hash-chained audit ring |
| `adamant_system_power` | `/sys` (`bit 7`) | `UPGRADE` (`128`)| Commit, then `reboot` or `shutdown`. With `"commit": false` it discards what is uncommitted, which needs the rights of `adamant_rollback`. `ab_upgrade` answers `501`: the machine cannot verify an image |

`"commit": true` on any tool is the same act as `adamant_commit`. The caller also needs `COMMIT` and every tree that has
staged changes, whoever staged them, and without them the call is refused with `403` or `404` before anything is staged.
A commit that the disk does not confirm answers `507`, or `503` if the volume was refused at boot. After a `507` the new state
may still be on the disk: commit again, or restart, before you rely on either.

`staged_dirty` in the status is also `true` while a record that a service stored is uncommitted. Such records block nobody: they
go to the disk with the next commit, whoever makes it.

Refusals are whole: a call that is refused changes nothing.

- `adamant_configure` and REST `/config` answer `422` when one member cannot be used: a `rotate_token` that is not
  20 to 95 printable ASCII characters without spaces, that has the form of a seal or of a bootstrap token (43 base64url
  characters), or that `rotate_token_confirm` does not repeat; only one of `acme_token` and `acme_key_auth`; or
  `disk_enc`, which no longer exists.
- `adamant_service_deploy` answers `400` to `proven_total`, `bf2_valid`, `sig_valid` and `forbidden_effect`: a caller's
  statement about code is no evidence. A flag is `true` or `false`, nothing else.
- `adamant_firewall_rule` answers `422` unless `deny_ipv4`, `deny_mask` and `syn_burst_cap` are plain integers
  (`203.0.113.9` is `3405803785`), the mask is `0` or a contiguous prefix of `/8` or longer, a new address has a
  mask, and the burst cap is `16..65535`.
- `firewall_enabled: false` lifts only the limit on new connections. An address that is blocked stays blocked, and
  ports other than 80 and 443 stay closed. To unblock it, send `deny_ipv4` and `deny_mask` as `0`.
- `adamant_tls_cert` answers `422` when the first certificate is not for the key this server signs with.
