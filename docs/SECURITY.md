# Adamant OS 1.0 — Formal Verification & Security Model

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

## 1. Zero-C / Zero-Rust Memory & Control-Flow Integrity

- **0 Bytes of Legacy Runtime**: `tools/pe_efi.py` audits the linked ELF64
  symbol table and allocated program headers on every build, rejecting any
  writable executable segment or C/Rust/Go runtime symbol.
- **Totality Proof Gate (`FLAG_TOTAL_PROVEN`)**: All 121 BAIFAI OS functions are
  compiled by the pinned self-hosted BAIFAI compiler (`toolchain/rebuilt.bf`,
  SHA-256 `4542965b...`) with `--cross-check`. Every function carries a checked
  termination and bounds certificate (`total_proven: true`, acyclic call graph,
  bounded `max_stack_bytes = 976` inside a guarded `252 KiB` kernel stack).
- **136 Kernel-Checked Lean 4 Equivalence Theorems**: `proof/prove.py` decodes
  the linked AArch64 machine words directly from `adamant.elf` / `adamant.bin`
  and proves in `leanprover/lean4:v4.37.1` (against `proof/Arm64.lean`) that
  every emitted AArch64 function—and the linked whole-program entry theorem
  `checked_program`—is semantically equivalent to its BAIFAI SSA specification.
- **Dual-Generation Boot Self-Reassembly**: Before serving a single packet,
  Adamant's verified `bf_emit` function re-encodes all `9,879` kernel machine
  words twice (`Gen1 -> Gen2`) and verifies 100% byte equality against the
  immutable reference text, halting with `'F'` on any single-bit discrepancy.

---

## 2. Native RFC 8446 TLS 1.3 Without OpenSSL

Adamant implements its entire TLS 1.3 server stack (`TCP :443`) natively in
verified BAIFAI primitives (`crypto/*.bfc`) and audited AArch64 assembly
(`hal/arm64/crypto_runtime.S`):

- **Cipher Suite & ALPN**: `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`) with RFC 7301 ALPN `"http/1.1"`
- **Key Exchange**: Ephemeral `X25519` (`0x001d`, RFC 7748 constant-time
  Montgomery ladder using `bf_fe_ct_select` and `bf_x25519_clamp_*`)
- **Authentication & Zero-Key-Export Let's Encrypt**: Native 4-limb CIOS Montgomery
  **NIST P-256 (`ecdsa_secp256r1_sha256`, `0x0403`)** (and `Ed25519` `0x0807`) with
  boot X.509v3 certificate synthesis, in-enclave Factotum PKCS#10 CSR signing
  (`sign_p256`), and SHA-256 Merkle-protected multi-certificate chain persistence
  (`adamant_tls_cert`) trusted by Apple iOS/macOS `SecTrust`, Chrome, Firefox, and OpenSSL
- **Boot Power-On Self-Test (POST)**: Every boot verifies RFC 6234
  `SHA-256("abc")`, RFC 8439 ChaCha20-Poly1305 seal/open + 1-bit ciphertext
  tamper rejection, and RFC 6979 Section A.2.5 NIST P-256 `[d_tv]G == (Qx_tv, Qy_tv)`
  before enabling network ingress.

---

## 3. Factotum Capability Seals, `rfork` Isolation, & SSRF Guard

1. **Bootstrap Hardware Identity**: On AWS EC2 Graviton, Adamant acquires its
   instance identity over link-local **IMDSv2** (`PUT /latest/api/token` +
   `GET /latest/meta-data/instance-id`, or `ADAMANT_TOKEN=` from `user-data`)
   and stores only a 128-bit double-hashed verifier (`ST_TOK_LO`, `ST_TOK_HI`).
2. **Attenuated Multi-Agent Capability Seals**: Rather than sharing a root
   credential across agents, an admin agent calls `adamant_factotum(op="mint_cap")`
   to mint scoped seals (`cap_<meta16hex>_<mac16hex>`):
   - Monotonically narrows `ns_mask` (`parent_ns & req_ns`) and `rights_mask`
     (`parent_rights & req_rights`).
   - Verified in constant time by `bf_cap_compute_mac` + `bf_cap_verify` using a
     128-bit hardware-seeded RAM master key (`ST_CAP_K0`, `ST_CAP_K1`). The tag
     is a 64-bit keyed mix (two xor-shift-multiply rounds): a fast structural
     guard, not a cryptographic MAC.
   - Unmounted trees return **`404` (`unnameable_in_agent_rfork_namespace`)**;
     missing operation rights return **`403`**.
   - **Instant `O(1)` Revocation**: `adamant_factotum(op="revoke_all")`
     increments `ST_CAP_EPOCH`, immediately invalidating all previously minted
     delegated capability seals (`401`).
   - **One gate for every control plane**: MCP tools and the `/_adamant/*` and
     `/_baifai/*` REST routes call `bf_agent_tool_decide`; `/_acp` checks the
     same namespace and rights bits. `instance_id`, the default root token, is
     shown only to the root token. Release `v1.0.1` and earlier lacked the REST
     check and the redaction, so a delegated seal with no rights could replace
     the root token. `tools/check_emulation.py` now tests these denials.
   - **Only the root token replaces the root token**: a delegated seal that sends
     `rotate_token` gets **`403`**, even with `ADMIN` on `/sys`, and no field of
     that request is applied.
3. **Private Key Handling**: `bf_ns_walk_decide` (`op_mode = 3`) and
   `bf_factotum_decide` (`factotum_op = 4`) unconditionally return **`403`** for
   API requests to export raw private key material. This covers the API only.
   The P-256 private key is written **unencrypted** to the volume header
   (`+0xA0..0xBF`) so that a CA certificate survives reboot. Anyone who can read
   the NVMe volume, an EBS snapshot, or an image of it can recover the key.
4. **Metadata Egress Policy (not yet wired in)**: `bf_cap_egress_allowed`
   denies `169.254.0.0/16`, `127.0.0.0/8`, and `0.0.0.0/8` to workers, and Lean
   proves that property, but the image never calls the function. Do not count it
   as a protection. Workers today are seven built-in integer handlers with no
   network access. `bf_rfork_namespace(..., sandbox_worker=1)` is called and
   strips `/net` and `/sys`. `tools/audit_reachability.py` lists every policy
   function that the image does not call.
5. **Stateful DDoS & CIDR Ingress Firewall**: `bf_fw_ingress_decide` and
   `bf_fw_bucket_refill` enforce SYN burst token-bucket rate limiting and live
   IPv4 CIDR blocklists at the ENA packet ingress boundary.
