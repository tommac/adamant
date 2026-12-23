# Adamant OS — BAIFAI Language Evolution Log

All language proposals recorded during the development of **Adamant OS 1.0** are
stored as **unsigned proposals** in [`feedback.json`](feedback.json)
(and emitted at build time to `target/adamant/draft.json`), strictly separated
from the pinned signed BAIFAI compiler population (`toolchain/rebuilt.bf`,
SHA-256 `4542965b0d9f24e64b836ee3ffa89f052a994f8381b8c882ae52fd8ca6906fe0`).

| Iteration | Proposal ID | Summary | Build Evidence Status |
| :---: | :--- | :--- | :--- |
| 1 | `BFC-BRANCH-BOOL-001` | Explicit `(b2i <bool>) -> i64` primitive in `.bfc` compact syntax | Unsigned proposal (retained failure in `target/attempts/attempt-1/`) |
| 2 | `BFC-DBM-JOIN-002` | Abstract DBM zone join-coalescing for wide pure `sel` routers in `build-total` | Unsigned proposal (`113/113` proven via factored sub-routers; retained failure in `target/attempts/attempt-2/`) |
| 3 | `BFC-HEX-LETDO-003` | Native `0x...`/`0b...` literals and implicit `do` in multi-expression `let` | Unsigned proposal (`8/8` test suites passing; retained failure in `target/attempts/attempt-3-tests/`) |
| 4 | `BFC-STRUCT-CAP-004` | Zero-cost compile-time `bitstruct` bitfield declarations for capability & PTE words | Unsigned proposal (`113/113` proven, `128` Lean 4 theorems verified) |
| 5 | `BFC-HAL-STACK-ABI-005` | Generated 8-byte-aligned AArch64 HAL stack-frame `.equ` & string-length `.inc` manifest | Unsigned proposal (`9/9` Unicorn stages + live AWS Graviton `t4g.nano` qualified) |
| 6 | `BFC-P256-MONT-006` | Pure `umulh` + `uaddc`/`usubb` 64-bit carry-chain primitives for `.bfc` 4-limb Montgomery P-256 | Unsigned proposal (`115/115` proven, `130` Lean 4 theorems, `9/9` Unicorn + live Graviton Let's Encrypt ECDSA-P256 TLS 1.3 verified) |
| 7 | `BFC-MCP-SLICE-REDACT-007` | Native `Arm64.lean` `&bytes` string-slice `case_bytes` dispatch and witness-gated `Redacted<T>` fields | Unsigned proposal (`117/117` proven, `132` Lean 4 theorems, `8,229` `W^X` PTEs; `1` retained `E_COMPACT_SYNTAX` delimiter retry in `adamant_tests.bfc`; live open MCP verified on `adamant.baifai.dev`) |
| 8 | `BFC-TCP-WINDOW-PURE-HAL-008` | Totality-proven ACK-paced TCP/TLS 1.3 send-window state machine (`tcp_tx_window_step`) and inline `Arm64` MMIO/sysreg capsules to eliminate remaining `.S` loops and external Nginx proxies on multi-MiB bundles | Unsigned proposal (`146` pure-kernel Lean 4 theorems = `132` `Arm64Verified` + `14` `OSInvariants`, `verify_adamant_paper.py` cross-checking `10` decoded AArch64 procedures; `3` retained Lean 4 proof-tactic iterations eliminating `bv_decide` native axioms) |

## Token Accounting & Hardware vs. Emulation Separation (Iterations 6 & 7)

- **Visible Source Tokens (`o200k_base`, full-file snapshots; provider prompt/reasoning totals unavailable locally):**
  - Iteration 7 pure BAIFAI OS `.bfc` modules (`19` files, `117` functions): `19,747` tokens (`+ 4,323` `tests/adamant_tests.bfc` tokens = `24,070` `.bfc` tokens; retained Attempt 1 `E_COMPACT_SYNTAX` test file at `24,071` tokens). Audited AArch64 HAL (`hal/arm64/*`): `211,427` tokens. Tooling & Unicorn harness: `7,009` (`tools/adamantctl.py`) and `22,261` (`tools/check_emulation.py`) tokens.
  - Iteration 6 pure BAIFAI OS `.bfc` modules (`19` files, `115` functions): `19,306` tokens (`+ 4,029` `tests/adamant_tests.bfc` tokens = `23,335` `.bfc` tokens).
  - Audited AArch64 HAL (`hal/arm64/*`): `206,811` tokens (`64,607` in `crypto_runtime.S` including 4-limb CIOS NIST P-256).
  - Tooling & Unicorn harness: `6,933` (`tools/adamantctl.py`) and `21,588` (`tools/check_emulation.py`) tokens.
- **Emulation vs. Physical Silicon Evidence:**
  - **Unicorn ARM64 Emulation (`tools/check_emulation.py`):** `0` BAIFAI or HAL defects (`8,229` `W^X` 4 KiB pages verified in Iteration 7); `1` earlier harness instruction-budget adjustment (`120M -> 300M` for triple 49 KiB SHA-256 Merkle snapshot verification) -> all `9/9` stages passed including unauthenticated `tools/list`, `adamant_about(topic="aws")`, `resources/read`, `adamant_status` `instance_id` redaction, OpenSSL + Apple LibreSSL P-256 verification, ALPN `"http/1.1"`, and strict `CERT_REQUIRED` CA chain persistence across cold NVMe reboot.
  - **Physical AWS EC2 Graviton (`t4g.nano`, bare-metal ARM64 UEFI, `ami-04051613ea5eed0bc`):** Provisioned a production 4-certificate Let's Encrypt ECDSA-P256 chain (`3,415` bytes) via Factotum in-enclave PKCS#10 CSR signing (`private_key_exported: false`), rotated root admin credentials to a 256-bit secret, verified strict system-CA TLS 1.3 unauthenticated open MCP (`adamant_about`, redacted `adamant_status`, and 5 `adamant://*` resources) at `https://adamant.baifai.dev/mcp`, and previously verified `2.65 s`–`3.18 s` live ARM PSCI (`HVC #0`) hardware reboot persistence.
