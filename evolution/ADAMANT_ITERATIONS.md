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

## Token Accounting & Hardware vs. Emulation Separation (Iteration 6)

- **Visible Source Tokens (`o200k_base`, full-file snapshots; provider prompt/reasoning totals unavailable locally):**
  - Pure BAIFAI OS `.bfc` modules (`19` files, `115` functions): `19,306` tokens (`+ 4,029` `tests/adamant_tests.bfc` tokens = `23,335` `.bfc` tokens).
  - Audited AArch64 HAL (`hal/arm64/*`): `206,811` tokens (`64,607` in `crypto_runtime.S` including 4-limb CIOS NIST P-256).
  - Tooling & Unicorn harness: `6,933` (`tools/adamantctl.py`) and `21,588` (`tools/check_emulation.py`) tokens.
- **Emulation vs. Physical Silicon Evidence:**
  - **Unicorn ARM64 Emulation (`tools/check_emulation.py`):** `0` BAIFAI or HAL defects; `1` harness instruction-budget adjustment (`120M -> 300M` for triple 49 KiB SHA-256 Merkle snapshot verification) -> all `9/9` stages passed including OpenSSL + Apple LibreSSL P-256 verification, ALPN `"http/1.1"`, and strict `CERT_REQUIRED` CA chain persistence across cold NVMe reboot.
  - **Physical AWS EC2 Graviton (`t4g.nano`, bare-metal ARM64 UEFI):** Provisioned a production 4-certificate Let's Encrypt ECDSA-P256 chain (`3,408` bytes) via Factotum in-enclave PKCS#10 CSR signing (`private_key_exported: false`), verified strict macOS system-CA `/usr/bin/curl` (no `-k`) and Python `CERT_REQUIRED` TLS 1.3, and persisted across a `3.18 s` live ARM PSCI (`HVC #0`) hardware reboot.
