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
