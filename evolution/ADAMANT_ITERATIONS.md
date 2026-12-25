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
| 9 | `BFC-RODATA-SLICE-INDEX-009` | Immutable `.rodata` table declarations, total bounded `for_range(0..N, init)` loops, and bounds-checked `&bytes` slice indexing in `Arm64.lean` so HTTP header/range parsers and 133-doc MCP posting search compile 100% from `.bfc` without manual HAL stack offsets | Unsigned proposal (`121/121` proven BAIFAI functions, `153` pure-kernel Lean 4 theorems = `136` `Arm64Verified` + `17` `OSInvariants`; `1` retained `clang` AArch64 immediate-offset retry + `1` retained Unicorn `W^X` stack-slot overlap in `target/attempts/attempt-9-tls-stack-slot/`; live Zero-Nginx `https://baifai.dev` & `https://www.baifai.dev` verified on Graviton `t4g.nano`) |
| 10 | `BFC-ROUTE-AUTHZ-010` | Linear `Authorized<Action>` witnesses so a privileged route cannot compile without its capability decision | Unsigned proposal (retained defect: REST routes skipped `agent_tool_decide`, reproduced in Unicorn on the pre-fix image, denied after the fix; `121/121` functions, `153` Lean 4 theorems, `9/9` Unicorn stages. Later confirmed on Graviton `t4g.nano`: `41,005` PTEs, 2.71 s reboot, delegated-seal denials passed; token totals not measured) |
| 11 | `BFC-UNUSED-PROOF-011` | Link error when a required policy function is unreachable, and a manifest list of proven functions the image never calls | Unsigned proposal (observed: `12` of `121` functions unreachable, including `cap_egress_allowed`. Retained failure: the first reboot script accepted replies sent before the reset, so its ten reboot results are invalid, see `cloud/aws/measurements_attempt1.json`; token totals not measured) |
| 12 | `BFC-LAYOUT-012` | A `layout` declaration that gives BAIFAI, the assembler and the tools the same field offsets | Unsigned proposal. Observed: the volume layout existed three times and one wrong halfword wrote the magic `ADMNCTOW` (M-20). `tests/test_cow_format.py` compares two of the three |
| 12 | `BFC-FLAGS-013` | Named bits for bitmap arguments, with the same names as assembler equates | Unsigned proposal. Observed: `tls13_hello_decide` takes 14 facts as one number, and nothing checks that the masks in the policy, its tests and `tls13.S` agree |
| 12 | `BFC-CLOBBERS-014` | The registers each compiled function overwrites, checked at every `invoke` | Unsigned proposal. Observed: an index in `x1` was lost across `invoke imds_body_char_ok` and the metadata token was stored as zeros |
| 12 | `BFC-CONST-TABLE-015` | Constant tables with literal keys | Unsigned proposal. Observed: the authorization table is 53 nested `sel`; a duplicate or missing operation is not an error |
| 12 | `BFC-CHECK-CERT-016` | Certificates bound to source and code, and a checker that shares no code with the compiler | Unsigned proposal. Observed: checking the evidence needed a second front end (`proof/bfc.py`), because a stale or exchanged certificate looks well formed |
| 13 | `BFC-NATIVE-BYTES-019` | Byte strings, lists and sums in the ARM64 backend, one arena per request | Unsigned proposal. Observed: Parley is all BAIFAI, but only hosted; on the image the same protocol stays assembly |
| 13 | `BFC-FS-MODE-020` | An effect that creates a private directory | Unsigned proposal. Observed: Parley starts `/bin/mkdir -m 700` once per new machine |
| 13 | `BFC-HOST-ARENA-021` | The stock host collects between requests in proportion to live data | Unsigned proposal. Observed: 0.32 to 0.75 GB resident for a machine with 1.1 MB on disk |
| 13 | `BFC-DEC-STATIC-022` | Report a measure that is passed on unchanged at compile time | Unsigned proposal. Observed: a loop between two functions built without a warning and stopped every new machine at run time |
| 14 | `BFC-RELEASE-RECORD-023` | A release record in the manifest, given to modules as constants and to the assembler as an include file | Unsigned proposal. Observed: the console banner still said 1.0 when every other text of the image said 1.1; the test runs already started were thrown away |
| 14 | `BFC-REPLY-SHAPE-024` | Declare what a tool may answer, check it at compile time and export it as JSON Schema | Unsigned proposal. Observed: the check of a live machine failed on a healthy one; 29 tests had asked a model instead of the image |
| 15 | `BFC-OPT-WORD-025` | An optional machine word, so that 'not stated' cannot be read as zero | Unsigned proposal. Observed: a device window without a stated length stopped the boot, because one of three parts read the length 0 as wrong instead of unknown; 271 security tests had passed. BAIFAI source of the network policy 8,881 to 8,979 visible tokens (`o200k_base`), four assembly files 60,338 to 61,021; provider totals not measured |
| 16 | `BFC-SHA256-BLOCK-026` | Two proven SHA-256 operations that use the processor's instructions where it has them | Unsigned proposal. Observed: with the 2.8 MB site of baifai.dev the emulated CPU needs 3.20 to 3.25 billion instructions to start, against 0.30 to 0.35 billion with the default pages, most of it scalar hashing in assembly. No BAIFAI or assembly source changed; 14 test and tool files grew from 131,608 to 133,670 visible tokens (`o200k_base`); provider totals not measured |
| 17 | `BFC-DURABLE-FIELD-027` | State fields declared `durable` or `volatile`, with the volume writer and loader made from the same declaration | Unsigned proposal. Observed: two firewall settings were answered as `durable` and were gone after a restart; 278 security tests had passed. BAIFAI source of the two changed policy modules 14,157 to 14,252 visible tokens (`o200k_base`), of the three changed port modules 41,673 to 41,949, five assembly files 171,891 to 172,806; provider totals not measured |
| 18 | `BFC-OWED-EFFECT-028` | An effect that names what must be undone, and a compile error for each path that forgets it | Unsigned proposal |
| 21 | `BFC-TWIN-FUNCTION-031` | Two versions of one function that the build runs against each other | Unsigned proposal. Observed: the assembly copy of the documentation search gave question words a weight that the original does not, and no check asked a full question. No BAIFAI source changed; token totals not measured |

## Iteration 18: a certificate before the address moves

`acme-issue --dns-hook` proves control of the names through TXT records, so a new machine has its certificate before visitors reach it. The
images do not change. `tools/acme_dns_cloudflare.py` is the hook for zones at Cloudflare.

- **Three faults were put in on purpose** (record not removed, wrong value, failure of the hook ignored). The new test found each of them.
- **A scripted edit of the test file removed two helper functions** that stood behind the replaced test. Three tests failed at once with a
  `NameError`, and the helpers were put back.
- The site image also got display titles for its two documentation tools (from `main`) and the link preview picture, so it has a new digest.
- **A complete native run failed one test of 291 on a computer with a load of 500 to 700.** `test_m02_a_slow_request_ends` lets the machine's
  clock run 100 times too fast, so a host that stood still for 0.1 seconds looked like a silent client. A pause put in on purpose gave the same
  failure; the message of the original run was not kept. Repeating the time-dependent tests under load showed a second one,
  `test_fuzz_segments_of_a_live_connection`, which stopped waiting after 50 machine seconds. Every slot was free at most 15 seconds later.
  Both tests now tell a paused host from a kernel that does not act, and still fail when the kernel does not.
- **For an hour that run was reported as passed,** because its report file existed. The file said `"verified": false`.

## Iteration 17: the review status, checked against the review

Every row of [`docs/REVIEW_STATUS.md`](../docs/REVIEW_STATUS.md) was compared with what the review asks for. Nine gaps were closed (R-13 to
R-21). All evidence is from the build and from emulation; the image of this iteration has not run on hardware.

- **Visible source tokens (`o200k_base`):** 14,157 to 14,252 in the two changed policy modules, 41,673 to 41,949 in the three changed modules of the
  browser port, 171,891 to 172,806 in five assembly files.
- **Provider totals:** not measured.

Attempts that failed:

- **278 tests passed while a setting that was answered as `durable` was lost at the next restart.** The tests asked whether a commit
  reaches the disk, not whether everything the interface changes is part of a commit. With the fix taken out again, the new test fails.
- **The first certificate test passed for the wrong reason.** Its test CA left out the key identifiers, so Python refused every
  certificate, good or bad. The test now names the reason it expects.
- **The browser port failed two of the new tests.** One read a register the port did not show, and one looked for refusals in the list
  of changes, where the port does not keep them. The port itself was right.

## Iteration 16: an image that carries a site

The image of v1.1.0 with the pages of baifai.dev in place of the default ones. No BAIFAI, assembly or tool that makes the image changed, and the
default image keeps its digest (`8d35a98e...` on `759189f`, `aa7423a5...` on `53692ce`). All evidence is from emulation, on a software CPU and in a virtual machine on one Mac.

Attempts that failed:

- **59 of the 228 security tests that ran failed on a healthy image.** They were written for the default pages: 48 asked the public MCP server for
  a status that a site image serves elsewhere.
- **The site check stopped a healthy machine twice** on the software CPU, first in the boot and then in the claim, because its limits came
  from the default image.
- **A shortcut for large hashes in the simulator ended with a `NameError`** on the software CPU only. The task still ended with status 0,
  because the last command of the pipe did.
- **`test_h06_the_client_says_nothing_to_another_machine` failed now and then,** with the default image too. It read the recorded traffic
  before the bridge was done with it.
- **Two tests failed by chance on a correct image.** One wrote 0xFF over a byte of a record's time, which changes nothing in 1 of 256 runs.
  The other allowed at most 4 of 143 neighbouring sequence numbers to be close, which random numbers exceed in 0.6% of the runs.
- **Two rounds of the suites do not count:** files of the tests changed while they ran, and one test was stopped by hand.

## Iteration 13: Parley, an MCP server without a web server

[`parley/`](../parley/README.md) serves MCP over standard input and output. `wasm/http.bfc` was split for it: `json.bfc` and `tools.bfc` now
hold what both builds use, and the browser build's own texts are in `tab.bfc`. The kernel modules and the ARM64 image are unchanged.
Everything here ran on macOS on an Apple computer as a hosted program, not on the image.

- **Visible source tokens (`o200k_base`):** 11,906 for the server (`parley.bfc`, `main.bfc`) and 10,414 for its tests, all BAIFAI. It reuses 18,628
  in `json.bfc` and `tools.bfc`.
- **Provider totals:** not known here.
- **Compiler:** guest compiler `e1ecab69...`, cross-checked with the native host; not the compiler `4542965b...` pinned for the image, which does not
  know the effect `fs.write`.

Attempts that failed:

- **The first complete version refused the first record of every new machine** with `quota_exceeded`. Only a commit reserves the versions
  that records get, and a new machine had none. The first manual run had stored a file first, so it did not show. The first commit is now part
  of the first start.
- **The fix for that did not run at all.** See `BFC-DEC-STATIC-022`.
- **A rollback kept uncommitted records visible** in the process that had written them. The kernel's rule drops staged files; records are
  live at once. Parley now loads the committed state again.
- **A revoked seal still worked in a process with staged changes,** because such a process keeps its state until it commits. It now takes
  over the seal epoch before every call.
- **A file with a control character came back changed** as a resource. It is now sent as base64.
- **The first version hashed its own program at every start,** which took half a second. Volumes written by Parley name no image digest.

## Iteration 12: the security review

Fixes for the 54 open findings of the review of `7ac7ecf`. Status per finding: [`docs/REVIEW_STATUS.md`](../docs/REVIEW_STATUS.md).
All evidence is from the build and from emulation. Nothing of this iteration has run on physical hardware.

- **Visible source tokens (`o200k_base`):** 37,378 in the 19 `.bfc` modules (20,840 at `7ac7ecf`) and 323,435 in 17 assembly files
  (234,238 in 9). BAIFAI is 10.4% of both, before 8.2%.
- **Provider totals,** as reported when each part ended: storage 203,847; network 203,649; crypto 299,992; services 362,646;
  tooling 257,890; browser port 144,279; second pass over the fixes 207,853. The total of the integration work is not known here. These are not comparable with the visible source tokens.

Attempts that failed, kept because each looked like success for a while:

- **A Unicorn run was thrown away.** The tree was rebuilt while the suite ran in it: 198 tests failed within half a second for lack of an
  image. Long runs now use a frozen copy.
- **Ten storage tests failed on Unicorn** because a merge had brought back the simulator's old limit of 50 million instructions per call.
  The kernel was right. The same limit stopped the boot when the image began to hash itself.
- **An image that assembled without a warning did not boot.** Two end labels had stayed behind when tables left the executable section
  (see `BFC-RODATA-SLICE-INDEX-009`).
- **A fake machine accepted any owner token.** 16 client tests passed while every claim against the real kernel would have failed. The fake
  now applies the kernel's rule, and `tests/security/test_client.py` runs the real client against the real image.
- **`adamantctl` ended with status 0 after a refusal,** and `site-sync` committed a site although a file had been refused. Found by that
  end-to-end test.
- **The simulator's client took repeated TCP segments twice.** On a busy host this looked like a defect in the kernel's encryption.
- **260 tests passed on an image with five real defects.** A separate pass that did not start from the tests found them in 19 minutes (R-1 to R-5 in
  the review status). Three broke the fix for H-09. The matrix had tested every operation alone, but not what one operation does to the
  list that the next one is judged by.
- **The first design for R-4 was dropped.** It skipped the generation of a failed commit, but only in memory, so a restart brought the
  number back. The floor now names the volume.
- **A restart of the computer deleted the working copies.** They were rebuilt from logs and are now backed up outside the temporary folder.

## Token Accounting & Hardware vs. Emulation Separation (Iterations 6–9)

- **Visible Source Tokens (`o200k_base`, full-file snapshots; provider prompt/reasoning totals unavailable locally):**
  - Iteration 9 pure BAIFAI OS `.bfc` modules (`19` files, `121` functions): `20,814` tokens (`+ 4,959` `tests/adamant_tests.bfc` tokens = `25,773` `.bfc` tokens). Audited AArch64 HAL (`hal/arm64/*`, `160 MiB` workspace, ACK-paced multi-MiB TCP/TLS 1.3 streaming, RFC 9110 `Range:`, `baifai-docs` 133-doc MCP engine): `233,315` tokens (`1` retained `clang` AArch64 12-bit immediate-range failure on `stp [sp, #720]`/`add #0x1100` + `1` retained Unicorn `W^X` stack-slot collision in `target/attempts/attempt-9-tls-stack-slot/`). Tooling & verification harnesses: `7,244` (`tools/adamantctl.py`), `23,392` (`tools/check_emulation.py`), and `5,035` (`tools/check_baifai_site_emulation.py`) tokens.
  - Iteration 7 pure BAIFAI OS `.bfc` modules (`19` files, `117` functions): `19,747` tokens (`+ 4,323` `tests/adamant_tests.bfc` tokens = `24,070` `.bfc` tokens; retained Attempt 1 `E_COMPACT_SYNTAX` test file at `24,071` tokens). Audited AArch64 HAL (`hal/arm64/*`): `211,427` tokens. Tooling & Unicorn harness: `7,009` (`tools/adamantctl.py`) and `22,261` (`tools/check_emulation.py`) tokens.
  - Iteration 6 pure BAIFAI OS `.bfc` modules (`19` files, `115` functions): `19,306` tokens (`+ 4,029` `tests/adamant_tests.bfc` tokens = `23,335` `.bfc` tokens).
  - Audited AArch64 HAL (`hal/arm64/*`): `206,811` tokens (`64,607` in `crypto_runtime.S` including 4-limb CIOS NIST P-256).
  - Tooling & Unicorn harness: `6,933` (`tools/adamantctl.py`) and `21,588` (`tools/check_emulation.py`) tokens.
- **Emulation vs. Physical Silicon Evidence:**
  - **Unicorn ARM64 Emulation (`tools/check_emulation.py`):** `0` BAIFAI or HAL defects (`8,229` `W^X` 4 KiB pages verified in Iteration 7); `1` earlier harness instruction-budget adjustment (`120M -> 300M` for triple 49 KiB SHA-256 Merkle snapshot verification) -> all `9/9` stages passed including unauthenticated `tools/list`, `adamant_about(topic="aws")`, `resources/read`, `adamant_status` `instance_id` redaction, OpenSSL + Apple LibreSSL P-256 verification, ALPN `"http/1.1"`, and strict `CERT_REQUIRED` CA chain persistence across cold NVMe reboot.
  - **Physical AWS EC2 Graviton (`t4g.nano`, bare-metal ARM64 UEFI, `ami-04051613ea5eed0bc` & `ami-0905fe5f5f29aca8d`):** Provisioned production 4-certificate Let's Encrypt ECDSA-P256 chains via Factotum in-enclave PKCS#10 CSR signing (`private_key_exported: false`), including a multi-SAN (`baifai.dev` + `www.baifai.dev`, `3,417` bytes) chain on dedicated Elastic IP `44.196.68.43` (`41,880` verified `W^X` PTEs, `0` Nginx, `0` Linux, `0` C/Rust/Go, `0` SSH port 22), serving all `74/74` `baifai.dev` SHA-256-verified assets (up to `1,669,715` B `/prover/reader/index.html`) and all `133` `baifai-docs` `/mcp` sections under strict system-CA TLS 1.3 (`Phase 1` complete; `Phase 2` tracks absorbing remaining audited `.S` HAL loops into BAIFAI synthesis via `BFC-RODATA-SLICE-INDEX-009`).
