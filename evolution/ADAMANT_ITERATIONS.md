# Adamant OS — BAIFAI Language Evolution Log

All language proposals recorded during the development of **Adamant OS 1.0** are
stored as **unsigned proposals** in [`feedback.json`](feedback.json)
(and emitted at build time to `target/adamant/draft.json`), strictly separated
from the pinned BAIFAI compiler (`toolchain/rebuilt.bf`, whose SHA-256 is in
`toolchain/lock.json`).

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
| 13 | `BFC-HOST-ARENA-021` | The stock host collects between requests in proportion to live data | Unsigned proposal. Observed: 0.32 to 0.75 GB resident for a machine with 1.1 MB on disk. With BAIFAI's own runtime 0.06 to 0.26 GB; the acceptance test asks for less than 0.15 |
| 13 | `BFC-DEC-STATIC-022` | Report a measure that is passed on unchanged at compile time | Unsigned proposal. Observed: a loop between two functions built without a warning and stopped every new machine at run time |
| 14 | `BFC-RELEASE-RECORD-023` | A release record in the manifest, given to modules as constants and to the assembler as an include file | Unsigned proposal. Observed: the console banner still said 1.0 when every other text of the image said 1.1; the test runs already started were thrown away |
| 14 | `BFC-REPLY-SHAPE-024` | Declare what a tool may answer, check it at compile time and export it as JSON Schema | Unsigned proposal. Observed: the check of a live machine failed on a healthy one; 29 tests had asked a model instead of the image |
| 15 | `BFC-OPT-WORD-025` | An optional machine word, so that 'not stated' cannot be read as zero | Unsigned proposal. Observed: a device window without a stated length stopped the boot, because one of three parts read the length 0 as wrong instead of unknown; 271 security tests had passed. BAIFAI source of the network policy 8,881 to 8,979 visible tokens (`o200k_base`), four assembly files 60,338 to 61,021; provider totals not measured |
| 17 | `BFC-DURABLE-FIELD-027` | State fields declared `durable` or `volatile`, with the volume writer and loader made from the same declaration | Unsigned proposal. Observed: two firewall settings were answered as `durable` and were gone after a restart; 278 security tests had passed. BAIFAI source of the two changed policy modules 14,157 to 14,252 visible tokens (`o200k_base`), of the three changed port modules 41,673 to 41,949, five assembly files 171,891 to 172,806; provider totals not measured |
| 19 | `BFC-CLOSED-DECODE-029` | A decoder for a record type accepts the members of the type and no others | Unsigned proposal. Observed: `mint_cap` dropped an unknown `prefix` and made a seal for the whole tree. Version 1.1.1 refuses it (R-22). Two test repairs from the site branch came along: one wrote 0xFF over a byte that is 0xFF once in 256 runs, and one allowed random sequence numbers to lie close together less often than they do (0.6% of the runs). Retained failures: one build without the removed text `str_err_ns_404`, two with an extra `)`; token totals not measured |
| 20 | `BFC-OWNED-STATE-030` | State whose items have an owner, so that touching the item of another principal needs a proof of the right | Unsigned proposal. Observed: every operation asked the authorization table, and still a commit published the unfinished work of others, because the table knows trees and rights, not whose a change is. Version 1.2.0 gives every draft an author (R-25 to R-27). Retained failures are listed below |
| 22 | `BFC-REPLY-ORDER-032` | An answer leaves the process before a later request changes the disk, in every flush mode | Unsigned proposal. Observed: with `BAIFAI_FS_FLUSH=os` a killed process had two commits on the disk that nobody had been told about; all 8 crash groups of Parley failed. With the full flush all 150 faults pass. Changed in BAIFAI `e6d6356`, on its `main`; the pinned 2.0.0 doesn't have it. The acceptance test passes with it |
| 22 | `BFC-NATIVE-TARGETS-033` | A target argument for BAIFAI's backend and runtime, first Linux on ARM64 | Unsigned proposal. Observed: without the C backend Parley can be built for macOS on ARM64 only |
| 23 | `BFC-PROVER-ABI-034` | Prove register preservation, stack alignment and stack depth in Lean instead of checking them in Python | Unsigned proposal. Observed while defining the machine model for the paper |
| 25 | `BFC-GATE-CASES-036` | Prove a promise by the path that the body takes, and treat `sel` like `if` | Unsigned proposal. Observed: seven of nine rules written with nested `sel` were not proven |
| 25 | `BFC-GATE-BITS-037` | A decision procedure for `band`, `bor`, `bxor` and constant shifts, bit by bit | Unsigned proposal. Observed: the gate does not follow that a right absent in one set is absent in a set inside it |
| 25 | `BFC-BRACKETS-038` | Every surplus or missing bracket in one answer, with the repair | Unsigned proposal. Observed: 22 declarations with one bracket too many in iteration 25, 31 in iteration 26 |
| 26 | `BFC-PROOF-REACH-039` | A proof counts only the values it depends on, and a proof that gives up says so with the limit | Unsigned proposal. Observed: two new fields in the machine's state made the proof of an unchanged function fail that uses neither |
| 27 | `BFC-CONST-CALLS-040` | A call whose arguments are constants is worked out once | Unsigned proposal. Observed: every call of Parley built the whole catalog of tools |
| 27 | `BFC-PROOF-SPLIT-041` | Split a promise at every condition inside it, and name the case that stays open | Unsigned proposal. Observed: two functions were proven only after parts of their conditions had names of their own |
| 28 | `BFC-PROOF-UNREACHED-042` | The strict gate names calls of guarded functions that the proof found unreachable | Unsigned proposal. Observed: a constant "no" in one build made every condition behind it look proven |
| 29 | `BFC-SLICE-TOTAL-043` | A slice whose bounds are proven, and a report of each place where a default can hide a wrong bound | Unsigned proposal. Observed: the reason why a check failed was cut to nothing in every answer shorter than 300 bytes, and 58 groups of checks passed |
| 30 | `BFC-MEASURE-CLAMP-044` | The compiler names a measure whose clamp an input can reach, and mutual recursion in which it doesn't get smaller | Unsigned proposal. Observed: an edit that looks for 256 bytes or more ended the whole server, also in the published Parley 1.2.1; 167 measures were rewritten |
| 30 | `BFC-DROPPED-CONTRACTS-045` | A build that leaves contracts out says so in its evidence, with the functions concerned | Unsigned proposal. Observed: the browser build has no measures at run time, so its checks could not find what stops the native program |
| 30 | `BFC-TUNED-MEANING-046` | A fast routine is bound to a function by a checked equality and not by the hash of its text; the compiler lists near misses, and copies a call in only by the size it grows to | Unsigned proposal. Observed: `w+` in place of `+` hid eight byte helpers from the backend. Written once more for Adamant they make the image 45% smaller |
| 31 | `BFC-SECRET-TIME-047` | A parameter can be marked secret; the compiler refuses a branch, a memory address or a variable-time operation that depends on it, or says that it can't promise this | Unsigned proposal. Observed: the rewrite of signatures gave the right answers and took a time that depends on the key; no test and no tool noticed |
| 31 | `BFC-CHECKED-UNITS-048` | A program can call machine code that was checked before, by the hash of its source, in place of compiling it again | Unsigned proposal. Working outside the language: `tools/checked_code.py` links 82 functions that Lean checked |
| 31 | `BFC-JOIN-REPLACE-049` | Replacing bytes in a large value costs one allocation and says so, also for several places at once | Unsigned proposal. Observed: small changes in a volume decide how much memory the machine reserves |
| 31 | `BFC-BARE-CONVENTION-050` | The conventions of a program without an operating system are part of the backend's stated interface | Unsigned proposal. Observed: three unstated assumptions of the native runtime, each found by a failure |
| 32 | `BFC-GUARDED-OPERAND-051` | A trapping operation is not hidden behind an eager neighbour | Unsigned proposal. Observed: a division behind a false flag of `@opt` ended a request |
| 32 | `BFC-ARGUMENT-CONDITIONS-052` | A precondition about an expression reaches the caller | Unsigned proposal. Observed: four functions were not proven until their conditions were functions of their own |
| 32 | `BFC-TYPED-DECODE-053` | A number from outside is decoded by its type and never by a default | Unsigned proposal. Observed: `-1` became recipient 1, and 2^64+1 too; found by a test before any release |
| 32 | `BFC-CANONICAL-TYPES-054` | A type and a contract have a digest that doesn't depend on their module | Unsigned proposal. Observed: the workbench compared the numbers of types and would have let a changed requirement pass; repaired, with a test |
| 32 | `BFC-ALL-NAMES-055` | Every duplicate and unknown name in one answer, for every program that shares the source | Unsigned proposal. Observed: one build for each doubled name; a missing helper seen only in the next program |
| 32 | `BFC-REPAIR-COST-056` | Bracket repair doesn't link the program again for every guess | Unsigned proposal. Observed: about 75 functions with one bracket too many |
| 32 | `BFC-STATE-UPDATE-057` | A record is written by the fields that change | Unsigned proposal. Observed: every constructor of the state changed for one new field |
| 32 | `BFC-WRAPPED-SUMS-058` | Two wrapped sums whose ranges can't wrap are compared like integers | Unsigned proposal. Observed: the rules for the order of messages had to be written around it |
| 33 | `BFC-DURABLE-ORDER-059` | The order in which writes become durable is a promise that the compiler checks | Unsigned proposal. Observed: a head of several blocks, written in one step, was half there after a power cut, and the machine refused its disk |
| 33 | `BFC-CASE-CONDITIONS-060` | A condition is carried into an arm with several keys, and a choice may be promised | Unsigned proposal. Observed: the arms for making tasks and the rule for their paths had to be written out one by one |
| 33 | `BFC-FOLD-RANGE-061` | A fold over a range makes no list, and a run that needs too much says of what | Unsigned proposal. Observed: a function with 300,000 rounds ended with a bare trap number in a job of 256 MiB |
| 34 | `BFC-NAMES-OWN-MODULE-062` | A type or function belongs to its module, and two of one name in a program are an error that names both | Unsigned proposal. Observed: a second `type Cs` in another module showed as a failure of the gate that named neither |
| 34 | `BFC-LIMIT-UNITS-063` | A limit is stated with what it is a limit of, and a threshold beside the sizes that it has to separate | Unsigned proposal. Observed: jobs of 256 MiB fell under a threshold of 256 MiB by the size of their program and lost more than half of their heap |
| 34 | `BFC-PATH-BUDGET-064` | A proof that runs out of paths splits the function by itself or names the branches that multiply | Unsigned proposal. Observed: `E_TOTAL_UNPROVEN` with a path budget for `rec_stage`; which branches to move out was a guess |
| 34 | `BFC-LIST-BASICS-065` | `str_split`, `join`, `map_has` and `list_pop` in the base | Unsigned proposal. Observed: the sources of Adamant have joins of their own in four places |
| 34 | `BFC-FAILURE-KIND-066` | A refusal says which kind it is: not proven, refuted by a value, a failing test, or a limit | Unsigned proposal. Observed: a failing test and an unproven promise look alike; the workbench sorts and cuts refusals itself |
| 35 | `BFC-DEVICE-REGIONS-085` | Memory of a device or of the kernel is a declared region, and an access outside it can't be written | Unsigned proposal. Observed: drivers in BAIFAI need memory that isn't a value; Adamant's backend numbers regions and checks every access |
| 35 | `BFC-NO-HEAP-086` | A program can be built without a heap, and what allocates is named with its place | Unsigned proposal. Observed: kernel code has no arena, and a fold over a range makes a list |
| 35 | `BFC-BACKEND-OPERATIONS-087` | A backend can be extended by typed operations without replacing its functions | Unsigned proposal. Observed: about 60 operations came in by replacing functions of the backend; 47 bodies that mean nothing had to differ |
| 35 | `BFC-RAW-WORD-INVARIANT-088` | A condition between words of raw memory that holds at every write is stated in the source | Unsigned proposal. Observed: the collector could be stopped between two words that belong together |
| 35 | `BFC-DERIVED-CONVENTION-089` | What a function called from outside may change is part of its interface | Unsigned proposal. Observed: fourteen tests failed on registers that nobody had promised |
| 36 | `BFC-MACHINE-STEP-090` | Instructions as typed steps of a processor's state, with what they need before and leave behind | Unsigned proposal. Observed: the entry, the vectors and the way to EL0 are lists of instruction words that only tests check |
| 36 | `BFC-TWIN-RUN-091` | Two programs are run against one model and their effects and final states compared | Unsigned proposal. Observed: only a harness outside the language showed that the new start does what the old one did, on 500 models of the firmware |
| 36 | `BFC-BRACKET-APPLY-092` | A mistake with exactly one repair is repaired, and the reply says so | Unsigned proposal. Observed: 68 functions with one bracket too many, each with one repair that the compiler already named |
| 36 | `BFC-CASE-REST-093` | A `case` over numbers can bind what no key matched | Unsigned proposal. Observed: a value read from a device has to be named before it can be matched |
| 36 | `BFC-BACKEND-SPANS-094` | An error of the backend has a place in the source | Unsigned proposal. Observed: a refused function had a name but no line, and no name of its own when another has the same body |
| 37 | `BFC-SHORT-CONTRACTS-095` | The short form has a place for contracts | Unsigned proposal. Observed: policy functions state their promises in files beside the source |
| 37 | `BFC-TEST-CERTIFIED-096` | The guest's test runner takes every module that the checker takes | Unsigned proposal. Observed: what was proven and what was tested were two files |
| 37 | `BFC-LENGTH-MEASURE-097` | A recursion may be measured by a length that its guard makes smaller | Unsigned proposal. Observed: loops over the rest of a string count something that means nothing |
| 37 | `BFC-TEST-MEMORY-098` | Each test of a module starts with the memory of the first | Unsigned proposal. Observed: the sum of all tests decided whether a run fits |
| 37 | `BFC-VAIN-COLLECTING-099` | A run that only collects any more ends as out of memory | Unsigned proposal, done in Adamant's runtime. Observed: a job copied 54 GB in 1,136 collections and ended as out of time |
| 38 | `BFC-WAIT-FOR-100` | A program states what it waits for as an expression, and the runtime looks again when a value in it has changed | Unsigned proposal. Observed: somebody else's message took the sign away that a job had ended, and the one that waited slept for eight seconds |
| 38 | `BFC-OWNER-BY-STATE-101` | A shared record names the field that says whose it is, and the compiler puts the barriers | Unsigned proposal. Observed: two processors share the fields of a job by a comment and by care |
| 38 | `BFC-EARLIER-PROMISES-102` | The tests and contracts of an earlier version are run against the present one, and what no longer holds has to be named | Unsigned proposal. Observed: a guarantee of release 1.2.1 was gone and 450 tests passed, because they had been changed along with the program |
| 38 | `BFC-PORT-REMEMBERS-103` | A port names the file and commit it was made from, and the build lists later changes to that file on any branch | Unsigned proposal. Observed: the documentation search was ported with a fault that a site's branch had already repaired, and the test's own reference had it too |

## Iteration 38: the other processors work

- **Each further processor runs one job at a time** (`metal/cores.bfc`), up to seven of them, in a block of memory with its own stack, state and page tables. The first one keeps the network, the program and the disk. PSCI starts them, a
  call between processors wakes them, and none gets a job before its barriers around EL0, its timer and that call have worked. Three jobs of a second each took 1.02 s together while the machine answered calls. `test_cores` k01 to k10:
  isolation between jobs, no secrets in the memory of the others, processors that refuse, stay silent, stand still or fail, 1, 2, 4 and 8 processors.
- **The jobs ran side by side and the questions did not.** After all of these tests passed, the measurement of the task graph showed no gain: a request that waited for its job kept the program busy for up to 200 ms at a time, so the next question
  only became a job after that. Now such a request rests where it is, everybody else is served, and it is asked again when a job has ended (`metal/tcp.bfc`, `rest.*`; `test_rest`). For a client this means one call and one answer, where it had been told
  `working` before. `adamant_run` with a list asks for all of it at once.
- **A lost wake-up, found by the same measurement.** The message that heard that a job had ended was often somebody else's. The one that waited was then asked again only when its eight seconds were over: a graph of empty leaves took 9.4 s, and 2.5 after the repair. The
  tests that asked and waited in one place could not see it.
- **The client measured itself, twice.** Its TLS in Python took 60 ms a connection, and its loop slept through 50 ms after each answer. A status call seemed to take 55 ms and takes 4.8. What is measured has to be compared with something known first.
- **The choice of the place counted limits as if they were times.** With `where:"any"` the machine sent work to other machines although its own workbench would have been done sooner: 2.0 s for a graph that takes 0.6 s here. For each question that waited it reckoned with the most that this may take,
  not with what the last one like it took. It does now, and in all six cases the choice is better than the best fixed place or at most 6% behind it (`test_rest::test_r09`).
- **A guarantee was lost, and the tests had gone along.** Since records are drafts, a write that expected the version from before one's own draft was accepted: two clients with one key overwrote each other's draft, which release 1.2.1 refuses. All tests passed, because they had been changed
  along with the program. `tools/check_emulation.py`, which nobody had run since, still expected `409`. It is refused again (`test_drafts::test_k08`). After that the tests of 1.2.1 itself were run against the image: 240 of 322 pass as they are. The others need names of the old kernel or the old format of the disk, or
  follow from decisions that are now listed in `docs/AGENT_OS_RESUME.md` under what a client of 1.2.1 has to know.
- **Two tests that a release requires had been removed,** and the release gate refused the build for it. They are back under their names and say what holds now: `test_l04_slow_refusals_cannot_push_out_the_log` and `test_k01_an_uncommitted_record_names_its_author`.
- **The port of the documentation search had an old fault.** "How do I install BAIFAI?" found sections about loops, because question words scored. A site's branch had repaired that in the assembly before the port was made from `main`. The reference in
  `tests/bare/docs.py` had the same fault. The check of an image with a site found it; that check now also compares every page of the site byte for byte, as it already did on that branch. Three tests from there that a computer standing still for a moment no longer trips came along.

## Iteration 37: held against the release before

- **The disk of release 1.2.1 under this image, and back** (`tests/bare/takeover.py`), with the released image itself writing it: files, records and a snapshot are found; until this image changes something, the earlier one can go on;
  after that the earlier one refuses the disk and leaves it whole, and this one refuses the disk from before the change.
- **An image could not be compared with itself in the simulator.** On the HVF backend the harness puts breakpoints into the image, and the machine, which compares what it makes with what it runs, rightly found a difference. They are taken out while it copies.
- **A job that was short of memory used up all its time and was told so.** Found by the measurement of a task graph, which failed at the same size every time. With 256 MiB, 195,000 to 215,000 rounds of a small function collected without end: 63 seconds, and then
  `"stopped":"time"`. Now what collections copy while more than 3/4 is alive has a limit of 64 halves or 8 GiB, and the answer is `"stopped":"memory"` after 2.5 seconds. Two explanations were wrong first: that it was the second attempt at a message, and that long lists lost
  their spare room in a collection; the repair for the second changed nothing and is out again. Which value takes that much room at each step isn't known. `test_code::test_d13`.
- **Held against 1.2.1 at low load,** five rounds in random order, medians, one client: a status call with a connection of its own 3.77 ms (1.2.1: 3.53), on an open one 0.57; a record 3.68 (3.24) and 0.47; a commit 10.2 (12.3), on a full machine 322 (558). 24 clients at once
  are too many for both: their first packets are dropped and come again after a second or two.
- **Two things got slower.** The first call after a second of silence takes 11.6 ms instead of 3.7: the machine sleeps now, 7% of a processor instead of all of it, and this Mac takes time to wake a processor. When 1.2.1 stands still for a second, its next call takes 8.4. And a restart takes 0.64 s instead
  of 0.15, because the machine takes the SHA-256 of its image, which has the workbench and all sources in it: 8 MB at 16 MB/s with the proven round functions. A digest of their own for tools and sources, looked at before the first job, would save most of it; it changes what `image_sha256` means and wasn't done.
- **Parley against 1.2.0,** 30 processes a build and state: reads 0.14 to 0.15 times the time (limit 1.05), commits 0.97 on an empty and 1.02 on a full machine (limit 1.10), a seal on a full machine 1.11 times one on an empty machine (limit 1.5). Against 1.2.1, which is the current main: 0.14 to 0.15, 1.00 and 1.01.
- **Texts were older than the code:** `adamant_about` still named drivers and memory setup as assembly.
- **A test in no run is no test.** The one for the documentation server needs an image with a site and had to be started by hand; it builds its image now and is part of `make bare-check`.

## Iteration 36: the first instruction and the last

- **The start from UEFI, page tables, exceptions, PSCI, the barrier around EL0 and what runs the program and the jobs are BAIFAI too** (`metal/`). `boot.S` has no instruction any more and only names what lies where. `hal/arm64` keeps TLS and its
  cryptography, 5,895 lines, until somebody outside has assessed a replacement; the plan asks for that before anything of it changes.
- **What compiled code can't say** (vectors, the way to EL0 and back, the switch of page tables, EL2 to EL1) is made by functions that take registers and return instruction words (`metal/steps.bfc`), 157 lines. That is assembly in another notation, and it is counted here so that nobody takes it for more.
- **Held against the old one:** the old and the new start ran on 500 random models of the firmware with the same seeds. The same calls in the same order and the same state at the end, except for 7 models where the new one finds a console that the old one missed. On the last 100 of them the memory was searched
  for copies of the root key, the generator's key and the key for sealed records too: both leave the same ones. `tests/security/test_start.py` keeps the forms of ACPI, device tree and PCI that matter.
- **A review by an agent that had not written the code** compared the old and the new one line by line and found nothing that had become weaker, and five gaps that both had. All five are closed, and each has a test that fails on the image before:
  the first job after a start ran in memory that nobody had cleared; a start that ends early left the root key and the generator's key in memory for whatever the firmware starts next; `TPIDR_EL0` carried 64 bits from one job to the next; the program at EL0 could ask the firmware for
  functions of PSCI other than off and restart; and the counters of the performance and activity monitors were left to EL0 as the reset leaves them. What stays: a processor with `FEAT_RNG` gives random numbers to EL0, and EL1 can't refuse them. BAIFAI's compiler has no such instruction, and no other
  machine code gets into a job. The second and the fifth are in released versions too.
- **The image for tests had no hostile job** when `tools/build.py` made it; only a private script did. The jobs' tests would have failed on the next release build. Now the build links `tests/bare/probe.S` into that image and into no other.
- **Two tests of memory didn't fit the program any more.** With 48 MiB nothing runs out, because the volume is full first; the test uses 32 MiB now and gets 12 calls that end. And the count of what is alive after 10,000 calls was read with other drafts each time. Read after a commit, it is the same
  number of bytes at every tenth of 100,000 calls.
- **What was not a fault:** ten tests of jobs failed on Unicorn, because the simulator expected memory for jobs on a machine without an interrupt controller. One test looked for an instruction in a register that the compiler no longer uses.
- **Limits.** Tested, not proven. Nothing of it has run on Graviton.

## Iteration 35: the supervisor in BAIFAI

- **The drivers for the disk, the network card and the timer, TCP/IP, DHCP, the metadata client and the main loop are BAIFAI now** (`metal/`), 1,437 lines of it in place of 4,421 of assembly and a part of `boot.S`; the lines of BAIFAI are longer. They are compiled by BAIFAI's own
  backend with an overlay for kernel mode (`metal/target.bfc`): no heap, memory only through numbered regions whose bounds are checked, system registers and barriers as named operations. The machine's own workbench makes the same bytes.
- **What that shows and what not.** The code is tested, not proven. The policy functions it calls are the ones that Lean checked, as before. A mistake in a computed offset stops the machine with a trap and doesn't write elsewhere.
- **The collector could be stopped at the wrong moment.** Two words that say which half of the heap is in use were changed one after the other. Found by a job test that failed now and then; repaired, with an exact test. Released versions don't have this runtime.
- **What was not a fault:** fourteen tests of the network failed at first. All were assumptions about registers, in the simulator, a stub and a table of names.

## Iteration 34: the first list of calls lost, and acts replaced it

- **The study's first round was lost.** 12 held-out tasks by a separate evaluator, 204 runs. By the rules frozen before it, `adamant` finished 0 of 72, because its test adapter reported names otherwise than the tasks wrote them.
  A second verdict, which deviates from those rules and is no confirmation, gives 54 of 72, against 71 for each of the two other systems, at 1.57 to 2.20 times their cost.
  Numbers, reasons and limits are in [`studies/interfaces/RESULTS.md`](studies/interfaces/RESULTS.md).
- **So the abstraction of the winner replaced ours**, as the rules said: `adamant_look`, `adamant_do` with everything that belongs together, `adamant_run` (`wasm/act.bfc`). An act is made of the same calls as before on a copy
  of the state, so each keeps its question, its cost and its entry. No drafts, no commit, no clean-up. All other tools can still be called.
- **Told once.** An act that rests on something that has changed or was not read is refused once, with exactly that. That is a warning and no wall; rights, paths and budgets are the wall.
- **What a module promises can be replaced** by whoever has `UPGRADE` on `/web`, after having been told which promise goes. Before, only the owner could, and a task that was asked for a new edition of a module could not finish.
- **Trust, measured on 50 planted faults and 10 right modules:** tests alone let 29 faults through, the proof without hidden cases 27, tests with hidden cases 2, the whole way 2. All right modules pass. So here hidden cases found
  almost everything and the proof added nothing to them: a proof is as good as the promise, and most promises of these modules said little.
- **A connection can stay open** when the client asks for it, with the credential checked for every request. In first runs on this computer's processor, which was busy, a short call then takes 0.7 to 0.8 ms. With a new
  connection for each call it takes 5.5 to 5.8, and 4.3 on 1.2.1.
- **An idle machine sleeps.** It used 98% of a processor for waiting and now uses 3.5%. The first call after a silence takes about 1.7 ms longer.
- **The journal names what a commit published.** Before, whoever went on with a task read that there had been a commit.

- **Two decisions that no proof held are preconditions now.** The check that breaks permissions on purpose found them in the new code: whose module goes into force, and whether look, do and run come from a valid credential.
  Both were asked, but nothing would have noticed if they were not. `may_mods` and the row of `do_act` are proven at every call now: 92 actions, 461 broken variants refused, 63 controls accepted.

What was found on the way, all repaired:

- **Something of the wrong kind was left out in silence.** With `order` as one object and not a list, an act published what stood beside it, said Done and placed no order. `keep: "yes"` published what was only to be shown.
  Worst was `give: [{"for": ..., "write": "/a/"}]`: a text in place of a list, and the helper got no write access and no word of it. The same went for names that nobody knows inside `give` and `order`,
  for a third text in a pair of `edit`, and for `from` about something that the act does not write. The image of round two of the study still has this fault. Now every argument of every tool is held
  against the schema that `tools/list` shows, down to the innermost field: kind, unknown names, missing ones (`unfit` in `tools.bfc`, test a13 with 60 wrong acts). `null` is the same as not given.
- **In the browser no act could be repeated with `use`,** although the answer said so: what a session has been shown was not in the state that the page keeps between two calls. Suite `test_act` runs there now, as far as a tab can.
- **Records with control characters came back with blanks.** That is so in released versions too. A right module was refused because of it.
- **`adamant_edit_file` with a text of 256 bytes or more to look for ended the Parley process.** Also in 1.2.1.
- **An edit after a write of the same act saw nothing,** because the view for the workbench leaves drafts out.

Changed expectations of tests: `r3` and `r6` (what a request on a kept connection may do), the list of tools for a seal, the text at the start of a session, that `UPGRADE` goes with write paths when `/sys` is not among the
trees, and `authz_unknown_operation`, whose example of an operation that doesn't exist, 58, exists now: it takes 59 and states what 58 needs. The reference reader of JSON in `test_http` has no
limit of 64 names for one object any more: an act names every file and record it changes. 256 for a request stay.

## Iteration 33: records are drafts, and one message makes several calls

What two rounds of practice with agents showed, and what it changed. The study itself is in [`studies/interfaces`](studies/interfaces/PROTOCOL.md).

- **Behaviour that changed on purpose: a record is a draft until its author commits.** Up to 1.2.1 a record was in force at once, and the commit of one agent published what another had only half
  written. Now files and records are published together, by their author, or not at all. What a service stores is still in force at once.
- **`adamant_do`** makes up to 32 calls in one message. A seal gets a list of tools of 4 to 6 KB instead of 15 to 25. Six practice tasks cost an agent 1.39 USD at list prices before this, 1.06 after the first
  round and 0.70 after the second; the same agent on the two other systems of the study 0.47 and 0.50.
- **`adamant_code op publish`** checks a source and puts it in force with everything that links it, in one commit.
- **A volume is kept in parts** and built once for each change; byte strings from 64 KiB on are not moved by the collector. The program has 88 MiB instead of 128 and the machine reserves 127 MiB instead of 211
  (1.2.0: 160). Six long answers share 24 MiB; whoever finds no room gets `503` after the call was done, and the text says so. **The plan's 64 MiB are not reached:** a full volume of 6 MiB is
  held in several copies while it is replaced, 29 MiB alive at the most, and a copying collector needs its room twice.
- **A task gives parts of what it has to others** without `ADMIN`: with a budget of `seals` it makes, lists, feeds and ends tasks of its own, which stay within its paths, rights and budget.

What was found on the way, all repaired:

- **A power cut in a head of several blocks left a disk that the machine refused.** The first sector is written last now. Both stories of the plan cut the power after every step, and that is what found it.
- **A full volume could not be snapshotted or replaced** for lack of memory.
- **An order's text changed after a restart,** because it named a key that is new at every start.
- **Jobs of 256 MiB lost most of their memory** to the area for big byte strings, by a limit that was meant for the small program and that a job stayed just below. The only sign was a test
  that failed sometimes.
- **A test that proved nothing about time:** its slow function ended because its memory was full, not because it was slow.

## Iteration 32: tools on the machine, and several machines

- **A workbench.** The image carries BAIFAI's compiler, prover and interpreters. `adamant_code` finds, checks and runs modules against a requirement that the author of the code cannot change. They run as jobs:
  a second program at EL0 with page tables, memory and time of its own, and without disk, network, clock or random numbers. A program that tries to reach them is one of the tests.
- **Services with a state.** Handler 8 is an accepted module with a pure function from state and request to state and answer. A numbered request has one effect, also after a power cut.
- **Several machines.** One machine has the tasks and decides. The others work out functions of accepted modules over signed texts, which somebody carries; the kernel opens no connection of its own. A value
  counts when the first machine has checked it against type and promise. What gets lost is given out again as a new generation, and an old answer can't end a new piece.
- **Messages between tasks** have three states told apart (waiting, seen, done with), credit that the recipient gives, a time limit, and an end to answers to answers. They give no rights.
- **The machine makes its own image again** from the sources that it carries, byte for byte, in a job.

Attempts that failed, kept here: the workbench compared the numbers of types instead of the types, so it refused good modules and let a changed type through. A recipient of `-1` was read as recipient 1.
Both were found by tests before any release.

## Iteration 31: the image without assembly for its services

- **HTTP, MCP, credentials, drafts, services and volumes in assembly are gone,** 13,000 lines of it. One BAIFAI program at EL0 does their work. What decides rights, routes and storage is the machine code that Lean checked,
  of which the kernel puts a copy where the program may execute and nobody may write.
- **What is still assembly:** drivers for disk and network, TCP, TLS 1.3 and its cryptography, the start, page tables, exceptions. The cryptography waits for an assessment by somebody outside; nothing of it is hidden
  behind a BAIFAI name.
- **Assembler, linker, EFI file, volume and disk image are made by BAIFAI** (`forge/`). A build stops unless every byte is what clang, lld and the Python packagers give for the same sources.
- **A message may compute for ten seconds.** Then the timer ends it, and the state is that from before.
- **The program is tested, not proven.** Its sources pass the gate: no privileged step without its question, and each durable step paid for. Its machine code comes from BAIFAI's native backend, about which nothing is proven.

What was found on the way, all repaired: a machine whose program had to start again in its first run called its disk rolled back. A failed commit used a salt twice. In the rewrite, signatures and the comparison of seals took a time
that depends on the secret; no test had noticed, and reading the code did. The kernel's constant-time code makes signatures again.

## Iteration 30: the same program without an operating system

`bare/` compiles the sources of Parley and the browser build for ARM64 without an operating system, with BAIFAI's own native backend. The result is one file that runs at EL0:
storage, credentials, tasks, branches, orders, drafts, services, HTTP and MCP. **The image that boots still has its assembly.** Here a test harness is the supervisor.

- **What replaces the assembly.** Fifteen calls of the supervisor (disk blocks, flush, floor, random bytes, clock, messages) are all it needs. In the image,
  HTTP, MCP, drafts, credentials, services and the volumes are about 15,000 lines of assembly.
- **One definition of the tools.** `wasm/catalog.bfc` is the only list; Parley, the browser build and this program answer from it.
- **Fixed memory.** A call that needs too much ends, the state is that from before it, and the next call works. 10,000 calls leave the memory in use unchanged.
- **Size.** 669,504 bytes, after 1,222,160. Half of it was one helper that reads eight bytes, copied into every place that uses it.
- **All 59 deliberate mistakes are noticed** by the checks of iterations 27 to 29. That was the open point of iteration 29. There is one more now, a long text to look for in an edit.
- **Checks of this program,** at EL0 on the processor of a Mac (`make bare-check`): 15 transcripts of Parley with 921 steps; the kernel's security suites, 160 passed and 63 that don't apply, each
  with its reason; 15 sessions of Parley over HTTP and MCP, about 740 calls; 160 cuts of the power, errors and traps at each step of a commit, a snapshot, a new task and a write in a
  branch, always with the state before or after; the volume of version 1.2.1 is taken over.
- **The gate proves 158 functions and 61 actions.** Its test refuses 359 variants and accepts 56 controls, now for three programs.
- **Speed is still missing,** also that of iteration 29: other builds kept the load of the machine between 30 and 330. A few numbers under load are in no table.

**A defect in the published Parley 1.2.1:** `adamant_edit_file` with 256 bytes or more to look for ends the server process. Nothing that was committed is lost; drafts in that process are.
It is repaired here. The image of 1.2.1 has its own code for this and doesn't have the defect.

What the checks found in this iteration, all repaired:

- **A power cut could leave a disk that is refused.** The kernel commits twice in one request. The second one wrote over the volume that the head on the disk named. The program now writes only the last one, to
  the place that the head doesn't name.
- **After a restart every seal was worthless,** because the key of the seals was random. It now comes from the root key, on a disk that keeps the tasks.
- **A stranger could have locked out the owner.** The limit for wrong credentials counted all addresses together, which is weaker than 1.2.1. It counts by address again. It was found by reading why
  a test was said not to apply.
- **A task with a branch got 404 for its own calls over HTTP.** Only Parley had sent them into the branch.
- **Fast routines that stop the collector.** Three of 17 fast routines for bytes copy whole texts. The collector can't run inside them, and calls ended that had worked before. They are gone. The check that
  memory runs out found it.
- **A check that proved nothing.** The test of the fast routines looked for the slow ones by name and could not see one that the backend copies in. Now each fast one has to be in the program. Five
  deliberate mistakes are noticed.
- **An answer with wrong advice.** `uncommitted_changes` told an agent on a machine to roll back, which drops files but not records.

Open limits are in [bare/README.md](../bare/README.md). `BFC-NATIVE-BYTES-019` works in this repository and not in BAIFAI. The transcripts compare the texts that `parley/check.bfc` expects, not every byte, so its acceptance test
is not met word for word.

## Iteration 29: work that is tried first, and handed on

Milestone M4 and the handoff for Parley, by [the design](../docs/AGENT_OS_DESIGN.md), and both stories of the plan as tests.

- **Branches.** A task can work on its own copy of the published files and records. Its maker tries requests in it, runs the checks of the goal, and
  adopts exactly the version that was checked, or drops it.
- **Handoff.** A task gets a new seal for the next agent, and the old one ends in every process. `resume` is the one answer that the next agent needs.
- **The gate proves 156 functions and 61 actions.** Its test refuses 353 variants and accepts 56 controls.
- **`make parley-check`:** 66 of 66 groups. `shop`: three agents compete, one is replaced, a commit of the owner moves the base before the adoption, and a fourth agent takes
  over and can tell what happened. `shops`: 27 disk faults around that adoption; visitors always see page and stock from one state. `spend` and `spends`: three
  suppliers and one allowance, 144 purchases with a fault; goods are never sent twice, and never more than 499 of 500 USD are held or spent. After 37 of them the end
  stayed unknown until the owner had asked the supplier.
- **Deliberate mistakes:** a run of all of them found two that nothing noticed. One now has requests of its own that notice it. The other can't be observed from outside and was
  taken off the list, with the reason in `parley/breaks.py`. The run of all against the finished checks had not ended when this was committed. Its result is in iteration 30.
- **Speed was not measured for this iteration:** the machine had a load above 90 all the time. Iteration 30 has it, or says that it is still missing.
- **The browser build** has the code and refuses branches, because it would forget them: page 51 of 51, audit rules 117, former gaps 4, security suites 159, 64 do not apply.

These are results of the hosted program on one Mac. The suppliers are programs of the test, and agents of other providers have not taken part.

Attempts that failed, kept here:

- **Five of 26 new mistakes were not noticed at first.** A file that a branch had deleted could come back, a branch could work with the rights of whoever
  asked, and anybody who may commit could adopt any branch: `branches` now asks for all three. The other two change nothing that a request can show. That a branch adopts itself is
  refused anyway, because on the machine it may not commit. And whoever stands above a branch may write whatever the branch may, because rights only shrink on the way down; this is an argument
  from the code and not proven. The gate still demands both questions. The first of the two was replaced by another mistake, the second taken off the list.
- **The matrix of rights had a row without a request** (60, what a seal does about itself). The security suite found it. It now has requests with and without a seal, and as the owner.
- **The milestone's own test was only half there.** No check ran a service in a branch before `serves`.
- **A check's answer was shown as empty** when it was shorter than 300 bytes, see `BFC-SLICE-TOTAL-043`.
- **`breaks.py` could not say which group had failed** when one of them stopped without an answer. Now it names every group that did not say ok.

## Iteration 28: orders that are signed, not sent

Milestone M3 for Parley, by [the design](../docs/AGENT_OS_DESIGN.md). A task that may order gets a voucher signed with the machine's Ed25519 key: task,
id, recipient, amount, end. The amount stays held until the recipient's signed receipt, or the owner, says how the order ended.

- **The gate proves 114 functions and 41 actions.** New: no order without its amount held, for a recipient from a committed record below the path
  that the seal names, with an id that the task has not used; none ends without a receipt whose signature holds, or the owner's word. 112
  of them belong to the browser build and 2 to Parley alone. The proofs of 101 other functions of Parley are word for word the same and aren't
  counted twice. Its test refuses 253 variants and accepts 45 controls.
- **`make parley-check`:** 48 of 48 groups. `buys` kills or fails the disk around an order: never a signature without its order, never two orders for
  one id. `rush` lets 6 processes order at once with one allowance: one order. `market` compares 80 random steps with a model, three times.
- **33 mistakes made on purpose, in the last three iterations' code** ([`parley/breaks.py`](../parley/breaks.py)): 31 were noticed at first. Orders that weren't checked when loading, and a
  recipient read from what nobody had committed, were not. `damage` and `receipts` now try both, and all 33 are noticed.
- **Speed against 1.2.0:** 24 processes a build and state in random order, while other work kept the machine at a load of 144 to 199: reads 0.23 and 0.24
  times the time on an empty and a full machine (limit 1.05), commits 1.03 and 1.07 (limit 1.10), a seal on a full machine 1.10 times one on an
  empty machine (limit 1.5). To be repeated on a quiet machine.
- **The browser build places no orders:** it would forget them when the page is reloaded.

Attempts that failed, kept here:

- **The gate accepted an order without its conditions.** The browser build answers "does this build keep orders?" with a constant "no", so everything
  behind that question was unreachable and therefore proven. See `BFC-PROOF-UNREACHED-042`. The answer is now an unknown number.
- **The count of groups in iteration 27's first report to Tom was wrong** (34 instead of 36).
- **`wasm/check.py` stopped in BAIFAI's bootstrap compiler with a stack overflow,** because the program has grown. `wasm/build.py` now gives the compiler all the
  stack that the system allows. Then the page passes 51 of 51, the audit rules 117, former gaps 4, the security suites 159, 64 do not apply.

## Iteration 27: budgets that add up

The first part of milestone M2, by [the design](../docs/AGENT_OS_DESIGN.md), and what iteration 26 had left open. Every task has six numbers: seals,
writes, bytes, orders, amount, steps. A maker gives from its own, each step that lasts is charged to the task that did it, and what is
left comes back when a task ends. A seal can also carry a path below which alone it writes.

- **The numbers add up.** For every root, what is left, spent and held in its rows is what the owner gave. 14 runs of 100 random steps check that
  after every step, with makers, gifts, commits, endings and restored snapshots, each step from a new start of the machine, and compare
  what every live task has left with a model that knows nothing of the table. The rules themselves are proven for every input (`make tasks`).
- **The gate proves 102 functions and 34 actions**, new: nobody writes an entry of the journal that the task can't pay for, no task gets what its
  maker has not, and nobody writes outside the path of the seal. Its test refuses 226 variants that skip or change a question.
- **15 breaks made on purpose, 14 noticed.** The other one can't show: the comparison of the table before a store is a second one, because the
  table never changes without an entry in the journal, which is compared too.
- **Speed against 1.2.0**, 30 processes a build and state in random order, load 12 to 30: reads 0.14 times the time (limit 1.05), commits 0.96 on an
  empty and 1.05 on a full machine (limit 1.10), a seal on a full machine 1.10 times one on an empty machine (limit 1.5).
- **`make parley-check`:** 37 of 37 groups. **Browser build:** page 51 of 51, audit rules 117, former gaps 4, the kernel's security suites
  159 passed and none failed, 64 do not apply.
- **What the ARM64 image does is unchanged:** it has no table of tasks yet.

Attempts that failed, kept here:

- **Reads of the merged tree were 8% slower than 1.2.0, and commits 13%.** Parley copied and hashed table and journal at every call. A row now ends in
  its own MAC, so that a step works out only the rows that it changed.
- **After that, reads were still 12% slower.** The catalog of tools had grown, and every call built all of it. See `BFC-CONST-CALLS-040`.
- **The model of the tests was wrong, not the machine:** what the owner adds to a task further down counts for all tasks above it.
- **32 security tests of the browser build failed**, some because the tests write rows with an empty budget by themselves, the others because the
  system's Python 3.9 can't read them. They need the environment in `target/venv`.
- **40 declarations had one surplus closing bracket** (`BFC-BRACKETS-038`), and two proofs were lost to the form of a condition (`BFC-PROOF-SPLIT-041`).

## Iteration 26: a journal that lasts

The rest of milestone M1 without the ARM64 image, by [the design](../docs/AGENT_OS_DESIGN.md). Each step that lasts has an entry in a journal
beside the volume, chained by HMAC, with a chain for each task (`wasm/journal.bfc`, `op: journal`). `mint_cap` takes `for`, who asked the
owner. Parley's record is a small head with table and journal, and has the disk image only when the volume has changed.

- **Every step has its entry.** Four runs of 100 random steps count the entries after each step and work out the chain of every task again.
- **Killed or failed at each disk step** of three mints and one ending, 147 faults: whatever was answered is in the table and the journal.
  Between 10 and 15 whole steps in each quarter had not been answered. That is allowed, because the caller did not hear of them.
- **15 breaks made on purpose**, each noticed by at least one test.
- **The gate proves 84 functions and 29 actions.** That each step writes its entry is read off the source, not proven.

- **The browser build:** page 51 of 51, audit rules 117, former gaps 4, the kernel's security suites 159 passed and none failed, 64 do not
  apply. Compared with the recorded ARM64 image, 12 scenarios about seals and keys, 2,658 exchanges: no difference. The image ran in an emulator.

**Left open here and done in iteration 27:** speed, and the whole of `make parley-check`. One test still waits for a new image: `test_coverage.py`
counts 215 functions in it and 223 in the sources, because it was built without `kernel/tasks.bfc`.

Attempts that failed, kept here:

- **The gate refused a function that had not changed**, only because the state had grown. See `BFC-PROOF-REACH-039`. `mcp_do` is now split.
- **The page of the browser build no longer claimed its machine.** `os_reg` read registers behind a header that had become 8 bytes longer.
  All tests of Parley, the gate and the strict proofs had passed; only the test with a real browser found it. The length is now one
  constant, `pack_regs`. Three test helpers in JavaScript had it written out too. This is `BFC-LAYOUT-012` once more.
- **A commit that also reserved record versions counted as two writes.** The random runs found it: 7 entries, not 6. One call is now one
  write, and the reservation keeps an entry of its own.
- **The first journal was not valid JSON**, because names had no quotes. The tests now parse the text inside every answer.
- **The new test group `mints` was missing from the list** that `make parley-check` runs. It had only run by name.
- **31 declarations had surplus closing brackets**, which `BFC-BRACKETS-038` is about.

## Iteration 25: who made which seal

The first part of [the goal](../docs/AGENT_OS_GOAL.md). The machine keeps a table of tasks, one for each seal, with maker and root. A seal
acts only while its whole way up to the owner is live. `list_caps` and `revoke_cap` are new in `adamant_factotum`. Rules in
`kernel/tasks.bfc`, table in `wasm/lineage.bfc`; Parley stores the table in its record, format `PARLEY02`. The ARM64 image is unchanged.

- **The rules are proven for every input**, and `wasm/gate.py` proves that minting, ending and listing are reached only with the kernel's
  decision. Its test refuses every variant that skips or changes the new questions.
- **Four runs of 100 random steps** agree with a model that knows nothing of the table. Each step loads the machine from the disk.
- **Five breaks made on purpose** in the lineage code: each is noticed by at least one test.
- **The browser build still answers like the ARM64 image** where both have the operation: 12 recorded scenarios about seals and keys, 2,658
  exchanges, no difference. The image ran in an emulator.
- **A state directory made by 1.2.0** keeps its data. Its seals end, because nobody wrote down who made them.

| Median on a busy MacBook, both programs in turn | 1.2.0 | Now |
|---|---:|---:|
| `adamant_kv_get`, 63rd of 63 live seals | 0.41 ms | 0.39 ms |
| `adamant_factotum`, `mint_cap` | 11.4 ms | 12.1 ms |
| `adamant_put_file` with commit | 13.5 ms | 14.5 ms |
| Start and one read | 34 ms | 37 ms |
| `adamant_factotum`, `revoke_cap` | not there | 11.1 ms |

The fastest tenth of each differs by less than 3 ms.

Attempts that failed, kept here:

- **The first form of the rules was not proven.** Seven of nine, written with nested `sel`. See `BFC-GATE-CASES-036`.
- **The authority gate refused `task_add` and `task_end`.** Its stand-in for a called function changed the machine state in its call to itself,
  and the new conditions read that state. It now changes an argument that the conditions do not name, and `mint_cap` first works out what
  is asked for in a function without authority.
- **A full table was reported as a damaged record.** The check of its length allowed 63 tasks, not 64. The test of the bound found it.
- **The first five breaks went unnoticed**, because they were made in the program and the tests carry their own copy of its sources. After
  that was repaired, one still was: no operation makes a seal whose maker is missing. Tables made by hand now test it.
- **The tests of the rules first lay in `tests/`**, from where the ARM64 build takes every BAIFAI test. It failed, because the image does not
  have these rules. They are now in `wasm/tests/tasks.bfc`.
- **One security test ran into the new bound.** `test_h09_tools_list_shows_what_the_seal_can_use` puts about 70 seals without an end into one
  machine and then asks for another. It now asks for that one first; what it checks is the same.

## Iteration 22: Parley without C

BAIFAI removed its C backend. Parley is now built by BAIFAI's own backend and runs on BAIFAI's own runtime. Its sources changed in two texts
that name the runtime, and in the crash test. Checked with the published BAIFAI `7f9f62c` and with the later `f557a57`: all 22 groups pass. The
guest compiler still makes the same module, byte for byte, from unchanged sources, so a difference can only come from the backend or the runtime.

The old program (BAIFAI `74eca4d`, through C) and the new one got the same messages, about 10,900 in all: every tool with random arguments,
damaged messages, long messages, both programs in turn on one machine, and requests sent without waiting. Apart from time and random values,
the answers differ in two things:

- the two texts that name the runtime.
- **The old program ended with a bus error on long messages,** from about 460 KB in one string, or a list of about 200,000 numbers, although 1 MiB
  is allowed. The new one answers them.

| Median, on a busy MacBook | Old | New |
|---|---:|---:|
| Start and one read | 658 ms | 33 ms |
| `adamant_kv_get` | 1.5 ms | 0.4 ms |
| `adamant_put_file` with commit, full flush | 108 ms | 15 ms |
| `adamant_factotum`, `sign` | 98 ms | 4 ms |
| Most memory, 150 commits and 1,500 reads | 402 MB | 261 MB |
| Most memory, full store | 819 MB | 416 MB |

One attempt failed, kept here:

- **The first native build failed all 8 crash groups.** See `BFC-REPLY-ORDER-032`. The old test had switched the full drive flush off to save
  time. It now tests what users run.

- **Visible source tokens (`o200k_base`):** 26,452 to 26,459 in the three changed BAIFAI files. **Provider totals:** not measured.

## Iteration 20: what three agents could not do

Three agents without prior knowledge worked on 1.1.1 in emulation. What stopped them is in
[`docs/REVIEW_STATUS.md`](../docs/REVIEW_STATUS.md) (R-25 to R-33), and what an agent needs from the system in
[`docs/ARCHITECTURE.md`](../docs/ARCHITECTURE.md#what-an-agent-needs-from-an-operating-system). The image of this iteration has not run
on hardware.

Retained failures: a test helper called `seal_mint` with its old parameter list, and 17 tests died in the emulator with a message about the
network; an operation that answered `500` over REST where MCP answered `403`, because one helper left the status in another register; two
tests that compared bytes behind the end of the last file; a first `adamant_edit_file` whose time was the product of two lengths that the
caller chooses (R-33), which 312 passing tests did not notice, because none of them asked how long an answer takes; and an image that passed all 320
tests although it told the bearer of the one-time bootstrap token that it is the owner, and the discovery document that there are 23 tools
instead of 25. The first of these two was found by writing the same answer a second time in BAIFAI, and both are tested now
(`test_u02_the_machine_says_what_there_is`).

Three tests were wrong, not what they tested. A complete native run at a load above 500 failed `test_h16_completions_must_match_the_command`:
the test ran the clock 100 times too fast to reach a disk timeout, and a host that stood still for 0.15 seconds looked to the network like a
client that was silent for 15. A pause put in on purpose gave the same failure every time; at 10 times too fast it no longer does. The
comparison of the browser port with the image stopped at `owner`, which compared two whole answers of the status and so also the uptime, 4770
and 4771 seconds. Parley's test of the redacted instance name read the short status, which does not have that field. Three more checks
still described 1.1.1 when the version was first committed (the number of tools, the arguments of the deployment script, and its stand-in for
a machine, which had no drafts), because the unit tests had not been run on it before.

Token totals of the whole iteration were not measured.

## Iteration 17: the review status, checked against the review

Every row of [`docs/REVIEW_STATUS.md`](../docs/REVIEW_STATUS.md) was compared with what the review asks for. Nine gaps were closed (R-13 to
R-21). All evidence is from the build and from emulation; the image of this iteration has not run on hardware.

- **Visible source tokens (`o200k_base`):** 14,157 to 14,252 in the two changed policy modules, 41,673 to 41,949 in the three changed modules of the
  browser port, 171,891 to 172,806 in five assembly files.
- **Lean for Linux is pinned** (M-24). Two programs computed the digest of its 5,916 libraries and modules, one from the unpacked files and one
  from the archive. They agree. Nothing was run on Linux. No BAIFAI source changed for this. The first full run of the unit tests failed: a test
  wants every platform to list all tools. It now names this one exception, and another test shows that such a platform builds nothing.
- **Provider totals:** not measured.

Attempts that failed:

- **278 tests passed while a setting that was answered as `durable` was lost at the next restart.** The tests asked whether a commit
  reaches the disk, not whether everything the interface changes is part of a commit. With the fix taken out again, the new test fails.
- **The first certificate test passed for the wrong reason.** Its test CA left out the key identifiers, so Python refused every
  certificate, good or bad. The test now names the reason it expects.
- **The browser port failed two of the new tests.** One read a register the port did not show, and one looked for refusals in the list
  of changes, where the port does not keep them. The port itself was right.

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
