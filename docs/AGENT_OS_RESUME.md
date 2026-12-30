# Work record: the plan of 30 December 2026

*Working file of the branch `agent-os` (from `origin/main` `f47e395`, with `task-lineage` merged). Tom gave the plan
`Adamant-OS-Plan-2026-12-30.pdf` to implement in full, in BAIFAI. It lifts the pause of step A2. Nothing here is pushed, released or live.*

## Order

0 baseline and merge · 1 identity (section 19) · 2 effects: budgets, conditions, orders, branches, handoff (sections 5 to 9), both stories of
section 15 on Parley · 3 the same on ARM64, with the native byte backend `BFC-NATIVE-BYTES-019` (section 11) · 4 native development, compiler
isolation, tools in BAIFAI (sections 10, 12) · 5 three nodes, placement (sections 13, 14) · evidence (sections 16, 17, 20).

Needs Tom's own yes when it is reached: money (AWS), a release, publishing, live machines. Needs time or outsiders: 30 days unattended, an
outside review of the cryptography.

## Decisions for step 2 (rows of the table of tasks, 576 bytes, 64 places = 36,864)

| Offset | Field |
|---:|---|
| 0 number, 8 maker, 16 root, 24 word, 32 expiry, 40 depth, 48 made at, 56 path (8 + 48), 112 live | as before |
| 120 | assignment: the number of the seal that acts as this task now. A handoff gives the task a new seal and number; the old one is not found any more |
| 128 | chain of its own journal (32) |
| 160 / 208 / 256 / 304 | six numbers each: left, spent, held, given. Order: seals, writes, bytes, orders, amount, steps. -1 = no limit |
| 352 | `write`: path below which it may write (8 + 48) |
| 408 | `order`: path of the recipients (8 + 48), 464 largest amount, 472 unit (8) |
| 480 | `for` (8 + 48) |
| 536 | generation of the assignment, from 1 |
| 544 | MAC of the row (32) |

- **Balance:** for a root and a dimension, the sum of left, spent and held over its live tasks is what it was given (`given` of the root).
  Ending a task moves its left, spent and held to the nearest live maker, so the sum stays. What an ended task held belongs to that maker.
- `jot` charges: the entry, the charge and the change become durable in one step. `commit_bank`, `reserve` and `task_add` have "can pay" as a
  precondition, and what calls them asks first and answers `budget_spent`.
- The seal's number is looked up as an assignment and becomes the task's number, so drafts, journal and budget stay with the task.

## Building

`B=~/code/adamant-1.2.0-authorization/target/baifai-main` (pinned BAIFAI `7f9f62c`): `make tasks|parley|parley-check BAIFAI_ROOT=$B`. For
`wasm/gate.py`, `wasm/build.py`, `wasm/tests/authorization.py`: `BAIFAI_ROOT=$B BAIFAI_BIN=$B/target/release/baifai`.

## State, 30 December 2026

- Merge `48ee63b`: strict gate of `kernel/tasks.bfc` passes, `make parley-check` 36 of 36 groups, `wasm/gate.py` 84 functions and 29 actions.
- **Speed against 1.2.0 missed two limits** (`target/speed/speed4.py`, 40 fresh processes a build and state, load 11 to 17): reads 1.07 to 1.08
  (limit 1.05), commits on an empty machine 1.13 (limit 1.10), on a full one 1.05; a seal on a full machine 1.04 times an empty one (limit 1.5).
  An older harness with one process a build said 1.9 for reads: macOS had put that process on a slow core. Do not use it.
- Profile: 46% of a read is `mark` copying table and journal; 15% of a commit is SHA-256 over all of both.
- **Repair, in the same change as the new rows:** `keep` compares without copying. A row ends in its own MAC, so a step hashes
  only rows it changed. The MAC of a record covers head, the MACs of the rows and the 72 bytes before the journal's entries; loading checks every row
  and the whole chain (`jrn_whole`; its key is HMAC(root, "ADAMANT-KEY-AUD" 00)).
