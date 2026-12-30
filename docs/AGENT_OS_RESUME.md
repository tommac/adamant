# Work record: the plan of 30 December 2026

*Working file of the branch `agent-os` (from `origin/main` `f47e395`, with `task-lineage` merged). Tom gave the plan
`Adamant-OS-Plan-2026-12-30.pdf` to implement in full, in BAIFAI. It lifts the pause of step A2. Nothing here is pushed, released or live.*

## Order

0 baseline and merge · 1 identity (section 19) · 2 effects: budgets, conditions, orders, branches, handoff (sections 5 to 9), both stories of
section 15 on Parley · 3 the same on ARM64, with the native byte backend `BFC-NATIVE-BYTES-019` (section 11) · 4 native development, compiler
isolation, tools in BAIFAI (sections 10, 12) · 5 three nodes, placement (sections 13, 14) · evidence (sections 16, 17, 20).

Needs Tom's own yes when it is reached: money (AWS), a release, publishing, live machines. Needs time or outsiders: 30 days unattended, an
outside review of the cryptography.

## Decisions for step 2 (rows of the table of tasks, 512 bytes, 64 places)

| Offset | Field |
|---:|---|
| 0 number, 8 maker, 16 root, 24 word, 32 expiry, 40 depth, 48 made at, 56 path (8 + 48), 112 live | as before |
| 120 | assignment: the number of the seal that acts as this task now. A handoff gives the task a new seal and number; the old one is not found any more |
| 128 | chain of its own journal (32) |
| 160 / 200 / 240 / 280 | five numbers each: left, spent, reserved, given. Order: seals, writes, bytes, orders, amount. -1 = no limit |
| 320 | `write`: path below which it may write (8 + 48) |
| 376 | `order`: path of the recipients (8 + 48), 432 largest amount, 440 unit (8) |
| 448 | `for` (8 + 48) |
| 504 | generation of the assignment, from 1 |

- **Balance:** for a root and a dimension, the sum of left, spent and reserved over its live tasks is what it was given (`given` of the root).
  Ending a task moves its left, spent and reserved to the nearest live maker, so the sum stays. Reservations of an ended task belong to that maker.
- `jot` charges: the entry, the charge and the change become durable in one step. `commit_bank`, `reserve` and `task_add` have "can pay" as a
  precondition, and what calls them asks first and answers `budget_spent`.
- The seal's number is looked up as an assignment and becomes the task's number, so drafts, journal and budget stay with the task.

## Building

`B=~/code/adamant-1.2.0-authorization/target/baifai-main` (pinned BAIFAI `7f9f62c`): `make tasks|parley|parley-check BAIFAI_ROOT=$B`. For
`wasm/gate.py`, `wasm/build.py`, `wasm/tests/authorization.py`: `BAIFAI_ROOT=$B BAIFAI_BIN=$B/target/release/baifai`.
