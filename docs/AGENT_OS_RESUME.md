# Resume note: tasks, budgets, orders and branches

*Paused on 26 December 2026. In the common work order this is step A2. It goes on when BAIFAI 0.4 is on `main`. Delete this file when the work
goes on.*

The approved plan has steps 0 to 6. [The design](AGENT_OS_DESIGN.md) has their content, [the goal](AGENT_OS_GOAL.md) the acceptance tests.
Nothing of this branch is merged, pushed, released or live.

| Step | State |
|---|---|
| 0. Design, merge of `main`, repair of `tools/audit_reachability.py` | Done, `bf5a429` |
| 1. A small record and a journal that lasts | Written. Open: the four points below |
| 2. Budgets | Rules drafted below, nothing in the tree |
| 3. Conditions, 4. orders, 5. branches, 6. the whole story and an attack | Not started |

## To finish step 1

1. `make parley-check` as a whole. The last change, `pack_regs` in `wasm/hal.bfc` and `wasm/http.bfc`, came after the last run of its groups.
   Then `wasm/tests/authorization.py`, for the same reason. The gate itself has run on the last sources, as part of `wasm/build.py`.
2. Speed. `target/logs/speed2.py` compares 1.2.0 (`target/logs/parley-base`) with this build in turns, on an empty and on a full machine with
   eight snapshots. It has never run, so expect to repair it. Limits: reads within 5%, commits within 10% of 1.2.0, and a seal on the full
   machine at most 1.5 times as long as on the empty one. If they can't be kept, stop and ask Tom. Needs a quiet Mac.
3. `tests/test_coverage.py` fails: 223 functions in the sources, 215 in the image that lies in `target/adamant`. That one was copied from
   `~/code/adamant-1.2.0-authorization`, from before `kernel/tasks.bfc` with its 8 functions. Build the image here and run the test again.
4. Put the speeds into iteration 24 of `evolution/ADAMANT_ITERATIONS.md` and remove its "Not finished" part.

Then take in the branch `silent-names`. It changes `parley/check.bfc` too and conflicts with this one. All Parley changes belong to this work.

## Building

`B=~/code/adamant-1.2.0-authorization/target/baifai-main` is the pinned BAIFAI (`7f9f62c`). `make parley BAIFAI_ROOT=$B`,
`make parley-check BAIFAI_ROOT=$B`, `make tasks BAIFAI_ROOT=$B`. For `wasm/gate.py`, `wasm/build.py` and `wasm/tests/authorization.py` set
`BAIFAI_ROOT=$B` and `BAIFAI_BIN=$B/target/release/baifai`. Helpers that git does not have, in `target/tasks/`: `fixall.py` removes surplus closing brackets,
`b.sh GROUP...` builds Parley and runs test groups, `mut2.py` makes the 15 breaks, `web.sh` builds and tests the browser version, `why.py NAME`
shows the prover's full answer.

## Step 2, what is decided

- Five numbers a task at offset 160 of its row: seals, writes, bytes, orders, amount. They say what is left; -1 is no limit.
- `commit_bank` gets the charge as a precondition. `commit` and the restore of a snapshot ask before they call it, `reserve` and `task_add`
  the same. `reserve` has to get the caller as `Au`; today it reads register 976.
- One call pays for one write, however often it stores (`writes`, `wrote` in `wasm/hal.bfc`). `lasting` in `wasm/journal.bfc` counts the bytes.
- Places are never without limit, except for the owner. A task that gets no number from a maker without limits has 8; from others it has 0.
- The last 8 of the 64 places are for the owner, so no task can keep the owner from making one.

Draft of the rules. The strict gate ran once over them and a fifth function, which put five answers into one. It refused only that one, so ask the
five conditions one by one. Without it the gate has not run yet, and the tests of these four have not either.

```
; --- budgets: what a task has left of something -------------------------------------------------
; -1 = no limit, otherwise 0 to 2^53 - 1, which every JSON reader keeps exactly. What a maker gives it no longer has.
fn left_ok(I)->B:(if (== $0 -1) true (if (>= $0 0) (<= $0 9007199254740991) false))
; What is left of $0 after $1 went to a child or was spent, or -2: there is not that much. Only from no limit comes no limit.
fn left_after(I I)->I
  ! (if (== $ret -2) true (if (== $0 -1) (== $ret -1) (& (>= $ret 0) (>= $1 0) (<= $ret $0) (== (w+ $ret $1) $0)))):
  (if (@left_ok $0) (if (@left_ok $1) (if (== $0 -1) -1 (if (== $1 -1) -2 (if (<= $1 $0) (w- $0 $1) -2))) -2) -2)
; What a maker with $0 has when $1 comes back from a task that ended. Never more than both together.
fn left_back(I I)->I
  ! (if (== $0 -1) (== $ret -1) (if (& (>= $0 0) (>= $1 0) (<= $0 9007199254740991) (<= $1 9007199254740991)) (& (>= $ret $0) (<= $ret (w+ $0 $1)) (<= $ret 9007199254740991)) (== $ret $0))):
  (if (== $0 -1) -1 (if (& (>= $0 0) (<= $0 9007199254740991)) (if (& (>= $1 0) (<= $1 9007199254740991)) (if (<= $1 (w- 9007199254740991 $0)) (w+ $0 $1) 9007199254740991) $0) $0))
; Places: somebody other than the owner ($0) never takes one of the last 8, so the owner can always make a task. $1 = tasks that stay in the table
fn task_place(I I)->B ! (if $ret (if (== $0 1) (< $1 64) (< $1 56)) true):(if (>= $1 0) (if (== $0 1) (< $1 64) (< $1 56)) false)
```
