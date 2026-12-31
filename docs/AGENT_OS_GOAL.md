# Goal: tasks that answer for what they do

*Set on 25 December 2026. State of 31 December 2026: M1 to M4 run on the ARM64 image in a virtual machine. No release has them, and nothing here was measured on Graviton.*

Adamant should answer three questions about every effect of an agent, and of every agent that it started:

| | Question | What the kernel guarantees |
|---|---|---|
| 1 | **May I?** | Every effect carries proof that its action, arguments, amount, time and chain of delegation are within what the operator approved. |
| 2 | **What if?** | A task can branch everything it governs. An external effect is held back, compensated, or marked as one that can't be undone. |
| 3 | **How much?** | A child or branch gets a part of its maker's budget, never a copy. An effect reserves before it runs and settles afterwards. |

All three hang on one object, the **task**, and on one path that no effect can go around. The source is the report *The Top Three Missing
Operating-System Primitives for AI Agents* (25 December 2026). Its order of work is kept: lineage first, branches late. How it is built
is in [the design](AGENT_OS_DESIGN.md).

## Milestones

A milestone is reached when its acceptance test passes on the paths it names. One descendant with more authority than its maker, one
branch that doubles an effect, or one restart that gives back spent budget refutes the guarantee.

| | Target | Acceptance test | State |
|---|---|---|---|
| **M1** | Lasting task identity, parentage, records of delegation, journal heads, roots only from outside | Random delegations and restarts keep the parentage and make no unauthorized root | Written and tested in Parley and on the image, where a task and its seal outlive a restart. In the browser build they end when the page is reloaded |
| **M2** | Conditions on arguments, revocation of one subtree, budgets with several dimensions | Changed arguments, old tokens, forks, retry storms and crashes are refused or bounded | Written and tested in Parley and on the image (`test_parts`, `test_credentials`). A tab makes plain seals only |
| **M3** | Effects outside as signed orders with a number, a key of the caller, receipts, and a state for "outcome unknown" | A crash around the submission never repeats an effect silently and never claims a rollback that did not happen | Written and tested in Parley and on the image, with a power cut at every step of a purchase (`test_stories`). The browser build refuses orders, because it would forget them |
| **M4** | Branches of files and records that can be tried before a maker adopts or drops them. The report also asks for process and model state; the machine runs no model and has none | Of three branches one is adopted, the others leave only what they spent and their journal; branches share neither authority nor budget. One branch breaks a page, and a record that a service needs: both fail when they are tried in it, while every request outside it gets the published bytes and records, during the trial and after the branch is dropped. A sibling, a stranger and a request without a seal can't tell the branch from a number that never existed. A service tried in a branch changes no published record. An adoption that names the tried state is refused after the branch or the published state has changed | Written and tested in Parley and on the image (`test_stories`, `test_calls`). A model of another provider has taken over after durable steps ([results](../evolution/studies/interfaces/RESULTS.md)) |
| **M5** | Target hardware, fuzzing, measured cost, independent attempts to go around the path | Results on Graviton, not inferred from emulation | Open. The cost is measured on a Mac only |

## Where Adamant stood

The report describes an older Adamant in one point. It calls the tag of a seal a 64-bit structural mix. Since 1.2.0 the tag is
HMAC-SHA-256 cut to 128 bits, a seal can expire and be limited to a path, drafts belong to their author, and a build stops if a
privileged action can be reached without the kernel's decision. What 1.2.0 lacks is what M1 is about: it forgets who made a seal, and it
can only end all seals at once.

## M1, the part that exists

A task is the holder of a seal. Its number is the principal that acts, its maker is the principal that minted the seal, and its root is
the first seal on the way up to the owner. Only the owner makes roots. The rules are in [`kernel/tasks.bfc`](../kernel/tasks.bfc), the
table in [`wasm/lineage.bfc`](../wasm/lineage.bfc).

- **A seal alone is not enough.** The machine keeps a table of tasks. A seal that is not in it, or whose way up to the owner is broken
  anywhere, is refused, however good its tag is.
- **`list_caps`** shows a caller the tasks made from its own, with maker, root, rights and expiry. The owner sees all.
- **`revoke_cap`** ends one task and everything made from it. A task can end itself and what was made from it, never its maker or a
  sibling. The answer for a stranger's number is the same as for one that never existed.
- **Nothing brings a task back.** The table is not part of the volume, so neither a rollback nor a restored snapshot changes it. A process
  that is running takes it over before its next answer, also while it has drafts.
- **Bounds:** 64 live tasks, 16 steps from the owner. Past them minting is refused.
- **What lasts is written down.** `journal` shows a task the durable steps of itself and of what was made from it: when, who, what, with
  which result and at what cost. The entry becomes durable together with its step, so no crash separates them, and no rollback or
  restored snapshot removes it. The newest 256 stay, chained by HMAC-SHA-256 over all there ever were, with a head for each task.
  The code is in [`wasm/journal.bfc`](../wasm/journal.bfc).
- **`for`** says who asked the owner for a task, in up to 48 characters. Only the owner can state it.

| Claim | Evidence |
|---|---|
| The kernel admits a task only with no more rights, trees or time than its maker, with a new number, and within the bounds | Proven for every input by BAIFAI's strict gate (`make tasks`) |
| No call reaches minting, ending or listing without the kernel's decision; no call writes a task that was not admitted, or ends one that the caller does not govern | Proven by [`wasm/gate.py`](../wasm/gate.py), function by function, with the limits that file states |
| Makers, roots and endings survive restarts, races for the disk and restored snapshots | Tested in Parley against a model: `lineage`, `tasks`, `full` and `old` in [`parley/check.bfc`](../parley/check.bfc) |
| Every function that makes something last writes a journal entry | Read off the source by `wasm/gate.py`, not proven: it checks that the function calls the journal, not on which of its branches |
| Each durable step has exactly its entries, and a killed process never loses the entry of a mint or ending that was answered | Tested in Parley: `lineage` compares the count after each of 400 random steps, `mints` kills or fails the disk at every step of three mints and an ending, `journal` and `long` cover who may read what, and more than 256 entries |
| The machine code of these rules matches their source | **Not shown.** The Lean proofs cover the rules for access, storage and network, not `kernel/tasks.bfc` and `kernel/nodes.bfc`. BAIFAI's own backend compiles these two, and nothing has proven that backend. |

### Still open in M1

1. **Refusals are not in the journal.** They are in the audit log, which is part of the volume and loses at a restart what no commit has
   stored.

## M2 and M3, the parts that exist

- **Budgets.** Every task has six numbers: seals, writes, bytes, orders, amount, steps. A maker gives from its own, a durable step takes some,
  and what is left comes back when the task ends. So one task can no longer fill the table of tasks for everybody else.
- **Conditions.** A seal can carry a path below which alone it writes, and one that names the recipients of its orders, the largest amount and the unit.
- **Orders.** The machine sends nothing. It signs a voucher that names task, id, recipient, amount and end, and holds the amount until the
  recipient's own signed receipt, or the owner, says how it ended. The same id with other arguments is refused. The same id with the same
  arguments gives the same voucher again. An order without an answer stays unknown and keeps its amount.

| Claim | Evidence |
|---|---|
| What the live tasks of a root have left, spent and hold for orders adds up to what the owner gave | Proven for each rule by the strict gate (`make tasks`); compared after each of 100 random steps, each from a new start, by `lineage` and `market` in `parley/check.bfc` |
| No order is written without its amount held, for a recipient that the maker's place names in the committed records, with an id that the task has not used | Proven by `wasm/gate.py` |
| No order ends without a receipt signed by the recipient's key, or the owner's word | Proven by `wasm/gate.py`, up to what `ed_ok` says about a signature; `receipts` tries wrong keys, ends, amounts and orders |
| A process that is killed at any step around an order leaves no signature without its order, and a retry never makes a second one | `buys` in `parley/check.bfc` kills or fails the disk at the steps of an order; `rush` has six processes order at once with one allowance: one order |

### Still open in M2 and M3

1. **No service checks vouchers yet.** The receivers in the tests are written for them.
2. **The recipient's key is a record.** Whoever can write below the path that a seal names for its recipients decides who can be paid. A task that
   places orders never can.
3. **An allowance has one unit**, and the machine converts nothing.

`steps` are milliseconds of the workbench, on this machine or on one that works for it.

## M4 and handoff, the parts that exist

- **Branches.** A task works on its own copy of the published files and records. Its maker tries requests in it, runs the checks of the goal and adopts
  exactly the version that was checked, or drops it.
- **Handoff.** A task gets a new seal for the next agent, and the old one ends in every process. One answer tells the next agent the goal, the state of
  its inputs, the last checkpoint, orders whose end is unknown, and what to do next.

| Claim | Evidence |
|---|---|
| Nothing is adopted unless the caller stands above the branch and may commit, version and generation are those that were named, the caller could write every changed name itself, the pinned inputs are the same and every check passes | Proven by [`wasm/gate.py`](../wasm/gate.py) that these are asked before the adoption; `wasm/tests/authorization.py` takes each away and the gate refuses it |
| An adoption is there as a whole with its receipt, or not at all, and asked again it happens once | `adopts` and `shops` in [`parley/check.bfc`](../parley/check.bfc) kill or fail the disk at the steps of an adoption |
| A sibling and a stranger can't tell a branch from a number that never existed | `branches` asks both with every operation |
| A branch that breaks a page and the record of a service fails its checks, and everybody outside keeps the published ones, during the trial and after the branch is dropped. A service that runs in a branch changes no published record | `serves` |
| Branches agree with a model that knows nothing of the machine's tables | `trials`: random steps over several branches, compared after each |
| The agent can be replaced after a durable step, and the old one can do nothing more | `handoff`, and `shop`, where a fourth agent takes over from three |

### Still open in M4

1. **A commit of anybody moves the base.** So do a reserved version number, a restored snapshot and a restart. A branch then has to `rebase` before it goes
   on, also when none of its names changed.
## Next

1. **Graviton.** Everything above ran in a virtual machine and in an emulator. The operator decides about the cost of a server.
2. **Somebody who has not seen this work tries to go around the rules.** The planted faults of [the study](../evolution/studies/interfaces/RESULTS.md) test the checks of modules, not the machine.
3. **Thirty days without a hand.** No test here ran longer than some minutes.

## What this will not claim

- That the kernel understood what the operator meant. It checks conditions that somebody approved.
- That a remote effect was undone, or that a retry is safe, when the answer was lost. That stays "unknown" until the service says.
- A hard limit on the price of a service that tells its price afterwards.
- That revoking a seal takes back what its holder has already read.
- Anything about hardware from a result in an emulator.
