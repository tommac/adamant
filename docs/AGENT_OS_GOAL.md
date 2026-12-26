# Goal: tasks that answer for what they do

*Set on 25 December 2026. Work in progress; the state of each milestone is below.*

Adamant should answer three questions about every effect of an agent, and of every agent that it started:

| | Question | What the kernel guarantees |
|---|---|---|
| 1 | **May I?** | Every effect carries proof that its action, arguments, amount, time and chain of delegation are within what the operator approved. |
| 2 | **What if?** | A task can branch everything it governs. An external effect is held back, compensated, or marked as one that can't be undone. |
| 3 | **How much?** | A child or branch gets a part of its maker's budget, never a copy. An effect reserves before it runs and settles afterwards. |

All three hang on one object, the **task**, and on one path that no effect can go around. The source is the report *The Top Three Missing
Operating-System Primitives for AI Agents* (25 December 2026). Its order of work is kept: lineage first, branches of whole sessions late.

## Milestones

A milestone is reached when its acceptance test passes on the paths it names. One descendant with more authority than its maker, one
branch that doubles an effect, or one restart that gives back spent budget refutes the guarantee.

| | Target | Acceptance test | State |
|---|---|---|---|
| **M1** | Lasting task identity, parentage, records of delegation, journal heads, roots only from outside | Random delegations and restarts keep the parentage and make no unauthorized root | Lineage done in Parley and in the browser build's code. Journal heads and the ARM64 image are open. |
| **M2** | Conditions on arguments, revocation of one subtree, budgets with several dimensions | Changed arguments, old tokens, forks, retry storms and crashes are refused or bounded | Revocation of a subtree done with M1. The rest is open. |
| **M3** | Remote effects with descriptors, idempotency keys, receipts, and a state for "outcome unknown" | A crash around the submission never repeats an effect silently and never claims a rollback that did not happen | Open |
| **M4** | Branches of process, model and session state together with files, records and services | Replays are equivalent in what was observed; branches share neither authority nor budget | Open |
| **M5** | Target hardware, fuzzing, measured cost, independent attempts to go around the path | Results on Graviton, not inferred from emulation | Open |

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
  that is running takes it over before its next answer, also while it has uncommitted records.
- **Bounds:** 64 live tasks, 16 steps from the owner. Past them minting is refused.

| Claim | Evidence |
|---|---|
| The kernel admits a task only with no more rights, trees or time than its maker, with a new number, and within the bounds | Proven for every input by BAIFAI's strict gate (`make tasks`) |
| No call reaches minting, ending or listing without the kernel's decision; no call writes a task that was not admitted, or ends one that the caller does not govern | Proven by [`wasm/gate.py`](../wasm/gate.py), function by function, with the limits that file states |
| Makers, roots and endings survive restarts, races for the disk and restored snapshots | Tested in Parley against a model: `lineage`, `tasks`, `full` and `old` in [`parley/check.bfc`](../parley/check.bfc) |
| The machine code of these rules matches their source | **Not shown.** The Lean proofs cover the ARM64 image, which does not contain them. |

### Still open in M1

1. **A journal for each task.** The machine has one audit chain. An entry names its principal, but making or ending a seal does not make
   the entry last: until the next commit, a restart loses it. 1.2.0 does the same. The seal itself and its ending do last.
2. **The ARM64 image.** It still has only `revoke_all`, and it ends every seal at a restart.
3. **One task can take every place.** A task that may make seals can fill the table, and then nobody else can make one until the owner ends
   it. Only a budget (M2) prevents that.
4. **The first requester.** A task records its maker, not the person or program that the owner acted for.

## Next: M2

In this order, each with its attack before its happy path:

1. **Budgets.** Give each task a vector: calls, bytes written, commits, seconds. Making a task moves a part of the maker's vector to it;
   ending it returns what is left. An operation reserves before it runs. Test: random forks, crashes and retries, and the sum over a
   subtree never exceeds what its root was given.
2. **Conditions on arguments.** A seal states what an operation may be called with, such as the keys, the largest value, how often and
   until when. Test: a request changed after its approval is refused.
3. **Both in the same table**, so that a revocation, a budget and a condition are read in one step and can't disagree.

## What this will not claim

- That the kernel understood what the operator meant. It checks conditions that somebody approved.
- That a remote effect was undone, or that a retry is safe, when the answer was lost. That stays "unknown" until the service says.
- A hard limit on the price of a service that tells its price afterwards.
- That revoking a seal takes back what its holder has already read.
- Anything about hardware from a result in an emulator.
