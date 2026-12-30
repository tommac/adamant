# Design: tasks, budgets, orders and branches

*26 December 2026. It adjusts the proposal "Adamant Agent-Task Kernel Design and Milestone Plan" to the machine as it is. The
[goal](AGENT_OS_GOAL.md) has the milestones and what is reached. A part below that is not reached yet is marked "planned".
"Trying a branch" was added on 28 December 2026. Budgets, conditions and orders are as built on 30 December 2026.*

## Principles

1. **A task is the holder of a seal.** There is no second credential. A seal acts only while the table of tasks has it, live, with a
   live way up to the owner.
2. **A child is never more than its maker**, in rights, trees, path, time, budget or conditions. The kernel's rules say so for each
   field on its own, and the strict gate proves them.
3. **A budget is divided, never copied.** What a child gets, its maker no longer has.
4. **Nothing lasts without a decision, a charge and an entry**, and the four become durable in one step.
5. **What may have happened outside is never reported as undone.** "Unknown" is a state of its own.
6. **The machine limits only what it can see and refuse.**

## Where it lives

The rules are integer functions in `kernel/tasks.bfc`. The state is three values of the machine beside the volume, in `wasm/lineage.bfc`
(the table of tasks), `wasm/journal.bfc` (the journal) and `wasm/orders.bfc` (the orders). They are outside the volume, so neither a
rollback nor a restored snapshot changes them. Parley and the browser build share this code, but only Parley stores them: a page that is
reloaded starts with no seals and an empty journal, and it places no orders at all, because it would forget them. The ARM64 image does not have this code, and neither do the machines that run it.

Parley keeps them in its record: `disk.<record>` is a small head with the table, the journal and the orders, and after it the disk image,
or the name of the record that holds the image when only the head has changed. Each row of the table and of the orders ends in its own
MAC, and the head has one over the sizes and all of them, so a step works out only what it changed. One rename puts a record in force, for the change, its charge
and its entry together. That is why an effect inside the machine needs no states such as "prepared" or "executing": there is no moment
in which one of them exists without the others.

### A task

| Offset | Field | |
|---:|---|---|
| 0 | number, maker, root | 8 bytes each. The owner is 1; numbers only grow |
| 24 | capability word, expiry | as the seal states them |
| 40 | depth, made at | steps from the owner, at most 16; uptime |
| 56 | path | length and 48 bytes, for a limited seal |
| 112 | live | 0 = ended |
| 120 | assignment | number of the seal that acts for this task now, see "Handing a task on" |
| 128 | journal head | 32 bytes, the chain over the entries of this task |
| 160, 208, 256, 304 | left, spent, held, given | six numbers each, see below |
| 352 | `write` | a path below which it may write, length and 48 bytes |
| 408 | `order` | path of the recipients, largest amount of one order (464), unit (472) |
| 480 | `for` | who asked the owner for it; roots only |
| 536 | generation of the assignment | from 1 |
| 544 | reserved | 64 bytes, zero |
| 608 | MAC of the row | 32 bytes |

640 bytes a task, 64 tasks. The last 8 places are the owner's, so nobody can lock the owner out.

### The journal

One entry for each durable step: number, time, task, root, action, what it was about, its cost in the six dimensions, and the text that
the audit log has. Each entry is chained to the one before it with HMAC-SHA-256, and a second time to the one before it of the same
task. The newest 256 stay. The chain covers all of them, so an entry that is missing or changed is noticed as long as the head is
right. A task can read the entries of itself and of what was made from it.

One call is one durable step, however many things it makes last: when a commit also has to reserve record versions, the reservation has
an entry of its own, and only one of the two counts as a write.

The audit log stays as it is. It is part of the volume, has refusals too, and loses at a restart what no commit has stored.

## Budgets

Six numbers for each task say what is **left**, and six each what it **spent**, what is **held** for its orders, and what it was **given**:

| | Counts | Comes back |
|---|---|---|
| `seals` | places in the table for tasks made from it | when that task ends |
| `writes` | durable steps | no |
| `bytes` | content made durable: files, values, copies in snapshots | no |
| `orders` | orders placed outside | only if the order is void |
| `amount` | the sum of their amounts, in the unit that the owner named | what a receipt did not charge, or all of a void order |
| `steps` | bounded steps of a pure function that runs for the task | no |

Time is a budget already: the expiry of the seal, which a maker can't exceed.

- Making a task moves its part out of its maker's numbers. Ending it, or its expiry, moves what is left to the nearest live maker.
- A number can be "no limit". Only somebody without a limit can give no limit.
- Reads cost nothing. A read takes 0.4 ms, a durable write about 11, so counting reads durably would make them over 25 times slower.
- Tokens, processor time and network traffic are not in the list. Parley runs no model and opens no connection. It can't see them,
  and a limit that nobody enforces would be a false claim.
- Whoever makes something last pays for it. Ending a task is free, so an empty budget never blocks a revocation.

**Invariant:** for each root and dimension, what is left, spent and held in its live tasks is what the owner gave it. An ended task leaves
its three numbers to the nearest live maker, so the sum stays.

## Conditions

- `write` is a path. The task reads what its seal opens and writes only below that path.
- `order` names a path of `/kv` for recipients, the largest amount of one order, and the unit. A task whose seal could write a
  recipient itself can't have it.

A condition is a field with an order of its own, "not more than the maker's". There are no named policies and no policy language, so
nothing has to be interpreted when a call is decided.

## Orders: effects that leave the machine

The machine has no connection to other services and needs none. What leaves it is a signed text: "order 7 of this machine, for this
recipient, at most this amount, valid until then". A service that takes orders checks the signature and refuses a number it has seen.
[`kernel/tasks.bfc`](../kernel/tasks.bfc) decides (`order_admit`, `order_next`, `hold_rest`), [`wasm/orders.bfc`](../wasm/orders.bfc) does it.

- **The agent never types the recipient.** It names a record below the path that its maker set, and the machine reads the record's last
  committed value. No task that places orders can write such a record. Text from a web page can't become a recipient.
- **The amount is held and the order stored before the signature leaves the machine**, in one step with the journal entry.
- **The caller gives each order an id.** The same id with the same arguments returns the same order with the same bytes, because nothing
  random is in the signature. The same id with other arguments is refused, also after the order has ended.
- **States:** unknown (signed, nothing certain heard), settled, void. Only the last two end the hold, and they stay.
- **Two things can end an order:** a receipt signed with the key that the recipient's record names, which binds the exact text of the
  order, or the word of the owner. **A maker that is itself a task can't.** An earlier version of this page let it, but then it could call
  an order void that was carried out, get the amount back and spend it again.
- **When the task ends first,** its unknown orders and what is held for them pass to the nearest live maker. Nothing is freed by dying.
- **To undo an order takes another order.** The first one stays, with its receipt.

The signed text of a receipt names the SHA-256 of the order's text, the state and what was charged, so it fits no other order. Both kinds
start with a name of their own and a zero byte (`ADAMANT-ORDER-v1`, `ADAMANT-RECEIPT-v1`), so neither passes as the other or as an
attestation.

The table has 64 orders of 512 bytes. A place is free again only when its order has ended and its task is gone, so an id can't be used
twice while anybody could still ask about it. With 64 unknown orders the next one is refused.

This works for services that check orders. For all others the machine can't promise "at most once", and does not: the order stays unknown,
what it holds stays held, and nobody but the owner can say how it ended.

## Branches (planned)

A branch is a task whose changes to files and records are drafts of its own, also after a restart. Its maker sees them, and adopts all of
them in one commit or ends the task, which drops them. A commit checks that nobody else changed the same names meanwhile, as it does
now. A branch has no orders unless its maker gave it some of its own, so two branches can't double one.

### Trying a branch (planned)

A branch can be used before it is adopted. A tool call or a request for a page names the branch by its number, beside the caller's seal,
and is answered as if the branch had been adopted: what it changed as it is in the branch, what it deleted as missing, and everything
else as published at that moment.

- **Who may.** The branch itself and the tasks above it, up to the owner. Anybody else, and a request without a seal, gets the answer
  for a number that never existed. No link, cookie or setting leads a visitor into a branch.
- **With which rights.** Those of the branch, also when its maker asks. A trial never shows or does more than the branch could. A
  service that needs a record which the branch can't reach is refused in the trial, even if it would run for a visitor.
- **What a service writes.** Only drafts of the branch, and the branch pays for them. They are changes like any other: the maker sees
  them before it adopts, and one alone can be dropped. What nobody drops is published with the branch.
- **What can't be tried.** A new service or a setting. They have no drafts, so a trial uses the ones in force.
- **What the answer adds.** The number of the branch, its version after the trial, and the generation of the published state. No cache
  may keep the answer.
- **From trial to adoption.** A trial holds for the state it ran on. The maker can name that version and generation when it adopts, and
  the commit is refused if either has changed. Without them it adopts what is there, as now.

A trial shows what the tried requests did. It does not show that the branch is right.

## What the proposal had and this has not

| Proposal | Instead, because |
|---|---|
| 256 grant records with bearer secrets | The seal is the grant. Its tag has been HMAC-SHA-256 since 1.2.0 |
| Journal states for every effect | One atomic rename, see above |
| 1,024 labels for the origin of data | The machine fills in the one text that matters, the recipient. Labels would have to follow a text through a model, which nobody can check |
| Budgets for tokens, sockets, memory, processor | The machine can't see them |
| A gateway for remote calls | Signed orders |
| A switch that turns enforcement off for old clients | It would be a way around it |
| Error `410` for an ended task | It tells a stranger that the task existed. The answer stays `401`, or `404` for its number |
| Replay of model sessions, a new ACP version | The machine runs no model, and Parley has no ACP |

## What it does not protect from

- **Whoever can read Parley's state directory is the owner.** On one's own computer this stops an agent that is confused, or that has
  only a seal. It does not stop a program that attacks the user's account. That needs a user account or a machine of its own.
- An agent that decides badly within its limits.
- An older copy of the whole state directory put back in its place.
