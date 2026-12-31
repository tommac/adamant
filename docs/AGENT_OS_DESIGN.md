# Design: tasks, budgets, orders and branches

*26 December 2026. It adjusts the proposal "Adamant Agent-Task Kernel Design and Milestone Plan" to the machine as it is. The
[goal](AGENT_OS_GOAL.md) has the milestones and what is reached.
Everything is as built on 30 December 2026.*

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

The rules are integer functions in `kernel/tasks.bfc`. The state is four values of the machine beside the volume, in `wasm/lineage.bfc`
(the table of tasks), `wasm/journal.bfc` (the journal), `wasm/orders.bfc` (the orders) and `wasm/papers.bfc` (goals, checkpoints, branches, receipts, accepted modules, last answers of services). They are outside the volume, so neither a
rollback nor a restored snapshot changes them. The ARM64 image, Parley and the browser build share this code. The browser build does not store them: a page that is
reloaded starts with no seals and an empty journal, and it has no orders, goals or branches at all, because it would forget them. The released
image 1.2.1, and the machines that run it, do not have this code yet.

The image keeps them in its two head areas on the disk ([`bare/store.bfc`](../bare/store.bfc)), which it writes by turns.

Parley keeps them in its record: `disk.<record>` is a small head with the table, the journal, the orders and the papers, and after it the disk image,
or the name of the record that holds the image when only the head has changed. Each row of the table and of the orders, and each paper, ends in its own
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
| 352 | `write` | paths below which it may write, with a line end between them, length and 120 bytes |
| 480 | `order` | paths of the recipients in the same way, largest amount of one order (608), unit (616) |
| 624 | `for` | who asked the owner for it; roots only |
| 680 | generation of the assignment | from 1 |
| 688 | branch | 1 = it works in one |
| 696 | goal | SHA-256, 32 bytes, or zero |
| 728 | MAC of the row | 32 bytes |

760 bytes a task, 64 tasks. The last 8 places are the owner's, so nobody can lock the owner out.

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

- `write` is a path or several, together at most 120 bytes; so is `order.to`. The task reads what its seal opens and writes only below these paths, and so does every task made from it.
- A task makes others with ADMIN on `/factotum`, or without it when its maker gave it `seals`. It can end, list and feed the ones made from it, and nothing else that ADMIN opens.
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

## Branches

`mint_cap` with `branch` makes a task whose work nobody else sees until its maker adopts it. It works on a copy of the machine that has the last
published volume with its own changes in it, and no disk ([`wasm/branches.bfc`](../wasm/branches.bfc)). Of what a tool does there, one
thing is taken over: the difference between that volume and the published one, files and records. That is the new state of the branch. So whatever a
tool does, now or later, nothing of it can last, or reach what others read, in another way. On the machine itself the seal of a branch has no right at all.

- **Kept at once.** Each change lasts, costs a write and its bytes, and has an entry in the journal. There is no commit in a branch. Its version goes up with each.
- **One base.** A branch belongs to one generation of the published state. After somebody has committed, its calls answer `base_moved` until
  `rebase`, so it never reads one part of its base from before and another from after. A name that changed in both is a conflict: the
  branch drops its change first. Nothing is merged silently.
- **Refused in a branch:** commit, rollback, snapshots, services and settings, seals, audit logs. An order becomes a plan: it is checked like a real
  one, against the conditions and the whole budget with all plans, and nothing is reserved, signed or sent. The receipt lists it, and somebody with
  the right to order places it then, or not.
- **Who sees it.** The branch, and the tasks above it, with the rights of the branch also when a maker asks (`try`, `changes`, `check`). What a tool
  writes in `try` stays in the branch, which pays for it. For anybody else its
  number never existed.
- **Bounds:** 16 live branches, each 64 changes and 256 KiB.

### Goals and checks

A goal is a JSON object that the maker pins to a task, with a SHA-256 and a version. Only the maker can replace it. `checks` are up to 16
calls of tools whose answers decide, by status and by what the answer has or lacks. The machine runs them itself, on the copy, and drops what they
change. `inputs` are names for what the work depends on, with place and, when pinned, hash or version. Two inputs can't have one name. A
missing input and one that the task may not read look the same.

### Adoption

`adopt` names version and generation, as `check` answered them. One commit publishes all changes, ends the task, gives back what it had left, and
leaves a receipt, or nothing of it happens. The conditions are proven to be asked before it (`adopt_do` in `wasm/gate.py`):

1. the caller stands above the branch, and may commit;
2. version, generation and the published state are those that were checked;
3. the caller could write every changed name by itself, so a branch never carries more than its adopter may do;
4. every pinned input is as the goal says, and every check passes, run again now.

Asked again, `adopt` answers with the same receipt. It has the hashes of the changes, the goal and all that the adoption relied on, and the hash of the
program's source. The last 64 receipts stay. A restored snapshot is a new generation, so no older check holds for it.

A trial shows what the tried requests did. It does not show that the branch is right, and a goal with weak checks accepts weak work.

## Handing a task on

[`wasm/handoff.bfc`](../wasm/handoff.bfc). An agent can stop after any durable step, and another one, of any maker, continues.

- **`checkpoint`** keeps a note, open questions and references. The machine looks the references up and keeps their hashes. The note is shown as a claim.
  A text with a seal or a private key is refused.
- **`handoff`** gives the task a new seal and the next assignment number. The old seal is refused from the next call on, in every process. Number, budget, branch,
  orders and journal stay with the task. A task can hand itself on, and its makers can do it when its agent is gone.
- **`resume`** is the one answer that the next agent needs: the task with rights and what is left, goal, inputs as they are now, the last checkpoint with what of
  its evidence has changed, the branch with its conflicts, orders whose end is unknown, the live tasks that it made and the branches that it adopted, and what to do next, most pressing first.
- **`events`** lists the durable steps of the task after a number, and what its makers did to it.

Drafts of the old process, of files and records, are not handed on. Nothing of a conversation is kept: no transcript and no reasoning.

A failure has one form in all of this: what is wrong, which object, what was expected and what is there, whether a retry can help, and the smallest repair
that the caller may make.

## BAIFAI on the machine

`adamant_code` ([`wasm/code.bfc`](../wasm/code.bfc)) gives an agent the whole cycle of a change, with no shell, package manager or folder:
find, propose, check, run, adopt. Only the ARM64 image has the workbench that does the work ([`box/`](../box)): BAIFAI's own compiler, prover and interpreter, as a job.

- **A job sees nothing but its question.** It runs at EL0 in memory of its own that is cleared before each one, with no disk, network, clock or random numbers, and
  is stopped after its time. What it answers is checked by whoever asked for it, not believed. Of the random numbers one thing is a promise of BAIFAI's compiler and not of the kernel: a processor
  with `RNDR` gives them to EL0, and EL1 can't refuse that. The compiler has no such instruction, and no other machine code gets into a job.
- **Several jobs at the same time.** On a machine with other processors each of them, up to seven, runs one job at a time in a block of memory of its own, and the first one keeps the network, the
  program and the disk ([`metal/cores.bfc`](../metal/cores.bfc)). The next question is one of the root task that has the fewest at work, so nobody can keep the others out. Without other processors
  the first one gives a job slices of half a millisecond between two packets.
- **A request that needs a job rests.** The machine keeps it where it is, serves everybody else, and looks at it again whenever a job has ended. A resting request costs what one call costs. At most
  eight rest at a time, for eight seconds; whoever says at once that it will send no more gets the answer that there is.
- **A module** is `/code/<name>.bfc` and what was compiled from it, `/code/<name>.bf`. A requirement is the member `code` of a goal: the module with the contracts that it must
  keep, which of its functions are open, cases, cases that only the maker knows, and most steps. The task writes the open bodies and whatever functions of its own it needs.
- **A check** compiles the source with the pinned compiler, compares every declaration that the requirement has, types spelled out, asks the prover about all of it, runs the
  tests and cases, and compares with the version before. The answer is a refusal with its stage and smallest counterexample, or evidence: digest of requirement, source and module.
- **Evidence belongs to one question.** It is filed under the program that answered, the root task, the time allowed and the whole text of the question, so with other sources,
  links, requirement or compiler there is none.
- **Who links a module is checked with it**, against its own recorded requirement. An accepted module keeps its requirement, and only the owner's task can change that.
- **Only what was accepted runs.** Adopting the branch stores source and compiled module together, with a record of what they were checked against. A `.bf` file that anybody
  wrote is not run or linked, and there is no way to hand in machine code.
- **Time is a budget.** `steps` of a task counts milliseconds of the workbench. The most it may take is paid before it starts, and the rest comes back. The same question of the same root is
  answered once and paid for once.
- **`rebuild`** makes the image from the sources that it carries, or with files below `/code/src/` in their place, and says whether the result is the one that runs. Installing an image stays with the operator.

### Services that keep a state

Handler 8 of `adamant_service_deploy` ([`wasm/states.bfc`](../wasm/states.bfc)) is an accepted module with a function `serve(state, request) -> (state, answer)`, and a record
that holds its state. An inventory is the example in the tests: the prover shows that nothing is promised twice, for all states and requests, and the function itself reserves nothing.

- **The service alone writes the record**, with the right that its deployer gave it, which takes ADMIN on `/srv`. Whoever asks needs WRITE on `/plumb` and no right on the record.
- **State and answer are on the disk before the answer is given**, in one commit with the entry of the task that asked.
- **A request has a number** that grows within a task. The same number and request get the same answer again and change nothing, also after a power cut. An older number is refused. So
  an answer that got lost can be asked for again, and a message that comes twice or late does no harm.
- **Requests at the same time** are worked out one after the other: one that was worked out for a state that another has changed is worked out again.
- **Without a number it is a question**, which can't change the state.
- When another version of the module is accepted, the service stops until somebody with the right binds it to that version.

## Messages

[`wasm/mail.bfc`](../wasm/mail.bfc). A message is data for whoever reads it. It gives no right, and the machine does nothing that it says.

- **Who may write to whom:** tasks below the same root to each other, every task to the owner, the owner to every task. One message has at most 8 recipients, and either all of them get it or none.
- **Three states, told apart:** queued (it is on the disk), received (the recipient has seen it), applied (the recipient has acknowledged it).
- **Order and credit.** The messages of one sender to one recipient are numbered. The recipient says how many may wait, 8 if it says nothing, and the next one is refused until one is
  acknowledged. A sender that gives the number itself can repeat a call without sending twice.
- **Ends:** its time, or the sender takes it back while nobody has seen it. An answer to an answer is refused after eight steps, so two agents can't keep each other busy for ever.
- **What it costs:** one write and the bytes, for each recipient. A machine keeps 128.
- **Following along:** `events` with the number of the last entry known. When older ones are gone, it says up to where, and the reader starts again from `resume`.

## Several machines

[`wasm/nodes.bfc`](../wasm/nodes.bfc), tool `adamant_node`, rules in [`kernel/nodes.bfc`](../kernel/nodes.bfc). One machine, the authority, has the tasks, budgets, orders and
publication. Others work out pure functions of the modules that it has accepted. No other machine can change its state.

- **No machine opens a connection.** They exchange texts signed with a lasting Ed25519 key, and whoever has a seal with `CONNECT` on `/net` at both carries them. The carrier can lose
  texts, bring them late, twice or to the wrong machine. It cannot change one. It does see the arguments and values that it carries.
- **Admission is the operator's**, with `ADMIN` on `/net` at each side: key, digest of the image, roles, most time, most pieces at once, and which data may go there. What a machine says about itself is no evidence.
  Both run the same image, so compiler, interpreter and rules are the same.
- **A piece of work** names module, function and arguments by SHA-256, the image, the time by which it counts, the most time and steps, and its generation. The worker checks all of that for itself, runs the function as a
  job with its contracts checked while it runs, and signs the answer. It gets no seal and no other right.
- **An answer counts** when it is signed by the machine that has the piece, about this very text, in time and of the current generation, and when the authority has checked the value against type and promise of the
  function itself. The first good one counts; a second one changes nothing. That shows that the value keeps the promise, not that a second machine would give the same one.
- **What gets lost stays paid.** The whole time is paid when a piece goes out, and the unused part comes back with the answer. A piece that went out again has a new generation, and every generation is charged.
- **What a value rests on is kept with it:** every file and record that was read, with its digest. `work` says which of them have changed since. The same question below the same root is answered from there, if the
  caller may still read every input. Tasks with different roots share nothing: an answer that comes too fast would tell one what another asked.
- **Where** a piece goes: machines that lack the right to the data, the time or a free place are left out, and with none left it is refused. Among the others the expected time decides: what the function took before,
  what waits there, and how long the way took. A question that waits at the workbench here counts with what the last one of its root task and time limit took, or with all of its limit when there was none.
  The differences between expected and measured time are shown.
- **Cut off from the authority** a worker finishes what it has until its time is over, and starts nothing new. After that the answer is refused at both ends.
- **Messages between two machines** need the role `talks` at both, and a recipient that has said whom it listens to. The other machine answers with a signed receipt. When a message was given up on
  the way, the next one says how many are missing.

The machine's key comes from its root key, so it is the same after a restart on a disk that keeps the tasks. Signed orders use it too. The key of attestations is another one, new at every boot.

## What the proposal had and this has not

| Proposal | Instead, because |
|---|---|
| 256 grant records with bearer secrets | The seal is the grant. Its tag has been HMAC-SHA-256 since 1.2.0 |
| Journal states for every effect | One atomic rename, see above |
| 1,024 labels for the origin of data | The machine fills in the one text that matters, the recipient. Labels would have to follow a text through a model, which nobody can check |
| Budgets for tokens, sockets, memory, processor | The machine can't see them |
| A gateway for remote calls | Signed orders, and texts that somebody carries |
| A switch that turns enforcement off for old clients | It would be a way around it |
| Error `410` for an ended task | It tells a stranger that the task existed. The answer stays `401`, or `404` for its number |
| Replay of model sessions, a new ACP version | The machine runs no model, and Parley has no ACP |

## What it does not protect from

- **The prover and the compiler are trusted.** They run on the machine and are the ones of BAIFAI 2.2.0. An error in them can accept a wrong module, but the module still has no access to anything.
- **Whoever can read Parley's state directory is the owner.** On one's own computer this stops an agent that is confused, or that has
  only a seal. It does not stop a program that attacks the user's account. That needs a user account or a machine of its own.
- An agent that decides badly within its limits.
- **A machine that works for another one and lies** within the promise of the function: a value that keeps type and promise is taken. Write the promise so that it says what matters.
- **The carrier between machines** sees what it carries, and can stop it.
- **One thing that siblings can see:** the numbers of journal entries count all tasks. So a task can tell how many durable steps others took, not whose or what.
- An older copy of the whole state directory put back in its place.
