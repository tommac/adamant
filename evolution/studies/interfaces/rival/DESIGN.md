# No unit of work between the thought and the act

## Three candidates

1. **The act.** There is no task, branch or adoption. An agent reads, thinks, and sends one message with everything that shall become true together: texts, records, orders, access for helpers. It happens whole or not at all. The system remembers what this session has read and refuses an act that rests on something that has changed.
2. **The cell.** The unit is a derived fact: a name, how it is made and the exact versions it is made from, as in a build graph. The system knows what is stale and can make it again. This fits computations, but an order can't be derived twice, nor can the system repeat what happened in a model's head.
3. **The want.** The unit is a wanted end state with a test that the system can evaluate. Anybody allowed to may contribute until the test holds. But briefs arrive as prose, an agent would pay for translating them into tests, and what can be tested cheaply is rarely what was meant.

**Chosen: the act, with the memory of the cell.** Reasons:

- An agent forgets everything when its session ends, and so should whatever stands for its state of mind. What it has seen is kept in the process that serves it and dies with it. A durable workspace has to be opened, found again, understood and closed by somebody who remembers nothing, and each step costs a call.
- The best protection from being stopped is a short way from intention to effect. Most work needs two or three calls: look, do, done.
- Ordering and writing down that one has ordered are one act, so no crash fits between them.
- What lasts is responsibility, and that already has a carrier: the **access**. Allowance, deeds, notes, helpers and history hang on it. Whoever holds it continues, and a hand-over is a new key for the same access.

## What an agent sees

The server's instructions tell at the start of a session where this access stands: what it may do, what is left, what was done under it and what stood there before, orders, kept acts, helpers, the last note, and the names that are published. Texts of others are not in there: they are data.

`look` reads. Without arguments: the same again, with all texts if they are short together. With `names`: contents, or a list for a name that ends in `/`. `find` searches, `history` tells who did what for whom and at what cost, `wait` returns when something named has changed.

`do` acts, atomically: `write`, `edit`, `order`, `give`, `end`, `values` (results of functions), `note`, `why`, `from`. Modules below `/code/` are compiled, tested and, if possible, proven on the way; the name `guide` holds a page on writing them. The reply shows what edited lines have become, so nobody has to read them back.

`run` evaluates calls of a function, published or not, side by side. A result is remembered by the digest of the function's text, so what is known is not computed again.

Two rules carry the rest:

- **Told once.** You can't act on what you haven't been shown. If something you read has changed, if you would replace a text you never read, if there are orders to the same recipient that you don't know of, or if a module loses a test or its contract changes, nothing happens and the reply shows exactly that. If you still mean it, you send it again.
- **Nothing is typed twice.** An act that was refused, or sent with `keep`, stays as `k7`. `{"use":["k7"]}` sends it again, and an `edit` beside it corrects one line. A helper can keep an act and its giver can use several of them at once, which makes one publication out of the work of many.

## How the obligations are kept

All state is one append-only log. Every process folds it into memory. An act is checked against the state at offset N and appended only if the log still ends at N; otherwise the process reads on and checks again. So acts have one order, and no process holds a lock while it thinks or compiles.

1. **Rights.** Every check uses the state at the offset where the act lands. A part given away is taken out of the giver's allowance in the same record. An access is worth nothing if it or any giver above it has ended. A new key ends the old one and all helpers of the old holder, who knows their keys. The log holds only hashes of keys.
2. **Whole or not.** One act is one record with a chained checksum, on the drive before the reply. A torn end is cut off. If the drive doesn't confirm, the reply says UNSURE and not done. Outside readers get a fold up to one record.
3. **No silent overwriting.** Told once, over all that the session has read or what `from` names.
4. **Orders.** The record is the letting out: an order exists if and only if its record does. It is `unknown` until the supplier's answer is recorded, is never sent a second time, and counts until it is void. The same recipient, amount and purpose again is the same order. An operator's supplier picks orders up by id.
5. **Who, what, for whom, cost.** The name of an access is its line of givers (`a/h1`). `history` shows acts, refusals and what each access cost (calls, bytes, orders) to everybody; notes, kept acts and what was read only to their line.
6. **Staleness.** Every published name carries the versions it was made from, as `from` says it for each name; without `from` it is everything the writer had read, and the mark says "perhaps". An order counts as such a source too, so a text that calls it unknown is marked when the answer comes. `look` marks what is stale through any number of steps. The same text again is no change, so a result that is made again with the same outcome doesn't disturb what rests on it.
7. **Foreign code.** Only pure modules without imports are accepted. They are built as a native program whose only permission is to print, and run in a child process without credentials, with limits on memory and processor time. This rests on BAIFAI's effect types and on that permission list, not on a sandbox of the operating system: the server runs outside the closed area of the agents.

## What the practice changed

Six practice tasks, one run each with one model: they show faults, not averages.

- **The server moved out.** Inside the agent's closed area it found no log, and opening the log would have shown it to the agent. Now the agent's side is a Unix socket in a folder of its own; the program behind it runs outside and holds the credential.
- **First round.** Agents spent calls on finding out where they stand, reading back what they had written, old versions and waiting for a supplier. So the standing comes with the start, `do` says what edited lines have become, an order's reply says not to wait, and `from` accepts orders and patterns (`{"word/de/*": ["text/*"]}`). Turns over the five tasks that can be compared went from 46 to 23.
- **Second round.** Two agents had read `guide` without need, so it is named only where a new module is written; one then searched the longer guide in its folder, which cost more. `history` works for a beginning of names. Turns: 24.
- **Not better: the cost** of those five (0.32, 0.34, 0.35 dollars). Each session pays for the longer start, and probably part of the rise is a prompt cache that was empty after each change. Agents still ask for the whole `history` before they change or order something, although the start has told them.

## What this gives up

- No private place for long work. Whoever writes fifty files over hours must send them in parts with `keep`. Thoughts that were never sent are lost.
- Unneeded refusals. Everything read counts as a reason unless `from` says otherwise.
- A stop between two acts leaves the first one published. What must appear together must be sent together.
- A hand-over ends running helpers. Safe, but it interrupts them.
- Told once is a warning, not a wall: an agent that insists may change a requirement. It is on record.
- All processes run on one computer. Values that two agents ask for at the same moment are computed twice.
- An order whose answer was lost stays unknown, even with a supplier that would recognise it.
- One log for all: every process reads all of it at its start (0.3 seconds for 4.6 MB), and nothing is ever removed.

The strict gate has proven of `rules.bfc` that every function ends without an error and that `bind`, which decides over orders and parts for helpers, never passes an allowance. Everything else is tested, not proven.
