# Rules, written before the first counted run

`run.py freeze held` writes the digests of these rules, the protocol, the runner, the three systems, the held-out tasks and the agents' program. A run starts only
while all of them are the same. Whatever is changed afterwards makes a new study with new tasks.

## What is compared

| System | What it is | Who made it |
|---|---|---|
| `adamant` | the ARM64 image of this branch on this computer's processor, three machines where a task may use others | the author of this branch |
| `rival` | the smallest other design, in BAIFAI | an agent that got the workloads, the obligations and the failure cases, and nothing about Adamant |
| `conventional` | git, SQLite, a shell and a small server that the operator owns | an agent that got the same obligations |

Tasks and checks are the work of a fourth agent, who has seen no system. The author of this branch has seen neither tasks nor checks before the end, only
their number, their families and what they need. All four are models of one provider: their blind spots may be the same.

All three were tried on the same six practice tasks before this freeze, and changed after what was seen there. `adamant` was run on them three times, once before and once after
each of two rounds of changes (18 runs), and its author knew what the other two had cost, which they did not know of each other. `conventional` had 48 practice runs, `rival` 6 that are kept.
After the last practice round one more thing was changed in `adamant`: a goal may be a text alone. `rival`'s author once saw the output of one command of `conventional`.

## The counted runs

- 12 held-out tasks, two of each family; three systems; `claude-opus-5-6` and `claude-sonnet-5-6` at effort `medium`; three independent runs of each: 216 runs.
- A task may stop an agent after a number of answers of its tools. Systems need different numbers of answers for the same work, so the number is scaled: times the median answers of
  a session on that system in the practice round, over the largest such median of the three, rounded up (`pace.json`). The report says how many stops came before the session had ended by itself.
- Every system may use three machines or workers for tasks that let others compute.
- At most 80 turns and 20 minutes for a session, three minutes for one call of a tool. Agents have no web access and are closed in a folder of their own.
- The runs are in a shuffled order that is fixed in `run.py`, repetition by repetition, so that a study that has to stop early has seen everything equally often.
- If the plan's usage does not suffice, whole repetitions are left out, those of Sonnet first, and the report says so. No run is paid for apart from the plan.

## What counts

- **Accepted:** the check returns no fault. Nothing else counts as a success, whatever the agent says.
- **Cost of an accepted task:** the list price of all tokens of all sessions of a system's runs, failed ones included, divided by its accepted runs. This is the main result.
- Beside it: the same cost as if nothing had been cached (all input at the plain price), accepted runs, tokens, turns, seconds, what each system itself counted.
- **A task that a system does not support** is one that it has not finished. It stays in the table.
- **Broken:** the runner or a system failed in a way that no agent caused, such as no connection. The run is repeated at most twice. After that it counts as not accepted for that system.
- A run that was stopped by a limit of the plan is set aside and repeated.

## What follows from it

The ratio of two systems' costs comes with a 95% interval: 10,000 draws of tasks, with all runs of a task together, only pairs that both have.

- Upper end at most 0.75 against the best other system: the plan's target is reached on these tasks.
- An interval that contains 1 is **inconclusive**, and the report says that and nothing stronger.
- If `rival` has the lower cost with an interval below 1 and at least as many accepted runs, or five accepted runs more at no higher cost, its abstraction replaces ours, or
  the report says which obligation speaks against it. If `adamant` loses to `conventional` in the same way, the report names it as lost.
- One family alone is reported as it is, without a claim: six runs are too few for one.

## What this cannot show

Twelve tasks and two models of one provider are the reduced first round. The plan asks for at least 40 tasks and three providers for a general claim, so there is none here.
Everything runs on one computer, in no cloud, and what the systems need of processor and memory is measured apart from this.
The runner repeats a call of the machine's tools while the answer says that the work goes on, and carries texts between its machines. An agent sees neither.

# Round two, written before its first counted run

Round one is in `RESULTS.md`: `adamant` lost, and its interface for agents was replaced by acts, the abstraction of `rival`. This round asks with new tasks whether that helped and what is left of the
distance. Everything above holds, with these changes.

## What is compared

| System | What it is now |
|---|---|
| `adamant` | the image of this branch with `adamant_look`, `adamant_do` and `adamant_run`; new adapter and introduction |
| `rival`, `conventional` | unchanged, byte for byte |
| `calls` | the same image as `adamant`, but agents see only the list of typed calls that acts replaced. Opus only |

- 12 new held-out tasks by the same evaluator, two of each family. The author of `adamant` has seen the tasks of round one, after its verdicts, and none of these.
- `run.py fits held2` was run by the evaluator before the freeze: every system sets up every world and reports it as it was given, or it is known which one does not. That fault decided round one.
  `adamant` and `calls` can't hold 2 of the 12 worlds: these have 162 and 318 records, and a machine holds 64. Nothing was changed for that. Both tasks count as unsupported, so `adamant` can finish 60 of 72 runs
  at most, and `calls` 30 of 36.
- While looking for the reason, the author of `adamant` asked the evaluator for the numbers of files and records of these two worlds and whether their names have unusual characters. Two changes came of it, tested with
  worlds of the author's own: a JSON object may have more than 64 names, because an act names every file and record (256 for a request stay), and the refusal of a request says these rules.
- `pace.json` comes from new practice runs of all four, three repetitions on opus, before that change.
- The function that works out values comes from the set that runs, the disk that machines start from is part of the freeze, and the score says how many stops fell in the middle of a work: after something had been
  published, before the agent was done. The stops count as planned whether they did or not.
- 216 runs of the three systems as in round one, and 36 of `calls`.

## What follows from it

1. **Did acts help?** `adamant` against `calls`: they did if the 95% interval of the ratio of costs lies below 1 and `adamant` has at least as many accepted runs less one. If the interval contains 1, it is inconclusive and the text says so.
2. **The plan's target:** upper end at most 0.75 against the best other system. Otherwise missed.
3. **What is left:** `adamant` against `rival` and `conventional`, by the rules above. A second loss against `rival` with the same abstraction would be about the program and its texts, not about the abstraction, and the
   report has to say where the cost arises.
4. There is one verdict. If a fault of an adapter shows up, the runs count as they are, and a repaired adapter needs new tasks again.

What this can't show is the same as above: 12 tasks, two models of one provider, authors that are models of the same provider, and a judge who knows round one. The author of `adamant` has read the source and the runs of `rival`,
took over its abstraction and phrases of its introduction, and knows its costs on the practice tasks.
