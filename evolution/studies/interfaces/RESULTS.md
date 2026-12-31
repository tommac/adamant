# Results of the first held-out round, 31 December 2026

**Adamant's way to work with agents lost.** It finished fewer tasks than both other systems, and each accepted task cost more. By the rules that were written before the first
run, the abstraction of `rival` replaces ours. It has: `wasm/act.bfc`. Whether that is better is not shown by this round and needs new tasks.

## What was run

12 held-out tasks, 2 of each family, 3 systems, 2 models of one provider, 3 independent runs: 216 planned. 204 were made. 12 could not start, because their worlds have more than
64 records and `adamant` holds 64. All rules, systems, tasks and checks were frozen before. This is the reduced first round of the plan (at least 40 tasks and 3 providers for a
general claim), so there is no general claim here.

## Verdicts

| System | First verdict, by the frozen rules | Second verdict | Not completed in the second |
|---|---|---|---|
| `adamant` | **0 of 72** | 54 of 72 | D1 (6), D2 (6), V1 (6) |
| `conventional` | 71 of 72 | 71 of 72 | D1 (1) |
| `rival` | 71 of 72 | 71 of 72 | D2 (1) |

**The second verdict is a deviation from the frozen rules.** It was decided after nine runs of `adamant` had been seen to fail. The adapter of `adamant` put `/web` in front of every
published name when it reported a world, and the checks then found nothing under the names of the tasks. No agent saw that. The author of the tasks, not the author of `adamant`,
took the prefix off the stored results and judged them again with the unchanged checks. All 204 stored verdicts come out again, and results that were damaged on purpose
are found as before. It is no confirmation of anything: the tasks are known now.

What is still failed on `adamant`:

- **V1, 6 runs: the adapter.** It made the tests of an old edition part of the requirement for a new one that contradicts them. The machine refused every right function, and all
  six agents published nothing and said so.
- **D1 and D2, 12 runs: the system.** 64 records are the limit, and those worlds have 197 and 164.

`conventional` lost one run of D1, helped by a sentence that can be read in two ways. `rival` lost one of D2 by a mistake of the agent.

## Cost of an accepted task

List price of all sessions of a system, failed ones included, over its accepted runs. `adamant` is counted with the second verdict, on the ten tasks that all three can hold.

| | opus | sonnet |
|---|---|---|
| `adamant` | $0.505 | $0.263 |
| `conventional` | $0.321 | $0.157 |
| `rival` | $0.269 | $0.119 |
| `adamant` / `conventional` (95% interval) | 1.57 (1.22 to 2.29) | 1.68 (1.35 to 2.40) |
| `adamant` / `rival` | 1.88 (1.41 to 2.86) | 2.20 (1.70 to 3.39) |
| `conventional` / `rival`, all twelve tasks | 1.19 (1.00 to 1.33) | 1.28 (1.16 to 1.45) |

The plan's target, an upper end of at most 0.75 against the best other system, is missed by far. Without V1 the ratios are 1.37 and 1.46 to `conventional`, still with intervals above 1.
17 sessions that were stopped on purpose left no price, so all costs are a little too low. Of the sessions that were to be stopped, 3 of 18 really were on `adamant`,
6 on `conventional` and 8 on `rival`: going on after an interruption was tested least on `adamant`.

## Why it cost more

- 159 answers of tools for work that took 123 on the others: write drafts, commit, look whether it is there.
- 351,000 tokens written to the cache against 199,000 for `rival`: longer descriptions of tools, answers in JSON with fields that nobody used.
- 75,000 tokens of output against 48,000.

What agents used of `rival` in its 72 runs decided what was taken over: names in `look` 236 times, `write` 126, `from` 132, `edit` 87, `history` 51, `run` 46, `note` 45, `order` 42, `use` 37, `give` 15.
Left out are its `wait` (6), `values` (4), `why` and old versions by number: used without a visible gain, or hardly.

## What may have moved the result

- The author of `adamant` knew what the others had cost while tuning it. The author of `rival` once saw one line of output of `conventional`.
- All authors, the evaluator and the agents are models of one provider.
- The checks do not notice files that nobody asked for. The new files of all 204 runs were listed: there is none.
- In V2 the agents on `adamant` published a module as a plain file, which the machine does not put into force. The task asked for no more.

Files: `results/round1-score.txt` (score by the frozen rules), `results/round1-second-verdict.json`, `results/round1-frozen.txt` (digests of all that was frozen).

# Trust: what lets a faulty module through

The sixth experiment of the plan. A separate author wrote ten requirements with contracts, visible examples and hidden cases, proved ten right implementations, compared them with references in Python
(11,348 inputs in all), froze that, and only then made five faulty versions of each module. Each of the 60 versions was then judged in four ways on the workbench of the image.

| What a version had to pass | Faulty ones taken, of 50 | Right ones taken, of 10 | Median time |
|---|---:|---:|---:|
| the visible examples | 29 | 10 | 0.03 s |
| the examples and the proof of its contract | 27 | 10 | 0.95 s |
| the examples and hidden cases | 2 | 10 | 0.03 s |
| all of it, as `adamant_code` does | 2 | 10 | 0.95 s |

- **Hidden cases found almost everything, and the proof added nothing to them here.** It stopped two faults that the examples had missed, and hidden cases stop these too. A proof is as good as the promise. Most of these
  contracts give a range for the result and don't say what it is, as contracts do that somebody writes for a small function.
- What a proof gives and cases can't: a promise that holds for every input. In this experiment that was no measurable gain in faults found, and it cost 0.9 seconds per check.
- **The two that got through** accept a second decimal point in an amount, and mix two kinds of weights in a division into shares. No hidden case and no contract says anything about either.
- The first run on an earlier image took only 8 of the 10 right modules: texts with control characters came to the workbench with blanks. That was a fault of the image, not of the modules. It is repaired; both results are in
  `results/` (`trust-first-image.json`, `trust.json`). The proof alone was not judged in the first run.

Limits: 50 faults by one author, who is a model of the same provider as the agents. They were made to be plausible, not drawn from faults that agents really made.
