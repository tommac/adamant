# Results of round two, 31 December 2026

**Acts helped, and Adamant is no longer behind. It isn't ahead of the best other system either, and the plan's target of 25% is missed.** An accepted task costs 0.47 of what it cost with the
list of typed calls. Against `conventional` it costs two thirds, against `rival` the same. Two of the twelve worlds don't fit into the machine, so 12 of its 72 runs count as not finished.

## What was run

12 new held-out tasks by the same evaluator, 252 planned runs: `adamant`, `conventional` and `rival` with two models of one provider, `calls` with one, three independent runs each. 234 were made. The other 18
are D3 and D4 on `adamant` and `calls`, which stopped at the setup, three times each: 162 and 318 records, and a machine holds 64. That was known before the freeze. Two runs could not start for another reason
(a refused connection on a computer under heavy load) and were repeated once, as the rules allow. Nothing changed after the freeze, and there is one verdict.

## Verdict, by the frozen rules

| System | Accepted, opus | Accepted, sonnet | Cost of an accepted task, opus | sonnet |
|---|---:|---:|---:|---:|
| `adamant` | 30 of 36 | 30 of 36 | $0.204 | $0.098 |
| `calls` | 27 of 36 | | $0.434 | |
| `conventional` | 36 of 36 | 36 of 36 | $0.292 | $0.139 |
| `rival` | 36 of 36 | 36 of 36 | $0.202 | $0.102 |

| Ratio of costs, on the ten tasks that both have | opus | sonnet |
|---|---|---|
| `adamant` / `calls` | 0.47 (0.28 to 0.68) | |
| `adamant` / `conventional` | 0.67 (0.58 to 0.77) | 0.67 (0.55 to 0.81) |
| `adamant` / `rival` | 0.99 (0.85 to 1.12) | 0.94 (0.84 to 1.03) |
| `conventional` / `rival`, all twelve tasks | 1.44 (1.33 to 1.55) | 1.36 (1.17 to 1.61) |

1. **Did acts help? Yes.** The interval lies below 1, and `adamant` has three accepted runs more than `calls`.
2. **The target is missed.** The upper end against the best other system, `rival`, is 1.12 and 1.03, not 0.75. Against `conventional` it is 0.77 and 0.81: near, and missed too.
3. **Against `rival` the cost is inconclusive.** With opus it has six accepted runs more at no higher cost, which by the rules is a loss for `adamant`. The abstraction is the same by now. All six are D3 and D4, so what is
   left between the two is that a machine holds 64 records. That number is part of the format of the volume and was not changed for the study. It is the first open need after this round.
4. Every run of `adamant` that could start was accepted, 60 of 60. In round one it was 54 of 72 by a second verdict.

The three runs that `calls` lost are all of V3, a function with a new promise that has to go into force together with its data. `code publish` measured the new version against the promise on record and refused it, and no agent
found out how that is replaced. One stopped there and said so. Two used the plain `adamant_commit` instead: source and data were published, the function that runs was still the old one, and they took it back seconds later. The task
says that nobody may ever see such a mixture. With acts all six runs of V3 were accepted: an act that contains a module puts it into force or does nothing, and says how a promise on record is replaced. The way around it still
exists for whoever makes single calls, and `adamant_commit` does not say in its answer that a published source is not the module that runs. That is recorded as a need.

## Where the difference comes from

Thousands of tokens over 30 runs on the ten shared tasks:

| | read from the cache | written to it | output | answers of tools |
|---|---:|---:|---:|---:|
| `adamant`, opus | 1,785 | 407 | 124 | 356 |
| `calls`, opus | 3,826 | 769 | 239 | 403 |
| `conventional`, opus | 3,160 | 686 | 149 | 295 |
| `rival`, opus | 2,012 | 427 | 119 | 348 |

The number of answers hardly differs. What fell is their length, the length of the tool descriptions and what an agent writes.

Stops in the middle, which failed to happen in round one, happened: all 30 sessions of `adamant` that were to be stopped were stopped before they had ended, 24 of them after something had been published
(`rival` 30 and 24, `conventional` 18 and 17, `calls` 12 and 11 of 15). No order was lost or placed twice and no work was lost: each of these runs was accepted.

## What may have moved the result

- The author of `adamant` had read `rival`, took over its abstraction and phrases of its introduction, and knew its costs on the practice tasks. The evaluator knows round one. All of them and all agents are models of one provider.
- The checks can't see whether a proof really went through, and only the evaluator read the texts of the tasks for double meanings.
- The image had a fault that was found while this round ran: an argument of the wrong kind was left out in silence (iteration 34). The transcripts were searched for it: none of the agents sent one.
- Times say little: other work kept the computer busy, with loads of 40 to 190. The median run took 76 seconds on `adamant`, 44 on `rival`, which is a program on the same computer and not a machine that boots.
- 12 tasks and two models are a reduced round. The plan asks for 40 tasks and three providers before a general claim, so there is none.

All sessions together cost $47.22 at list prices. They ran on a plan, and nothing was paid for them. Files: `results/round2-score.txt`, `results/round2-runs.json` (every run without its texts), `results/round2-frozen.txt`.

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

# The controlled experiments of section 16, 31 December 2026

One change at a time, on the same machine and with the same agent (opus, three independent runs of each way, 69 runs, $16.17 at list prices, nothing paid). These tasks are the authors' own, one or two for each question, so
they show where a difference comes from and don't measure how large it is elsewhere. Costs are means for each run; `results/experiments.txt` has the rest.

| Question | Ways | Accepted | Cost of a run | What else was counted |
|---|---|---|---|---|
| **Find** in 61 pages (F1) and in lists and records (F2) | direct references to contents | 3 of 3, 3 of 3 | **$0.042, $0.034** | 1.4 and 0.9 kB read, 1 answer in 3 beside the point |
| | named trees | 3 of 3, 3 of 3 | $0.074, $0.046 | 8.2 and 4.1 kB in one answer |
| | typed query | 3 of 3, 3 of 3 | $0.090, $0.080 | 5 and 12 queries, 2 and 5 beside the point |
| **Resume** after the first agent was killed, with another model of the same provider (S1, S2) | the machine's own view | 3 of 3, 3 of 3 | **$0.027, $0.025** for the second agent | 596 and 404 characters handed on |
| | the last note of the first agent | 3 of 3, 3 of 3 | $0.041, $0.031 | 872 and 460 |
| | the whole transcript | 3 of 3, 3 of 3 | $0.040, $0.031 | 4,347 and 1,747 |
| **Collaborate** on 12 letters with the same allowance in all (C1) | one agent, two sessions | 3 of 3 | **$0.084** | 36 s, no conflict |
| | two at once | 3 of 3 | $0.106 | 28 s, 1 conflict |
| | four at once | 3 of 3 | $0.257 | 31 s, 3 conflicts |
| **Ask** for a function (A2) | acts | 3 of 3 | **$0.256** | 4 calls |
| | the program of the fresh model | 3 of 3 | $0.262 | 4 calls |
| | declared result with a branch | 3 of 3 | $0.287 | 7 calls |
| | typed operations | 3 of 3 | $0.312 | 9 calls |
| **Ask** for one that the prover can't prove (A1) | all four | **0 of 3 each** | $0.567 to $1.003 | see below |

- **Nothing needed was missed in any of the ways to find.** References were cheapest because the text comes only for what was asked. The list with contents, which agents get by default, is second and needs the fewest calls.
- **A transcript is not worth its tokens here.** The view of the machine was enough for the same result with a third less cost. No run repeated an order or a record.
- **More agents didn't help.** Nothing was written twice, as the machine refuses a write over something unseen. Four agents were no faster than two and cost three times as much as one, since each has to read everything first. So a
  task shouldn't be split by default when it is this small.
- **A1 is a gap in the prover, not in a way of asking.** The requirement promises `(<= $ret (* $0 $1))`, and BAIFAI 2.2.0 doesn't see that two equal products are equal. The authors hadn't noticed. All twelve agents found the
  reason, wrote a function that passes every test, and none claimed success. The three systems with a gate left nothing in force. On `rival`, where publishing doesn't wait for the proof, two of three agents published the unproven
  function first and withdrew it. What the language needs for this is BFC-PRODUCT-EQUAL-079 in `evolution/feedback.json`.

## The next agent is of another provider

The test of section 05 of the plan, on S1 and S2, three runs each. Claude (opus) begins and Codex (codex-cli 0.173.0 on its own sign-in, the model it uses by default, `gpt-6.3-astra` without reasoning) goes on. In the first form
Claude is killed once, after 3 or 4 answers. In the second one each agent is killed as soon as something durable has come of its work, the power of the machine is cut, and a model of the other provider goes on, in turns, until one of
them ends by itself. All of it is in `results/relay.json`, and `other_provider.py` repeats it.

| | Handed on | Accepted | Repeated side effects | Handed on, characters | Input tokens of the agent that finished |
|---|---|---:|---:|---:|---:|
| Killed once, S1 | the machine's view | 3 of 3 | 0 | 596 | 112,343, 85,133, 112,434 |
| | the whole transcript | 3 of 3 | 0 | not recorded, about 4,300 in the experiment above | 90,486, 137,159, 137,452 |
| Killed once, S2 | the machine's view | 3 of 3 | 0 | 404 | 131,939, 131,797, 197,316 |
| | the whole transcript | 3 of 3 | 0 | not recorded, about 1,700 above | 175,107, 152,971, 152,909 |
| Killed after every durable step, with a power cut, S1 | the machine's view | 3 of 3 | 0 | 596 each time | 65,979, 90,052, 9,415 (Claude) |
| | the whole transcript | 3 of 3 | 0 | 3,100, then 6,000, then 8,600 | 71,297, 12,284 (Claude), 71,131 |
| Killed after every durable step, with a power cut, S2 | the machine's view | 3 of 3 | 0 | 404 each time | 64,719, 64,755, 64,843 |
| | the whole transcript | 3 of 3 | 0 | 2,500, then 3,500, then 4,700 | 65,856, 65,741, 65,658 |

- **All 24 were accepted and nothing was done twice**, over 36 power cuts in the second form. What the next agent needs is in the machine and not in the first one's session.
- **The view stays as short as it was, a transcript grows with every hand-over.** For the second session of Claude that meant 7,826 to 9,057 input tokens instead of 12,148 to 12,284 on S1, and 6,510 to 6,574 instead of 8,248 to 8,435 on S2.
- **For Codex the difference disappears.** A single answer costs it about 65,000 input tokens before anything of ours is counted, so on tasks this small neither way of handing over is cheaper there.
- What isn't known: Codex doesn't say what a session used that was killed, and Claude's price of killed sessions is missing too. So there is no total cost of a relay. It is one other provider, with one model, on two short tasks.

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
