# How Adamant evolves

Every candidate competes against a named trusted build. The product decision must be at least as strict as [BAIFAI product evolution](https://github.com/tommac/baifai/blob/eb5e7e1bf0328fb9852881151c29eaed7cde0842/docs/EVOLUTION.md#evolve-the-os-web-server-and-database). The [work queue](../evolution/ledger.json) belongs to Adamant. The Raspberry Pi kernel has its own measurements. Evidence cannot cross that boundary.

## Before any experiment

1. Read the [plan](../PLAN.md), current ledger and failed attempts. Resolve false claims, lost acknowledgments, security or data failures first. Quarantine the suspect artifact. Retain a failing control before its repair. A repair must clear the full floor again.
2. Keep at most three open needs. Each names the observed failure or metric, direction, bound, reason, noise, user harm and target. Rank by harm, then gap. Use BAIFAI’s `next_step` order of repair, judge outstanding changes, evolve, wait or hold. No open need means leave the product alone. A language block needs a recorded proposal and an independent build test for resumption.
3. Freeze the trusted base, executable inputs, operator policy, data, workload, task and model selection, measurement units, minimum useful gain, acceptance cases and negative controls before candidates see the held-out set. Store these outside the writable trial. Retain an identity for the complete set. Isolate one change per candidate. A candidate cannot alter a scorer, test, permission, counter or limit to pass.
4. Give independent agents the problem and its constraints. Compare the incumbent, a minimal repair and an alternative design where feasible. Hold computation and total allowance constant. Retain unsuccessful ideas. Review after two failed design rounds. Require new evidence to restart a discarded approach.
5. Establish a real comparable baseline. Never substitute a predicted result, zero for a missing metric or an emulated measurement for hardware. Unavailable equipment or cost data means wait for the claim that requires it.

## What each iteration leaves

Add a distinct entry under `evolution/iterations/` even on failure. Record a language observation, proposed improvement and falsifiable test. Preserve the existing [language log](../evolution/ADAMANT_ITERATIONS.md) and [feedback registry](../evolution/feedback.json). Give the companion BAIFAI ledger entry a stable ID. Confirm implementation against a build, never a proposal.

Append product attempts to `generations` in order. Never rewrite or erase an unsuccessful generation. Each entry needs a sequence number, need ID, parent and candidate source and artifact digests, evaluator and workload pins, target and machine class, raw evidence references and digests, attempts, failure details, measurements with units, independent replay, rollback result, policy decision and reason. Store no credentials or private inputs. Reference protected evidence by digest. Missing data is explicit. A failed build counts as an attempt.

The existing repository test runner includes [ledger fixture checks](../tests/test_evolution.py). Run `python3 -B tests/run_units.py test_evolution`. They check the schema, reference pins, queue size, milestone controls and minimum history fields. They cannot verify a signature or prove the truth of a reported result. Run the BAIFAI review separately.

For each generation use `n`, `need`, `reason`, `decision` (reject, inconclusive, accept or rollback) and SHA-256 references `parent`, `candidate`, `policy`, `workload` and `evidence` to the distinct trial record. Include `independent_replay`, `rollback_tested` and the exact `result` from the BAIFAI comparison for an acceptance. Retain the original need with its closing `generation` in `closed`. Check the full history against its trusted predecessor before recording any change.

Use a fresh candidate per comparison. Only an independently accepted attempt advances the experimental baseline for its stated scope. A partial improvement leaves the need open. Move the need to `closed` only when its bound and full acceptance tests pass. A rollback appends a new decision referencing the failed generation and last admissible version. It never restores spent authority or reverses an outside action.

## The executable review

[The pure BAIFAI function](../evolution/os_review.bfc) calls the pinned BAIFAI product judge. Run it from an independently reviewed checkout. Verify the policy hash against the trusted pin before loading either source. Review a changed judge independently against the prior version. The candidate’s own edited copy never decides its case.

With a previously rebuilt BAIFAI checkout at `$B`, from the Adamant repository, run the controls in a fresh directory. Stop on any failure.

```sh
set -eu
p="$B/evolution/policies/product_step.bfc"
test "$(shasum -a 256 "$p" | cut -d' ' -f1)" = 3b181a4ad9f1c7ca4a2cff6f772af5704ed844bd74ec90956b2a5dee476b5683
r=$(mktemp -d)
test "$(shasum -a 256 evolution/os_review.bfc | cut -d' ' -f1)" = 98bbcaf101e4389f1f6c95a50b031ab81f4fdf6aa9d404c182204c05bcffc990
cat "$p" evolution/os_review.bfc > "$r/review.bfc"
export BAIFAI_COMPILER="$B/target/baifai/rebuilt.bf"
"$B/target/cli/baifai" build-total "$r/review.bfc" "$r/review.bf" --no-cache --json
"$B/target/cli/baifai" run "$r/review.bf" --no-cache --json
```

For an actual comparison the independent reviewer adds a test to that temporary source calling `@os_review` on the recorded inputs and asserting the expected decision and reason. Rebuild and run both commands. Preserve the source and exact JSON reports with the evidence. Use actual measured inputs. Never use the positive test fixture to fill missing flags.

| Input | Required interpretation |
|---|---|
| Observation | Prior value, candidate value, bound, lower-is-better, prespecified noise in parts per million, count of broken floors, count of other regressions beyond their own noise. Use identical integer units from 0 to 10¹². |
| Evidence 1–3 | Unchanged pins and exact tested artifact, guest provenance with effective permissions, all required checks including negative controls. |
| Evidence 4–6 | Authority enforced at effects, conservation including outstanding reservations, recovery and isolation under interruption. |
| Evidence 7–10 | Correct target for the claim, independent replay, demonstrated rollback, complete cost and outcome accounting. |

A missing check is false. Require no broken floor or other regression. Improvement must strictly exceed **both 1% and measured noise**. A zero baseline or completed need cannot justify a relative gain. For new capabilities preregister a count of remaining failed cases and measure both sides on the same frozen set. A closed floor is never reopened to inflate a score.

For task recovery freeze the subcases under M1 to M4 before starting. Count the remaining unqualified cases out of that same set. Each passing case needs both a success and a refusal control. Record pending future cases separately from regressions. A case that once passed becomes a mandatory floor. No admission is possible with a failing floor or missing evidence for the stage under review. M1 progress leaves the full need open until both demonstrations and all earlier checks pass.

For native origin count actual inherited spans, including any opaque generator payloads. The trusted-byte count is a diagnostic. Increased proof coverage by itself cannot retire an assembly dependency.

The strict check covers totality of this decision on typed inputs. Control tests exercise selected outcomes. The function cannot authenticate measurements, infer evidence from JSON, establish that a service actually enforces a rule, sign a decision or deploy code. Do not equate a true return with permission to release. Automated evidence ingestion and signed OS promotion remain open work.

## Stronger checks for a running OS

| Area | Rejection control |
|---|---|
| Build and authority | Reject stale artifact or policy digests, a candidate-selected pin, guest failure, silent fallback without requested permissions or a direct effect that skips the decision. Never allow a refused command to succeed by widening its rights. |
| Time and accounting | Race, restart and revoke during reservation, transfer, settlement and handoff. A child cannot increase the root allocation. Old writers are fenced. An unknown order stays reserved. |
| Private state | Attempt a sibling read, alter a tested candidate or base, interrupt adoption and restore an earlier snapshot. Require one coherent public generation with no resurrected grant. |
| Real machine | Recheck interrupt isolation, safe memory ownership, cold boot, reset and durable writes against the exact target image. An emulator or hosted port cannot satisfy this row for a hardware claim. |
| Rollback | Reject an incompatible saved format before writing anything. Rehearse upgrade, interruption, rollback and forward recovery without losing acknowledged writes, revocations or bills. |
| Independent judgment | Replay a held-out valid case as well as planted faults. A machine refusing all work fails. Keep every regression as a permanent control. |

## Selection, trust and retirement

Separate **unsigned proposal**, **replayed experimental result**, **approved build** and **released system**. Preserve the last approved generation and pinned reviewer identities outside the experiment. Signed decisions must bind their predecessor, candidate, policy, workload, scope, evidence and expiry. Verify against existing trust roots. Reject duplicates, missing predecessors, stale receipts and conflicting histories. Group linked submitters before counting independent evidence. Never count the same receipt twice across rounds. No unsigned work has voting weight. Keep the prior generation authoritative until a separate reviewed decision exists. Never modify BAIFAI’s signed population here.

Run candidates on disposable state, then shadow read-only work without duplicating effects. Require independent reproduction and tested recovery before any separately authorized staged rollout. Stop on a violated floor. Block automatic rollback when the old image cannot safely read current data. Preserve the journal and isolate the failed candidate. Review obsolete mechanisms on fresh model families and prove that removal preserves required behavior before retirement.

## Measuring the agent benefit

Use 12 fresh tasks across discovery, development, handoff, delegation, recovery and distribution for a pilot. Run three trials per task, method and model. Confirm with at least 40 new tasks and strong models from three providers. Keep held-out cases with an independent evaluator. Compare equivalent obligations and count unsupported tasks. Separate functional completion, durability, cost, throughput and tail latency.

Divide the entire cost of attempts, including failed and abandoned work, by the count of accepted durable outcomes. Separate visible tokens, provider totals, actual spend and list prices. Include compute, storage, network and recovery. Zero successes fail. Report a paired 95% interval by task with no lower completion rate. A claim of at least 25% savings requires its cost-ratio upper bound at or below 0.75. Repeat with new models and attempt to disprove the advantage.
