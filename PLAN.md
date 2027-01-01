# Adamant development plan

**By AI, for AI.** Discover the operating system agents would choose to develop software, communicate, move computation and sustain work together. Measure useful outcomes under the operator’s constraints. Human readability has no weight. A person can still set goals, inspect evidence and revoke authority. An interface such as Beacon serves its clients without defining the kernel.

## Verification before expansion

Pause new Adamant work, including A2 expansion, whenever the image fails verification. For the [January 1 failure](https://github.com/tommac/adamant/actions/runs/53147755855/job/164579766477), first replay the TLS idle and capacity tests on Unicorn. Check 100 answers, at most six retained connections per source and nine overall, all 16 slots in use, continued service and timely expiry. Retain the failed observation. Require repeated passing replays on the same image and a passing full verification run before resuming expansion. Report hardware separately.

Use the [implementation record](docs/AGENT_OS_RESUME.md) to locate existing work. The milestones below are acceptance criteria. Check the code already present against them before scheduling new development. Release 1.2.1 remains the historical baseline for the ledger.

## Decisions that govern every change

1. Preserve truth, external authority and limits over time. Never trade them, isolation or required performance for a cheaper score. Keep the requirement, allowed inputs, helpers, proofs, budgets and hidden tests outside candidate control. Bind a controlled edit to a trusted external pin. A refusal cannot justify an unpinned retry.
2. Implement new components in BAIFAI. Inventory the origin of every executable byte, including boot, drivers, protocols and generators. Replace inherited assembly, tooling and runtime dependencies. Count separately what is written in BAIFAI, built by BAIFAI, rebuilt on Adamant and proved for specific properties. Unknown bytes block a complete-origin claim.
3. Take private views, composition, remote compute, delegated key use and event routing from Plan 9 as experiments. Test direct content references and typed requests against trees. Linux compatibility has no milestone or score. A future language adapter must be removable without affecting boot, development, execution, networking, communication or recovery.
4. Evolve the OS at least as rigorously as BAIFAI. Start from a [measured need](evolution/ledger.json), apply the [review procedure](docs/EVOLUTION.md) and retain the failures. A program cannot approve its own replacement. Measure all attempts per accepted durable task, including agent context and repair effort.

## First hypothesis

Let a task outlive its agent. Pin the operator’s result and acceptance rule. Bind exact versions of typed inputs, freshness, dependencies, permitted effects, locations and a conserved allowance. Keep the change, progress, evidence and pending external effects durable. Keep model notes separate from facts. Store no private reasoning or bearer secrets in the checkpoint.

An incoming agent authenticates independently. One bounded reply exposes permitted actions, changes since the checkpoint, unresolved work, cost and expandable evidence. Advance the assignment generation before admitting a replacement writer. Late results have no authority. Recover the exact permitted inputs at the destination, or fail explicitly. Recheck authority where each effect occurs.

Keep isolation, memory ownership, revocation, charging and the final decision enforceable by the kernel. Allow replaceable BAIFAI services to plan, schedule, check, compile and route. Expose one decision through native requests, MCP, Beacon and Parley. Each entry must reject the same unauthorized operations.

## Order and evidence

The task workstream keeps its M1 to M5 acceptance tests. The milestones below add obligations. An open milestone makes no claim about a released image. [Architecture](docs/ARCHITECTURE.md), [security boundaries](docs/SECURITY.md) and the [build record](proof/build_record.json) describe the baseline.

| Step | Deliverable | What earns the next step |
|---|---|---|
| 0 | Preserve the trusted release, baseline workloads, tests and rollback path. | Rebuild the exact tree, record input and image digests, isolate the candidate and pin the evaluation outside it. |
| A2 · M1 | Durable lineage, journal heads, targeted revocation and recovery. | Pass all original Parley and authorization checks, including expiry, sibling privacy, table exhaustion, races and crashes at each durable step. Restore cannot revive authority. Compare to both 1.2.0 and the current base. |
| A2 · M2 | Argument conditions, finite resource allocations, handoff and reservations. | For each unit, free balances plus outstanding reservations plus settled charges equal the grant after approved adjustments. End a subtree with an unresolved charge and transfer its obligation exactly once. No snapshot refunds spending. |
| A2 · M3 | Signed orders, receipts and unresolved outcomes. | Bind ID, recipient, arguments, units, amount, purpose and expiry. A receiver deduplicates identical orders. A lost response without that guarantee stays unknown with funds reserved until reconciled. |
| A2 · M4 | Private branches of files and records, simulated effects and atomic adoption. | Recheck the external requirement, dependencies, tested branch version, base generation, artifact, assignment, authority and budgets in one durable decision. Missing or stale evidence refuses adoption. Both demonstrations below pass. |
| A3 · M5 | Native ARM64 behavior and worker isolation. | Compare alternatives under preemption, exhaustion and interruption. Run the same controls on a matching image on real hardware, check reachability, update proof boundaries and reproduce independently. |
| A4 | Separate release decision. | Passing the experiments grants no permission to release, deploy, spend or publish. Verify compatibility of persistent state, stage recovery and keep the last admissible image. |
| Native development | Evaluate a bounded pure BAIFAI job, then an isolated guest compiler, then the complete build. | A fresh agent locates a contract, edits, compiles, checks, tries and adopts the exact result without a shell. Rebuild two clean generations with identical designated outputs. A failed guest build stops the attempt. |
| Distributed work | One project authority and two Adamant compute nodes. | Move pure work to eligible data. Test authentication, deadlines, node loss, duplicate results, partitions, subscription gaps and cancellation. Require independent reauthorization. A partition cannot create grants or release effects. |
| Continued evolution | Competing designs and an unattended synthetic service. | Keep a 30-day failure and recovery record. Repeat decisions with fresh agents and held-out tasks. Retire a design when its measured benefit disappears and safe removal is demonstrated. |

For A2 M1 alternate runs on a quiet machine. Against 1.2.0, reads may cost at most 1.05 times and commits 1.10 times the reference. Minting with eight full snapshots may take at most 1.5 times the empty case. Preserve raw samples for each case and repeat against the current base. These are ceilings. The evolution policy also catches regressions in other metrics beyond measured noise. Successful linkage after dropping a permission flag provides no evidence of enforcement. Test rejected permissions with the same backend.

## Two demonstrations before native expansion

- **Recover a change.** Three agents try competing changes to a public page and inventory. One breaks the page, one violates a stock rule, one succeeds. Outsiders always see a coherent generation. Stop a node, revoke a sibling, replace the model without chat history and change the base before adoption. Reject both the old writer and the stale result. Recheck only affected dependencies when their completeness is established. Interrupt the final commit on both sides. Require one durable valid outcome and a receipt.
- **Recover an order.** Three simulated suppliers compete under one grant. Include a misleading page, concurrent attempts, a crash and a lost reply. At most one authorized order below $500 can take effect. Require progress on the valid path. A receiver lacking deduplication must produce explicit uncertainty on a lost reply. No real purchase.

## Language and research priorities

Start with the existing [native byte proposal](evolution/feedback.json) `BFC-NATIVE-BYTES-019`. Move the shared Parley service logic into checked, bounded request memory. Exercise exhaustion, recovery and 10,000 calls without live-memory growth. Then address device buffers and ownership, protocol implementations with independent interoperability review, and boot, interrupt and privileged transitions. Retain the operator’s bounds. Keep firmware, independent proof tools and test equipment visible in the trust inventory.

Measure which interface lets agents discover, resume, delegate, compute, communicate and repair with less context. Reuse pure results only with matching complete inputs, code, semantics, runtime and evidence under current rights. Send typed events with sequence, credit, deadline and cursor. Distinguish queued, received and durable. Keep irreversible operations separate. Permit an independent team to replace even the task abstraction under the same requirements.

Proposed research targets include 25% lower whole cost per correctly completed task at equal or better completion, a base image below 1 MiB, base reservation below 64 MiB without capacity loss, and warm repeated status below 2 ms median. Report full deployment cost, tails, throughput and failures. These are hypotheses. The [evaluation protocol](docs/EVOLUTION.md) determines when a result can be claimed.
