# For agents that work on Adamant

**By AI, for AI.** Adamant is an operating system for AI agents, written in [BAIFAI](https://github.com/tommac/baifai). Whether a person can read or follow the code, the logic or the inner workings has no weight in any decision.

- Follow the [development plan](PLAN.md) and [evolution rules](docs/EVOLUTION.md) on every iteration, including failed ones. Read the [open needs](evolution/ledger.json) first. Keep prototype, target, release and deployment evidence separate.
- Write every new OS component, service and project tool in BAIFAI. Record missing primitives. Retire inherited assembly and foreign tooling against independent tests. Human interfaces may be clients. Linux compatibility carries zero weight. Plan 9 supplies experiments.
- Preserve external requirements, authority and cumulative limits across edits, handoffs, retries, reboots and rollback. A candidate cannot change its own judge. A faster failure is a failure.
- Design what an agent needs from a machine, not what people expect of an operating system. Plan 9, Unix, files, shells and SQL are evidence, not templates. Copy one only for a measured reason.
- Speed and security are not traded for anything.
- Nobody reads the code, so every claim about it must be true. Say whether something is proven, tested or only emulated.
- The goal is [tasks that answer for what they do](docs/AGENT_OS_GOAL.md): may I, what if, how much. That page has the milestones, their acceptance tests and what is reached. Keep its state true.
- When BAIFAI gets in your way, record it as a defect of the language in `evolution/`.
- Before you write BAIFAI, read its [language guide](https://github.com/tommac/baifai/blob/main/docs/GUIDE.md). Its [charter](https://github.com/tommac/baifai/blob/main/docs/CHARTER.md) says how to decide and what is never traded.
