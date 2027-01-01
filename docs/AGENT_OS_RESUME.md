# Work record: the plan of 30 December 2026

Start with the [verification hold](../PLAN.md#verification-before-expansion). This record describes implementation, without qualifying a release.

*Working file of the branch `agent-os`. It says what the engineering plan asks for, where each part is, and what is open. History with numbers: iterations 27 to 38 in
[`evolution/ADAMANT_ITERATIONS.md`](../evolution/ADAMANT_ITERATIONS.md). Nothing of this branch is released or runs on a public machine.*

## The plan, section by section

| Section | What there is | Where |
|---|---|---|
| 05 Handoff | A task keeps goal, conditions, budget, drafts, orders and history when its agent, model or key is replaced | [`wasm/handoff.bfc`](../wasm/handoff.bfc), [`wasm/lineage.bfc`](../wasm/lineage.bfc) |
| 06 Operations | Numbered, repeatable changes; acts that are done as a whole or not at all; orders with a receipt or an unknown end | [`wasm/act.bfc`](../wasm/act.bfc), [`wasm/orders.bfc`](../wasm/orders.bfc) |
| 07 Bindings | Branches: a private copy of files and records that is adopted against the version it was checked at | [`wasm/branches.bfc`](../wasm/branches.bfc) |
| 08 Budgets | Seals, writes, bytes, orders, amount and compute, checked before the effect, conserved over a tree of tasks | [`kernel/tasks.bfc`](../kernel/tasks.bfc) |
| 09 Trials | What a text was made from, what is stale, results of modules in force | [`wasm/papers.bfc`](../wasm/papers.bfc), [`wasm/code.bfc`](../wasm/code.bfc) |
| 10 Native development | Write, check, prove, run and publish BAIFAI on the machine; rebuild the image from the sources in it | [`box/`](../box), [`wasm/code.bfc`](../wasm/code.bfc) |
| 11 All BAIFAI | HTTP, MCP, credentials, drafts, services and storage are BAIFAI at EL0; start-up, page tables, exceptions, firmware calls, drivers, TCP/IP and the supervision of program and jobs are BAIFAI at EL1. TLS with its cryptography is assembly until somebody outside has assessed a replacement | [`bare/`](../bare), [`metal/`](../metal/README.md), [`hal/arm64/`](../hal/arm64) |
| 12 Toolchain | Compiler of the kernel, assembler, linker, EFI and disk writer in BAIFAI. clang, lld and the Python tools only check them, byte for byte | [`forge/`](../forge) |
| 14 Several processors | Each other processor runs one job at a time, in memory of its own, while the first one serves; requests that wait for a job rest. One task graph on one processor, on four and on three machines | [`metal/cores.bfc`](../metal/cores.bfc), [`tests/measure/graph.py`](../tests/measure/graph.py) |
| 13, 14 Several machines | Tasks move between machines as signed texts that a courier carries; repeated and lost texts do no harm | [`kernel/nodes.bfc`](../kernel/nodes.bfc), [`wasm/nodes.bfc`](../wasm/nodes.bfc) |
| 15 Demonstrations | A shop that four agents change; an order that a power cut interrupts | `tests/security/test_stories.py` |
| 16 Experiments | Two rounds with held-out tasks, planted faults, six controlled experiments, a handover to another provider's agent, a relay through power cuts | [`evolution/studies/interfaces/`](../evolution/studies/interfaces) |
| 17 Targets | Speed, memory, idle time | [`tests/measure/`](../tests/measure) |
| 19, 20 Record | One JSON object for one state of the repository | `tests/measure/record.py`, [`evolution/evidence/`](../evolution/evidence) |

## The last build and its checks

31 December 2026, image `15077573…` (`proof/build_record.json`), which still calls itself 1.2.1. The numbers are in [`evolution/evidence/2026-12-31.json`](../evolution/evidence/2026-12-31.json).

- Security suite: 454 passed under Apple's hypervisor. On Unicorn 357 passed and 97 were left out, each with its reason in `tests/required_tests.json`; nearly all need an interrupt controller.
- The release gate, every other step of `make verify`, the checks of the machine in the browser and of Parley, and the takeover of a disk of release 1.2.1 passed. Three builds in different places gave the same image, disk and description.
- An image with the pages of a site passed `tools/check_baifai_site_emulation.py` as a development build. A branch for a site also has changes that are not here: certificates through DNS, and tests that expect a site in the image.
- A release build made with `--update-proof` says so in its description. Build once more without it before `tools/check_reproducible.py` compares.

## What stays open

- Thirty days without anybody touching the machine: needs the thirty days.
- An assessment of the cryptography by somebody outside. Until then TLS and the cryptography stay assembly (1.8% of the executable bytes), and nobody may call the image all BAIFAI.
- Graviton: every number here comes from emulation or from a virtual machine on a desktop processor. A run costs money and is the operator's decision, as is release 1.3.
- 64 records and 128 files for a machine. In both rounds of the study two of twelve tasks had larger worlds. It needs another format of the volume, new proofs for its rules and a way to take old volumes along.
- 64 MiB at rest: 127 are reserved. A full volume of 6 MiB is held in several copies while it is replaced.
- A number for each version of a file instead of a 64-bit value of its text: see `smallest_counterexample_left` in [`statement.json`](../evolution/evidence/statement.json).
- Other processors run jobs and nothing else. Requests, the program and the disk stay with the first one, and the calls of one message are done one after the other.
- Several processors were only seen in a virtual machine on a desktop processor.

## What a client of release 1.2.1 has to know

The tests of release 1.2.1 were run against this image, with nothing changed but the simulator below them. What differs, apart from names inside of the kernel and the format of the disk:

- A record is a draft of its author until that author commits, as files were before. Others don't see it, a commit of somebody else doesn't publish it, and a restart that would drop it is refused with `409` unless `discard_drafts` is set.
  `uncommitted_by` is told by `adamant_kv_scan` with `source: "staged"`.
- Deciding about the drafts of somebody else needs ADMIN on `/web` and on `/kv`, because they may be both.
- Tasks and their seals outlive a restart, for the time that they were given.
- Refused calls have a log of their own (`refusals` in `adamant_audit_logs`), so none has to be left out, and `denials_not_recorded` stays 0.
- An argument of another type than the schema says is refused with `400` `invalid_arguments`, which names it, where some tools answered `422`.
- An object in a request may have 256 members instead of 64. The machine has more tools, listed for whoever can use them.

## The parts of the program

The state is one value; giving back the old one undoes everything. The head of each file in [`wasm/`](../wasm) says which fields it owns: the table of tasks in `lineage.bfc` (760 bytes a task), orders in
`orders.bfc` (512), the journal in `journal.bfc`, papers in `papers.bfc`. A request goes through `http.bfc`, `calls.bfc` (looks a call up, decides, charges, does it) and, for look, do and run, `act.bfc`.
Every step that needs a right names it as a precondition; [`wasm/gate.py`](../wasm/gate.py) has the list and lets BAIFAI prove it at every call.

## Building and testing

`BAIFAI_ROOT` is a checkout of BAIFAI 2.2.0 with its tools built, `BAIFAI_BIN` its `target/release/baifai`, `PYTHON` a Python 3.10 or newer with `unicorn`.

| Command | What it does |
|---|---|
| `tools/build.py`, `tools/disk.py` | release build with all proofs, disk image. 14 GiB of memory, 5 to 10 minutes |
| `tests/security/run.py --backend hvf` or `unicorn` | the suite against a booted image |
| `make tasks` | proves `kernel/tasks.bfc` and `kernel/nodes.bfc` for every input |
| `make parley-check` | the same program as a local process |
| `make bare-check` | runtime, assembler and tools against independent ones |
| `wasm/gate.py`, `wasm/tests/authorization.py` | no effect without its decision, and breaking a decision is noticed |
| `wasm/build.py`, `wasm/check.py` | the version for a browser against the image |
| `tests/bare/takeover.py --from TREE` | the image of an earlier release writes a disk, this one takes it over, and each refuses what the other has made old. Passes with release 1.2.1 |
| `tools/release_gate.py` | everything that a release needs, checked once more from the files |

No source may change while one of these runs. The browser version refuses orders, branches and compute.
