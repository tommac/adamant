# Adamant's program for a machine without an operating system

`make bare` compiles the same BAIFAI sources as Parley and the browser build (`kernel/`, `wasm/`) into one position-independent ARM64 file,
`target/bare/adamant.img`. A supervisor at EL1 enters it at its first byte, at EL0, gives it a fixed range of memory and hands over one message at a time.
The program has storage, credentials, tasks, branches, orders, drafts, services, HTTP and MCP. Drivers, TCP, TLS and page tables are the supervisor's.

**State of 30 December 2026:** the supervisor is a test harness (`tests/bare/machine.py`). The image that boots, `hal/arm64/`, still answers with its assembly.

| File | What it is |
| :--- | :--- |
| `target.bfc` | what differs from BAIFAI's own native backend: how a program starts, and the file it becomes |
| `rt.bfc` | what differs from BAIFAI's own native runtime: memory of a fixed size, traps, the disk, and the calls of the supervisor (listed at its top) |
| `merge.bfc` | puts these declarations in the places of those with the same names; a name that isn't there stops the build |
| `store.bfc` | order of the writes: volume, flush, head, flush |
| `machine.bfc` | the messages: start, and one HTTP request (both described at its top) |
| `tools.bfc`, `main.bfc`, `image.bfc` | the tools that this build has, the entry points, and generated texts (`wasm/sync_text.py`) |

## What it does when something runs out

A call that needs more memory than there is ends by a trap. The state is that from before the call, and the next call works. If that call had written the disk already,
the program starts again from the disk. A call that runs too long is ended by the supervisor in the same way.

## Checks

`make bare-check` runs them all. `BARE_CPU=hvf` uses the processor of this Mac at EL0, otherwise Unicorn emulates one.

| Check | What it compares |
| :--- | :--- |
| `tests/bare/tuned.py` | the fast byte routines in `rt.bfc` with the plain functions they stand for, on random calls |
| `tests/bare/transcripts.py` | Parley as a freestanding program with the answers in `parley/check.bfc` |
| `tests/bare/arena.py` | memory that runs out, runs that are ended from outside, power cuts, and 10,000 calls |
| `wasm/tests/security.py` | the kernel's security suites on this program; each one that doesn't apply is named with its reason |
| `tests/bare/entries.py` | Parley's sessions over HTTP and MCP, with the answers that Parley gives |
| `tests/bare/disk.py` | what lasts, a power cut and a trap at every step, damaged disks, and the volume of version 1.2.1 |

## Limits

- The cryptography in BAIFAI doesn't take the same time for all secrets. TLS keys stay with the supervisor; the MAC keys of seals and storage are used here.
- Snapshots are kept in memory as well as on the disk.
- Without a clock, the time that the machine was off doesn't count for seals.
- The garbage collector runs only when one of the program's functions is entered. A quarter of half the heap is all that may be made in between.
- `native --plain` leaves the fast routines out. Nothing proves that they do the same; 160,000 calls are compared.
