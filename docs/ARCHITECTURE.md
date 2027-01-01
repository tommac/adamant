# Adamant OS 1.2 — System Architecture

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

The [development plan](../PLAN.md) describes the next experiments. This document describes the existing machine. Judge proposed replacements under the [evolution rules](EVOLUTION.md), including recovery across failed handoffs.

## 1. Design Premise: An Operating System for Autonomous Agents (2027)

Traditional server operating systems inherit a 1970s human-terminal architecture:
character-stream teletypes (`PTY`), stateful command shells (`/bin/sh`), ambient
superuser accounts (`uid=0`), and interactive remote login daemons (`sshd` on
TCP port `22`). When autonomous agents replace humans as the operators,
watchers, and maintainers of cloud servers, the human shell ceases to provide
value and becomes the primary attack surface (command injection, unstructured
screen-scraping, non-transactional state mutation, and ambient credential
leakage).

**Adamant OS** eliminates the shell, `POSIX` userland, `sshd`, `C`, `Rust`,
`Go`, and `Linux` altogether. The entire operating system boots directly from
ARM64 UEFI firmware (`\EFI\BOOT\BOOTAA64.EFI`) into bare-metal AArch64 machine
code: <!--n functions-->229<!--/n--> total BAIFAI functions (<!--n words-->19,907<!--/n--> AArch64 words, checked by
<!--n theorems_machine_code-->244<!--/n--> Lean 4 theorems, <!--n proven_percent-->7.4%<!--/n--> of the executable bytes), one BAIFAI program at EL0 with storage, credentials,
tasks, services, HTTP and MCP, a supervisor in BAIFAI for the start, memory, exceptions, drivers and TCP ([`metal/`](../metal/README.md)), and TLS with its
cryptography in handwritten assembly. The machine code of these three is tested and not proven (`0` bytes of C, `0` bytes of Rust, `0` bytes of Go).

Human end-users consume the **workloads** hosted on Adamant—fast HTTPS/HTTP web
applications, REST/JSON endpoints, and transactional database-backed server
functions—while **agents** exclusively deploy, monitor, and self-heal the
machine over capability-sealed TLS 1.3 channels.

---

## 2. Structural Synthesis: Ideas Adapted from Plan 9 and 9front

Adamant adapts four foundational concepts from Bell Labs Plan 9 and 9front,
re-engineered for machine-to-machine operation:

| Plan 9 / 9front Idea | Adamant OS 1.2 Adaptation |
| :--- | :--- |
| **Per-process private namespaces (`rfork RFNAMEG`)** | Every delegated agent capability seal (`cap_<32 hex>_<32 hex>`) carries an attenuated 8-bit `ns_mask`. Subsystems outside that mask do not return "permission denied": they answer, byte for byte, like a path that does not exist (`404`), and their tools are missing from `tools/list`. A seal can also be limited to one path of `/web` or `/kv`. What an agent changes in `/web` is its own draft until it commits, so two agents each have their own view of the site, as two processes do in Plan 9. |
| **Unified synthetic file trees (`9P`)** | Eight typed kernel trees (`/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, `/sys`) exposed deterministically over TLS 1.3 (`adamant_ns_walk` and binary `/_acp`). |
| **`factotum` holds the keys** | An Ed25519 key, new at every boot, signs attestations with a fixed prefix. A second one, derived from the root key and so the same after a restart, signs orders and what machines tell each other, each with a prefix of its own. The P-256 TLS key signs handshakes and certificate requests for itself; on disk it is in a block sealed under a key from a firmware variable. X25519 keys live for one handshake. Agents request signatures (`SIGN` right; `/factotum/sign` or `ACP` opcode `5`) and mint seals; no interface returns a private key (`403`). |
| **Venti + Fossil content-addressed `/dump` & `rcpu`** | Two volume areas on NVMe are authenticated with HMAC-SHA-256. Up to 8 snapshots are browsable live at `/dump/<0..7>/*` (`405` immutable), and `rcpu` evaluates one of seven built-in handlers. An eighth handler is a module of BAIFAI that the machine has checked and accepted. |

[`NAMES_AND_CREDENTIALS.md`](NAMES_AND_CREDENTIALS.md) explains names, seals, drafts and snapshots with examples.
These are adaptations of published ideas, not compatible implementations:
Adamant does not speak 9P, and its `rfork`, `factotum`, Venti-style `/dump`,
plumber and `rcpu` features share the originals' intent rather than their
interfaces. Adamant is not affiliated with or endorsed by the Plan 9 Foundation
or the 9front project and contains none of their code. Plan 9 is a registered
trademark of the Plan 9 Foundation.

### MCP or 9P

MCP has been the way in since the first commit, and no document gave a reason. The question was asked in December 2026, before
version 1.2.0, and answered like this:

- **What an agent handles well is a small set of names and short texts.** Plan 9 has that idea, and it is kept: one name space
  of paths, the same for files, records, snapshots, keys and the state of the machine, and private to each caller.
- **What carries the requests is a separate question.** A language model does not write to a socket. It writes a tool call as
  text, and a program on its side sends it. That program already exists for MCP in the tools that run agents. For 9P it would
  have to be written and installed for each, and it would still hand the model tool calls.
- **9P keeps state on a connection** (fids, open files, a flush for what is under way). An agent works in single calls with long
  pauses between them, and it may be replaced by another one in the middle. A call that says everything, and that is all done or
  not done at all, suits it better than open, read, write, close.

So MCP stays as the carrier and Plan 9 is the model for what it carries. Programs that want no text have `/_acp`. A 9P server for
people with Plan 9 machines is possible on the same table of rights, and is not planned.

### What an agent needs from an operating system

Before 1.2.0 three agents that knew nothing about the machine were each given a small job on 1.1.1. None finished it cleanly.
Each line below is something they needed and did not have, with what the system does now.

| Need | Before | Now |
| :--- | :--- | :--- |
| Work beside others without doing damage | One staging area for all. A commit published the unfinished work of others, a rollback destroyed it. | Drafts of files and records belong to their author; a commit publishes the caller's only and notices a change made meanwhile. |
| Know what it may do | Rights and expiry were invisible to the holder of a seal. | `you` in the status, and the `instructions` at the start. |
| Pass on less than it has | Whole trees only. | A seal for one path. |
| See what is there | One agent guessed about 2,240 file names. | `/` and every tree can be listed. |
| Be told when it is misunderstood | Unknown arguments were ignored. | They are refused, with the names that exist. Errors carry a hint. |
| Read and write little | A small change took the whole file twice, and finding the place took all files. | `adamant_search` finds the lines, `adamant_edit_file` sends the change alone. The status is short unless `full` is asked for. |
| Know what lasts | Nothing told a durable record from one that a restart would drop. | Such a record shows `uncommitted_by`. A commit and a snapshot name what they made durable. |
| Say all at once what it has decided | One round trip for every call, each with the whole history read again. | `adamant_do` makes up to 32 calls in one message. A seal's list of tools is one text of 4 to 6 KB. |
| Use one name for one thing | The namespace said `/web/x`, the file tools wanted `/x`. | The file tools take both. |
| Leave a trace that the next one can use | The audit log named the tool, not the file. | It names the path or key. |

The same jobs were given to three new agents on 1.2.0 before the last two rows were complete. All three finished. The numbers are
in [`REVIEW_STATUS.md`](REVIEW_STATUS.md). Writing several records in one step was wanted by them, and is what a commit does since records are drafts too.
Not done: a view of the differences between a draft and the published file, and an audit log that can be asked for a part.

---

## 3. Physical 127 MiB Bare-Metal Workspace & 4-Level `W^X` MMU Layout

The first instructions of the image check the exception level and that the
firmware's MMU is on; otherwise it stops before it calls the firmware. An image
entered at EL2 continues at EL1 on tables of its own. At boot,
`metal/uefi.bfc` allocates a 127 MiB workspace, terminates UEFI via
`ExitBootServices`, self-reassembles the BAIFAI kernel twice in RAM
(`Gen1 -> Gen2`, requiring 100% byte identity with the reference image), and
constructs 4-level 48-bit ARMv8 page tables (`L0 -> L1 -> L2 -> L3`, 4 KiB
granule) checked at every page by `bf_mmu_pte_attr` and `bf_mmu_wx_valid`.
If one page cannot be mapped, the boot stops.

```mermaid
flowchart TD
    EFI["Loaded PE32+ Image<br/>RO, executable at EL1 only"]
    G0["WS + 0x0000000 (4 KiB)<br/>UNMAPPED Kernel Stack Guard Page"]
    STK["WS + 0x0001000 .. 0x0040000 (252 KiB)<br/>Kernel Stack: RW+NX"]
    GEN1["WS + 0x0040000 .. 0x0080000 (256 KiB)<br/>Bootstrap Gen-1 Bank: UNMAPPED After Boot"]
    GEN2["WS + 0x0080000 .. 0x00C0000 (256 KiB)<br/>Active BAIFAI Gen-2 Code: RO+X"]
    CTL["WS + 0x00C0000 .. 0x00D0000 (64 KiB)<br/>Control Block: RW+NX"]
    DMA["WS + 0x00D0000 .. 0x0100000 (192 KiB)<br/>NVMe and ENA Queues and Buffers: RW+NX, Non-Cacheable"]
    PT["WS + 0x0100000 .. 0x0200000 (1 MiB)<br/>Page Tables: RO+NX Once They Are in Force"]
    EL0["WS + 0x0200000 .. 0x0240000 (256 KiB)<br/>EL0: 8 KiB for the Self-Test, 4 KiB Stack, the Checked Policy Code for the Program: RO+X at EL0 Only, Unmapped Pages Between"]
    NET["WS + 0x0240000 .. 0x0A00000<br/>Scratch, TCP Receive Buffers, TLS Sessions, One Response: RW+NX"]
    TX["WS + 0x0A00000 .. 0x2400000<br/>16 TCP Transmit Buffers of 128 KiB, 6 of 4 MiB for Long Answers: RW+NX"]
    PSTK["WS + 0x2410000 .. 0x2610000 (2 MiB)<br/>The Program's Stack at EL0: RW+NX, Unmapped Memory on Both Sides"]
    ARENA["WS + 0x2700000 .. 0x7F00000 (88 MiB)<br/>The Program's Memory at EL0: Volume, Snapshots, Drafts, Tasks: RW+NX"]

    EFI --> G0 --> STK --> GEN1 --> GEN2 --> CTL --> DMA --> PT --> EL0 --> NET --> TX --> PSTK --> ARENA
```

`mmu_init_strict_wx` flushes active cache lines, switches `TTBR0_EL1` to the
new L0 root, disables unused `TTBR1_EL1` walks (`TCR_EL1.EPD1 = 1`), and sets
**`SCTLR_EL1.WXN = 1`**. The first CPU runs the network, the program at EL0 and
the disk. Up to seven others run nothing but jobs of the workbench, one at a
time, each with its own page tables and its own block of memory
([`metal/cores.bfc`](../metal/cores.bfc)); without them the first one runs jobs
in slices.

The kernel asks its network card for packets, without a pause while there is work and for 2 ms after it. Then it sleeps between two questions:
250 µs, and 1 ms after a second of silence (`idle_us` in `kernel/scheduler.bfc`). The interrupt of the CPU's timer wakes it; on a machine where that
interrupt does not arrive at boot it never sleeps. The network card's own interrupts are not used: on a server they need the interrupt controller's
translation tables (ITS), and nothing here could test them. `tests/measure/speed.py --rest` measures the share of a processor that an idle machine takes.

---

## 4. Storage, ACID Database, & Built-In Server Functions

A Copy-on-Write volume (`ADMNTCOW`, at most 6 MiB) holds four persistent tables.
Its superblock carries the SHA-256 digest of the volume (called the Merkle root
in the API; it is a single linear hash, not a hash tree), a 64-bit generation,
and an HMAC-SHA-256 over all of its bytes. The MAC key exists only in the
firmware variable `AdamantSeal`, and a second variable, `AdamantFloor`, names the
newest committed volume, so that an older one cannot come back. The
credential verifier and the TLS key are in one block sealed with
ChaCha20-Poly1305. `docs/SECURITY.md` says what this does and does not protect.
A commit goes to the older of two areas, is flushed, read back and compared.
The volume is structurally checked before every use and before every commit.


An answer of up to 128 KiB goes through the buffer of its connection. A longer one borrows one of six; when all are taken, the caller gets
`503` with a text that says that the call was carried out.

Changed files and records wait in a bank of their own, in the program's memory, with their author and the version that they replace.
A commit takes the live volume, puts the caller's drafts into it and writes the result. `wasm/hal.bfc` does the bookkeeping;
`draft_publish_ok` and `draft_quota_ok` in `fs/merkle_cow.bfc` decide.

1. **Inode Directory (128 files)**: Public web assets served by Beacon on
   `:80` and `:443` with FNV-64 `ETag` (`304 Not Modified`), directory `301`
   canonicalization, strict CSP, and HSTS.
2. **Key-Value Store (`64 x 256B`)**: records with 32-bit versions that are never
   issued twice, also after a rollback, a restore or a crash, supporting unconditional writes (`cas_mode=0`), optimistic
   Compare-And-Swap (`cas_mode=1`, returning `409 Conflict` on version skew),
   insert-if-absent (`cas_mode=2`), and prefix/range scans (`adamant_kv_scan`).
3. **Service Table (`16 x 256B`)**: handlers mounted at
   `/api/<service>` (such as atomic counters, accumulators, watermarks, inventory
   floor debits, keyed PRFs, and accepted modules that keep a state). A deployment names the handler's code by
   SHA-256, and the kernel compares it with the running code before every run.
   Handlers are functions of the program at EL0. A run that takes too long, or
   any fault, is ended by the kernel, and what it had not made durable is undone.
4. **Hash-Chained Security Audit Ring (`64 x 128B`)**: a record for every boot,
   change, refused change, minted or revoked seal, and power action, with the
   caller and the request number. Each link is an HMAC-SHA-256 over the previous
   link and the record. Count, first and last link are in the authenticated
   superblock, so changed, removed and reordered records on the disk are noticed.
   At most 16 of the 64 records are refusals; further refusals are only counted.
   Records since the last commit are lost at a crash.
