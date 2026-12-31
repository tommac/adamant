# Parley: the MCP server of Adamant

**Experimental, not for production.** A website is an interface for people. Parley is the interface for AI: it speaks the
[Model Context Protocol](https://modelcontextprotocol.io) and nothing else. There is no web server, page, port or shell.

Parley is a part of Adamant, not a product beside it. It runs the kernel's own policy modules, storage, services, snapshots and
audit log. Beacon, the web server, is its optional sibling for machines that also have human readers.

## Start it

```bash
make parley
```

This needs a Mac with Apple silicon and the [BAIFAI repository](https://github.com/tommac/baifai) next to this one, or at `BAIFAI_ROOT`,
after `make rebuild target/dripstone/native` there. An MCP client starts the program itself. For example, in `.mcp.json`:

```json
{"mcpServers": {"adamant": {"command": "/path/to/adamant/target/parley/parley", "args": ["serve"]}}}
```

For a single request, pass the message as the argument: `parley '{"jsonrpc":"2.0","id":1,"method":"tools/list"}'`.

| Variable | Meaning |
|---|---|
| `PARLEY_DIR` | State directory, an absolute path. Default: `~/.parley`. Each directory is one machine. |
| `PARLEY_SEAL` | Capability seal that limits this process. Not set: the process is the owner. Set but empty, wrong, expired or revoked: only `adamant_about` and `adamant_status` are left. |

## What an agent finds

- **22 tools** for files, a text search over them, key-value records, small services, snapshots, commit and rollback, seals, keys,
  power and the audit log.
  They are the tools of `POST /mcp` without `adamant_configure`, `adamant_firewall_rule` and `adamant_tls_cert`, which only make
  sense with a network. `adamant_factotum` does not sign certificate requests here.
- **Resources:** every committed file as `adamant://web/<path>`, text as text and everything else as base64, and
  `adamant://about/<topic>`.
- **Protocol versions** 2025-11-25, 2025-06-18 and 2024-11-05. No batches. One message is at most 1 MiB.
- Files are written as **drafts** that only this process sees, until `adamant_commit` publishes all of them in one step, or
  `"commit": true` on the writing tool does. The commit answers with the files and records that it made durable. An answer with
  `"durable": true` is sent after the volume is on the disk.
- A client may send several requests without waiting. The answers come in the same order, but can arrive together. The answer to a commit is
  sent before the next commit flushes its volume.
- An argument that a tool does not know is refused by name, instead of being ignored.
- `adamant_status` is short; `"full": true` adds the Merkle root, the counters and the digests of the service handlers.

Several processes can serve one machine at the same time. Files and records that are not committed are drafts of the process that wrote
them. A draft remembers the version that it was made from. When somebody has published another version meanwhile, the commit answers
`409 draft_conflict` with the path or key and changes nothing. Changes under other names do not disturb a draft. For services the first
commit wins: a process that has deployed or called one before somebody else committed gets `other_session_committed`, nothing of it is
written, and `adamant_rollback` without `path` and `key` shows it the new state. For counters and the like, use `cas_mode` 1 with
`expected_version`.

To give another agent less than you have, mint a seal with `adamant_factotum` (`op: mint_cap`) and start its Parley with the seal in
`PARLEY_SEAL`. With `path` instead of `ns_mask` the seal is limited to one part of `/web` or `/kv`, for example `/kv/orders/`.
The machine remembers who made which seal, also after a restart: `list_caps` shows the seals made from yours, and `revoke_cap` with
`principal`, the `id` that `mint_cap` answered, ends one of them and every seal made from it. Others go on. `revoke_all` ends all seals at
once. All of this counts at once, also in processes that are already running, and no rollback or restored snapshot brings an ended seal
back. At most 64 seals are live, each at most 16 steps from the owner.

`op: journal` shows the newest durable steps of the caller and of the seals made from its own: commits, snapshots, and seals made or
ended, each with its time, principal, result and cost. An entry lasts together with its step, and no rollback or restored snapshot
removes it. The owner can say with `for`, when it mints a seal, who asked for it. This is the first part of [a larger goal](../docs/AGENT_OS_GOAL.md).

**Seals from version 1.2.0 and earlier end with this version.** Their machine did not write down who made them, so they can't be checked.
Mint new ones. Files, records and everything else are kept. Once this version has written to a state directory, 1.2.0 reports it as damaged
and changes nothing.

## State directory

`<PARLEY_DIR>/machine/`, mode 0700, holds three or four files:

| File | Contents |
|---|---|
| `key` | 32 random bytes from which every other key is derived, the time of birth and the instance id |
| `disk.<record>` | a head with the rollback floor, seal epoch, the table of who made which seal, the journal and an HMAC, then the volume in Adamant's format 2. When only the head has changed, the file has the name of the record with the volume instead, and that one stays |
| `now.<record>` | empty; its name says which record is in force |

A commit writes a new `disk.` file, flushes it and renames `now.<old>` to `now.<new>`. The rename succeeds for one process only and is the
moment of the commit.

## What is BAIFAI and what is not

| Part | Written in |
|---|---|
| Kernel policy, from `kernel/`, `fs/`, `db/`, `crypto/`, `net/` and `services/`, unchanged | BAIFAI |
| Storage, cryptography, tools, JSON: `../wasm/{lib,crypto,x509,text,authority,hal,ledger,json,tools,lineage}.bfc`, shared with the browser build | BAIFAI |
| MCP over standard input and output, state directory: `parley.bfc`, `main.bfc` | BAIFAI |
| Tests: `check.bfc` | BAIFAI |
| Compiler, and the backend that writes the finished and signed program: `toolchain/native.bfc` in the BAIFAI repository | BAIFAI |
| Process start, pipes, files, clock, random bytes and memory: BAIFAI's runtime, `toolchain/native_rt.bfc` there | BAIFAI |

No C compiler, assembler or linker takes part, and nothing in the program was written in C, Python or Rust. Outside it, these are not BAIFAI:
macOS's system library `libSystem`, which the program calls; `make` and the shell; and BAIFAI's bootstrap host, a Rust program that runs the
compiler during the build and compares its result with its own.
Once per new machine Parley runs `/bin/mkdir -m 700`, because BAIFAI cannot yet create a private directory
(`BFC-FS-MODE-020` in [`../evolution/feedback.json`](../evolution/feedback.json)).

## Limits

- **Tested, not proven.** The Lean proofs of Adamant are about its ARM64 machine code. They do not cover this build.
- **Whoever can read the state directory is the owner.** A seal limits an agent only if that agent cannot read the directory or start
  programs as the same user.
- **An old copy is not noticed.** Damage to the volume is found and refused. Putting back an older copy of the whole directory is not.
- **Only on Macs with Apple silicon.** BAIFAI's backend writes programs for macOS on ARM64. The earlier way through C, which other systems
  could have used, is gone from BAIFAI (`BFC-NATIVE-TARGETS-033`).
- **Memory:** about 0.06 GB after the first answer, up to about 0.26 GB in ordinary use and up to about 0.42 GB when the machine is full
  (`BFC-HOST-ARENA-021`).
- **Not on the bare-metal image.** There, MCP is still assembly inside Beacon at `POST /mcp`. The backend that makes the image's checked
  ARM64 code compiles integer functions only and has no byte strings or lists (`BFC-NATIVE-BYTES-019`). The one that builds Parley writes
  programs for macOS.
- **Only on the same computer.** An agent elsewhere needs a connection that carries standard input and output, such as SSH.
- Seals expire by the computer's clock. Setting it back makes them last longer.
- Private-key arithmetic is not constant time. Drafts and audit entries since the last commit are lost when the process ends. What made
  something last is in the journal, which loses nothing.
- Control characters in key-value records, other than tab and line ends, read back as spaces.

## Tests

```bash
make parley-check
```

The tests are written in BAIFAI. They cover:

- the protocol, seals, seals for one path, drafts, search, resources, several sessions at once, and damaged messages
- processes that race to create a machine, and to raise one counter
- who made which seal: four runs of 100 random mints, endings and restored snapshots, each step on a machine just loaded from the disk,
  against a model of what has to be live, with exactly one journal entry for each durable step; a full table; records of the format before; and tables with a broken way to the owner
- the journal: who may read which entries, more than it keeps, and a process with uncommitted records while another one makes seals
- damaged key, head and volume files, and a missing one of each
- a disk that kills the process or fails at any one step of four commits: what is found afterwards is always a whole state, and never
  one older than the last commit that was reported as durable. The same while seals are made and ended: whatever was answered is in the
  table and in the journal. Each step there is flushed to the disk as in normal use
