# Parley: the MCP server of Adamant

**Experimental, not for production.** A website is an interface for people. Parley is the interface for AI: it speaks the
[Model Context Protocol](https://modelcontextprotocol.io) and nothing else. There is no web server, page, port or shell.

Parley is a part of Adamant, not a product beside it. It runs the kernel's own policy modules, storage, services, snapshots and
audit log. Beacon, the web server, is its optional sibling for machines that also have human readers.

## Start it

```bash
make parley
```

This needs the [BAIFAI repository](https://github.com/tommac/baifai) next to this one, or at `BAIFAI_ROOT`, after
`make rebuild` and `make target/dripstone/aot` there. An MCP client starts the program itself. For example, in `.mcp.json`:

```json
{"mcpServers": {"adamant": {"command": "/path/to/adamant/target/parley/parley", "args": ["serve"]}}}
```

For a single request, pass the message as the argument: `parley '{"jsonrpc":"2.0","id":1,"method":"tools/list"}'`.

| Variable | Meaning |
|---|---|
| `PARLEY_DIR` | State directory, an absolute path. Default: `~/.parley`. Each directory is one machine. |
| `PARLEY_SEAL` | Capability seal that limits this process. Not set: the process is the owner. Set but empty, wrong, expired or revoked: only `adamant_about` and `adamant_status` are left. |

## What an agent finds

- **20 tools** for files, key-value records, small services, snapshots, commit and rollback, seals, keys, power and the audit log.
  They are the tools of `POST /mcp` without `adamant_configure`, `adamant_firewall_rule` and `adamant_tls_cert`, which only make
  sense with a network. `adamant_factotum` does not sign certificate requests here.
- **Resources:** every committed file as `adamant://web/<path>`, text as text and everything else as base64, and
  `adamant://about/<topic>`.
- **Protocol versions** 2025-11-25, 2025-06-18 and 2024-11-05. No batches. One message is at most 1 MiB.
- Writes are staged until `adamant_commit`, or `"commit": true`. An answer with `"durable": true` is sent after the volume is on the disk.

Several processes can serve one machine at the same time. The first commit wins. A process with staged changes that comes later gets
`other_session_committed`, nothing of it is written, and `adamant_rollback` shows it the new state. For counters and the like, use
`cas_mode` 1 with `expected_version`.

To give another agent less than you have, mint a seal with `adamant_factotum` (`op: mint_cap`) and start its Parley with the seal in
`PARLEY_SEAL`. `revoke_all` ends all seals at once, also in processes that are already running.

## State directory

`<PARLEY_DIR>/machine/`, mode 0700, holds three files:

| File | Contents |
|---|---|
| `key` | 32 random bytes from which every other key is derived, the time of birth and the instance id |
| `disk.<record>` | the volume in Adamant's format 2, with its rollback floor, seal epoch and an HMAC |
| `now.<record>` | empty; its name says which record is in force |

A commit writes a new `disk.` file, flushes it and renames `now.<old>` to `now.<new>`. The rename succeeds for one process only and is the
moment of the commit.

## What is BAIFAI and what is not

| Part | Written in |
|---|---|
| Kernel policy, from `kernel/`, `fs/`, `db/`, `crypto/`, `net/` and `services/`, unchanged | BAIFAI |
| Storage, cryptography, tools, JSON: `../wasm/{lib,crypto,x509,text,authority,hal,ledger,json,tools}.bfc`, shared with the browser build | BAIFAI |
| MCP over standard input and output, state directory: `parley.bfc`, `main.bfc` | BAIFAI |
| Tests: `check.bfc` | BAIFAI |
| Compiler and C11 backend, from the BAIFAI repository | BAIFAI |
| Process start, pipes, files, clock and random bytes: BAIFAI's stock host (`runtime/baifai_shim.c`) | C, part of BAIFAI |

The backend translates the compiled BAIFAI to C, and the system's C compiler makes the program. This directory has no C and no Python.
Once per new machine Parley runs `/bin/mkdir -m 700`, because BAIFAI cannot yet create a private directory
(`BFC-FS-MODE-020` in [`../evolution/feedback.json`](../evolution/feedback.json)).

## Limits

- **Tested, not proven.** The Lean proofs of Adamant are about its ARM64 machine code. They do not cover this build.
- **Whoever can read the state directory is the owner.** A seal limits an agent only if that agent cannot read the directory or start
  programs as the same user.
- **An old copy is not noticed.** Damage to the volume is found and refused. Putting back an older copy of the whole directory is not.
- **Memory:** about 0.3 GB after the start and up to about 0.75 GB later, because BAIFAI's runtime collects garbage only above 256 MB
  (`BFC-HOST-ARENA-021`).
- **Not on the bare-metal image.** There, MCP is still assembly inside Beacon at `POST /mcp`. BAIFAI's ARM64 backend compiles integer functions
  only and has no byte strings or lists (`BFC-NATIVE-BYTES-019`).
- **Only on the same computer.** An agent elsewhere needs a connection that carries standard input and output, such as SSH.
- Seals expire by the computer's clock. Setting it back makes them last longer.
- Private-key arithmetic is not constant time. Audit entries since the last commit are lost when the process ends.
- Control characters in key-value records, other than tab and line ends, read back as spaces.

## Tests

```bash
make parley-check
```

The tests are written in BAIFAI. They cover:

- the protocol, seals, resources, several sessions at once, and damaged messages
- processes that race to create a machine, and to raise one counter
- damaged key and volume files
- a disk that kills the process or fails at any one step of four commits: what is found afterwards is always a whole state, and never
  one older than the last commit that was reported as durable
