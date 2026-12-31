# Adamant OS 1.2 — Zero-Shell AI Agent Protocol (`ACP` & `MCP`)

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

Adamant exposes **no SSH port, no PTY, and no shell**. Authorized AI agents
interact with any Adamant instance over Native TLS 1.3 (`https://<host>:443`)
through two complementary machine interfaces:

1. **Auto-Discovery**: `GET https://<host>/.well-known/adamant.json` (and `/llms.txt`)
2. **Binary Machine-to-Machine ACP (`POST https://<host>/_acp`)**: Fixed 64-byte
   binary state-vector & volume digest frames (`0` bytes of JSON/ASCII).
3. **31-Tool Namespace MCP Portal (`POST https://<host>/mcp`)**: Standard
   Streamable HTTP Model Context Protocol (`2025-03-26`) for zero-client-code
   agent onboarding.

Where only AI uses the machine, [`parley/`](../parley/README.md) offers the MCP
tools without a web server, over standard input and output. It is a program for
macOS so far, not a part of the bare-metal image; sections 1 and 2 are about the image.

Port 80 answers discovery and `adamant_about` only. Every other control request
there, and every request with an `Authorization` header, gets `403`
(`tls_required`). A request carries one credential, once: the owner token or a
seal `cap_<32 hex>_<32 hex>`, followed by its path if it is limited to one. A request has at most 131,056 bytes, head included;
a longer one gets `413`. In JSON a file counts with its escapes.

---

## 1. Binary Agent Capsule Protocol (`POST /_acp`)

### 64-Byte Little-Endian Request Header (`ADMNTACP`)

| Offset | Type | Field | Description |
| :--- | :--- | :--- | :--- |
| `+0x00` | `u64` | `magic` | `0x504341544E4D4441` (`"ADMNTACP"`) |
| `+0x08` | `u32` | `opcode` | `1=STATE_VEC`, `2=KV_GET_BIN`, `3=KV_PUT_CAS_BIN`, `4=RCPU_EVAL_BIN`, `5=FACTOTUM_SIGN_BIN`, `6=COMMIT_MERKLE` |
| `+0x0C` | `u32` | `flags` | `bit 0`: auto-commit to NVMe (needs `COMMIT`); `bits [2:1]`: `cas_mode` (`0=any`, `1=if_ver_eq`, `2=if_absent`) |
| `+0x10` | `u64` | `cap_word` | The first 16 hex digits of a seal inside the frame, as a number, or `0` when the credential is in the `Authorization` header |
| `+0x18` | `u64` | `cap_ext` | The next 16 hex digits of that seal (serial and expiry), or `0` |
| `+0x20` | `u64` | `arg0` | `key_len` (opcode `3`) or `handler_op` (`1..8`, opcode `4`) |
| `+0x28` | `u64` | `arg1` | `expected_version` (opcode `3`) or `req_param` (opcode `4`) |
| `+0x30` | `u64` | `reserved0` | `0` |
| `+0x38` | `u64` | `payload_len` | Byte length (`0..16384`) immediately following the 64-byte header |
| after the payload | `16B` | `cap_tag` | The 32 hex digits behind the second `_`, as bytes, only if `cap_word` is not `0`. The length of the request has to be exact |

`STATE_VEC` (`1`) is public. The other opcodes need the tree and the right of the MCP tool they mirror: `/kv` `READ`
(`2`), `/kv` `WRITE` (`3`), `/srv` `EXEC` (`4`), `/factotum` `SIGN` (`5`), and `COMMIT` with every tree that has staged
changes (`6`). Opcode `5` signs `"ADAMANT-ATTEST-v1"`, a zero byte, the length as `u32` and the payload (at most 4096
bytes) with the attestation key; a verifier has to add that prefix.

### 64-Byte Little-Endian Response Header + Raw Binary Payload

| Offset | Type | Field | Description |
| :--- | :--- | :--- | :--- |
| `+0x00` | `u64` | `magic` | `0x504341544E4D4441` (`"ADMNTACP"`) |
| `+0x08` | `u32` | `status` | HTTP status: `200`, `400`, `401`, `403`, `404`, `409`, `413`, `429`, `503` (storage refused), `507` (commit failed) and others |
| `+0x0C` | `u32` | `result_len` | Trailing binary payload length (`48` for `STATE_VEC`, `64` for Ed25519 signature, or `val_len`) |
| `+0x10` | `u64` | `exec_state` | Live 64-bit BAIFAI executive register (`x21`) |
| `+0x18` | `u64` | `result_u64` | Tuple CAS version, capsule return register, committed generation, or audit chain head |
| `+0x20` | `32B` | `merkle_root` | SHA-256 digest of the live volume |

---

## 2. 31-Tool Namespace MCP Portal (`POST /mcp`)

`tools/list` answers the owner with all 31 tools and their schemas, and nobody with the public ones. A seal gets `adamant_look` and `adamant_do`, and `adamant_run` when it may use
the workbench: together about 5 KB instead of 15 to 25. They are described [below](#look-do-run). `adamant_do` shows only the members that the seal can use.
Every other tool can still be called by its own name or through `calls`, with the same result; `adamant_look` with `"about": "calls"` has one line for each of these that the seal can make.
A tool that the seal cannot use is refused when it is called.
`initialize` tells a seal in its `instructions` where it stands: who it is, what it may do, its note, what has happened, and the names of what is published. `adamant_status` says under `you` who is calling,
and `adamant_about` has the topics `changes` (drafts, commits, several agents) and `rights` (seals, trees, paths).

An argument that a tool does not have is refused as `unknown_argument`, with the names it accepts. One that is missing or of another type is refused as `invalid_arguments`, with its name (`order.amount`) and the type
expected. Both hold for the innermost fields too. Nothing is ignored; `null` is the same as not given. Errors
that a caller can correct carry a `hint`.

| Tool | Required `rfork` Namespace | Required Right | Purpose |
| :--- | :--- | :--- | :--- |
| `adamant_about` | Public, also on port 80 | — | Documentation by topic |
| `adamant_look` | Any valid credential | `READ` on `/web` and `/kv` for what it shows | Reads files, records, orders, history and the caller's standing as plain text, see [below](#look-do-run) |
| `adamant_do` | Any valid credential | What each call or part of the act needs | One act, all of it or nothing, or several calls in one message, see [below](#look-do-run). It allows nothing itself |
| `adamant_run` | `/web` (`bit 0`) | `READ` (`1`); its time comes from the budget `steps` | Evaluates a function of an accepted module, up to 40 times in one call |
| `adamant_status` | Public | — | Generation, counts, storage state (`durable`, `storage`) and `you`. With `"full": true` also MMU, TLS, `storage_reason`, volume digest, health, and `service_handlers`, the `module_sha256` of every handler. REST and `/sys/status` always show everything |
| `adamant_ns_walk` | The tree of the path; in `/dump/<0..7>/web` and `/kv` also `/web` or `/kv` | `READ` (`1`), for `"op": "write"` also `WRITE` | `/` lists the caller's trees, and a tree what is in it. Walk `/web/*`, `/kv/*`, `/dump/<0..7>/*` (snapshots), `/factotum/pub`, `/net`, `/srv`, `/plumb`, `/sys` |
| `adamant_factotum` | `/factotum` (`bit 3`) | `pubkeys`: `READ`; `sign`, `sign_p256`: `SIGN` (`256`); `mint_cap`, `list_caps`, `revoke_cap`, `give`: `ADMIN` (`64`), or a seal with `seals` in its budget; `journal`: `ADMIN`; `revoke_all`, `settle`: owner only | Public keys, attestation signatures (prefixed as above), certificate requests for the machine's own TLS key, seals (`ns_mask` or `path`, `rights`, `ttl_s`, `write`), revocation of seals. A seal made from another one never has more rights, paths or budget than that one |
| `adamant_task` | A seal, for itself and those made from it | — | What the seal is for: goal, checkpoint, branch, handing on, adoption, and messages (`about` topic `tasks`) |
| `adamant_code` | — | `READ` on `/web` for every module that a call uses; its time comes from the budget `steps`; `publish`: `READ`, `WRITE` and `COMMIT` on `/web`, for the path of the source | Find, check, publish and run BAIFAI modules on the machine, and rebuild its image from the sources that it carries (`about` topic `code`). Only the ARM64 image has the compiler and prover |
| `adamant_node` | `/net` (`bit 4`) | `CONNECT` (`32`); `admit`, `remove`: `ADMIN` (`64`) | Work and messages between machines (`about` topic `machines`). Not from a branch |
| `adamant_tls_cert` | `/factotum` (`bit 3`) | `WRITE\|ADMIN` (`66`) | Install a certificate chain for the machine's P-256 key |
| `adamant_rcpu_eval` | `/srv` (`bit 5`), with a key also `/kv` | `EXEC` (`4`), with a key also `READ`, and `WRITE` if the handler stores its result | Run a built-in handler once at EL0 with an instruction limit |
| `adamant_plumb` | `/plumb` (`bit 6`), and `/kv` if the service uses a key | `WRITE` (`2`), and the rights on `/kv` the service would use | Send an event to a service deployed with `plumb` |
| `adamant_list_files` | `/web` (`bit 0`) | `READ` (`1`) | List published files with sizes and FNV-64 ETags. `"source": "staged"` lists the drafts: path, change, author, conflict. `prefix` limits the paths; `texts` (up to 16,384) adds the text of every file that has at most that many bytes |
| `adamant_get_file` | `/web` (`bit 0`) | `READ` (`1`) | Read a text file and its ETag: `live`, or `staged` for the caller's draft, or with `principal` somebody else's. A binary one answers `415`: fetch it with `GET` |
| `adamant_search` | `/web` (`bit 0`) | `READ` (`1`) | Every line of a text file that contains `text` (1 to 128 bytes, case counts): path, line number, and up to 200 bytes of the line. `prefix` limits the paths, `"source": "staged"` takes the caller's drafts instead of the files that they replace. At most 100 lines; `more` says that there are others |
| `adamant_put_file` | `/web` (`bit 0`) | `WRITE` (`2`) | Draft a whole file. `if_etag` refuses unless the file is still the version that was read |
| `adamant_edit_file` | `/web` (`bit 0`) | `READ\|WRITE` (`3`) | Replace `old` by `new` in a file. `old` has to occur exactly once, unless `all` is `true` (`409` otherwise). The result is a draft |
| `adamant_delete_file` | `/web` (`bit 0`) | `WRITE` (`2`) | Draft the removal of a file |
| `adamant_kv_get` | `/kv` (`bit 1`) | `READ` (`1`) | Read a record and its 32-bit version, the caller's own draft first. `uncommitted_by` is there while the value is not committed, and names the principal who wrote it |
| `adamant_kv_put` | `/kv` (`bit 1`) | `WRITE` (`2`) | Draft a record, or Compare-And-Swap (`409` on version mismatch) |
| `adamant_kv_scan` | `/kv` (`bit 1`) | `READ` (`1`) | List records by prefix, each as `adamant_kv_get` shows it |
| `adamant_service_deploy`| `/srv` (`bit 5`) | `EXEC` (`4`); `public`: `ADMIN`; `plumb`: `EXEC` on `/plumb`; `kv_read`, `kv_write`: `READ`, `WRITE` on `/kv` | Mount a handler at `/api/<name>`. `module_sha256` has to be the digest of its code; for handler 8 it is that of an accepted module, and `ADMIN` is needed |
| `adamant_snapshot_create`| `/dump` (`bit 2`) and every tree with uncommitted results of services, services or settings | `COMMIT` (`8`) | Commit them, and keep the published state in one of 8 slots. `records` names those that became durable. Drafts of files and records stay drafts |
| `adamant_snapshot_restore`| `/web`, `/kv`, `/dump`, `/srv`, and `/sys` if it has uncommitted settings | `COMMIT\|ADMIN` (`72`) | Return files, records and services to slot `<slot>`. Drafts stay drafts; `your_drafts` counts the caller's, which the next commit publishes |
| `adamant_commit` | `/web` or `/kv`, wherever the caller has drafts, and every tree with uncommitted services or settings | `COMMIT` (`8`); with `principal` also `ADMIN` on `/web` and `/kv` | Publish the caller's drafts, all or none, and write, flush and read back. `published` counts the files, `files` and `records` name what was committed, as far as the caller may read it, `durable` says whether it is on the disk |
| `adamant_rollback` | `/web` or `/kv` | `WRITE` (`2`); with `principal` `COMMIT\|ADMIN` (`72`) on both | Drop the caller's drafts, or with `path` or `key` one of them |
| `adamant_configure` | `/sys` (`bit 7`), for the firewall also `/net` | `ADMIN` (`64`); `rotate_token`: owner only | CSP, cache policy, firewall, ACME HTTP-01, or a new owner token |
| `adamant_firewall_rule` | `/net` (`bit 4`) | `ADMIN` (`64`) | IPv4 CIDR block and SYN burst limit |
| `adamant_audit_logs` | `/sys` (`bit 7`) | `READ` (`1`) | Read the hash-chained audit ring. An event names the path or key it was about, if the reader may read that tree |
| `adamant_system_power` | `/sys` (`bit 7`) | `UPGRADE` (`128`)| Commit, then `reboot` or `shutdown`. With `"commit": false` it discards what is uncommitted. While others have drafts it answers `409`, unless `discard_drafts` is `true`, which needs `COMMIT` and `ADMIN` on `/web` and `/kv`. `ab_upgrade` answers `501`: the machine cannot verify an image |

### Look, do, run

These three are what an agent with a seal is shown. They replaced one list of all calls after a comparison on the same tasks, in which that list lost
(`evolution/studies/interfaces/RESULTS.md`). An agent reads, decides, and says once what is to be true afterwards:

```json
{"write": {"/hours.html": "9 to 18", "hours": "9-18"}, "edit": {"/index.html": [["9 to 17", "9 to 18"]]},
 "order": [{"to": "suppliers/acme", "amount": 1200, "for": "signs"}], "from": ["hours/*"], "note": "Signs come on Friday"}
```

- **Names.** `/hours.html` is a file, a name without `/` in front is a record. `a/` is the list of what lies below `a/`, `a*` the texts of all that begin so, `o3` order 3, `k1` a kept act.
- **All or nothing.** An act is made of the calls that the other tools make, each decided, charged and written down by itself, on a copy of the state. The copy becomes the state with one
  commit when all of them went well. Otherwise nothing changes, no order goes out and nothing is spent. There are no drafts to publish. Somebody who still has drafts from other tools is asked to commit or drop them first.
- **Told once.** An act that rests on something that has changed since the caller read it, that would replace a text which the caller has not read, or that orders from a recipient for whom there are orders which the caller was not shown, is
  answered with `409`, the texts in question, and a name such as `k1`. `{"use": ["k1"]}` then does it, and what stands beside `use` takes the place of the same in it.
  What a session has read starts empty with `initialize` and with a handoff.
- **Orders.** The same recipient, amount and purpose is the same order and is not placed twice, also not by the next holder of the seal.
- **`from`** says what the written texts were made from, for all of them or for each name. When a source changes later, everybody who looks at the text sees `STALE` behind its name, with the sources. Left out, everything counts that the session has read.
- **`give`** makes a key for a helper, out of the caller's own rights and budget: `for`, `write`, `order`, `compute` (it may let other machines compute), `give` (it may have helpers of its own), `hours`. Every helper gets bounded shares: at most 60 writes, 2 MB and 600 seconds of the workbench,
  and never more than a fifth of what the caller has left. **`end`** takes one back with what was not spent.
- **Code.** `write` and `edit` of `/code/<module>.bfc` go the way of [`publish`](#a-module-in-force): the module and all that link it are compiled, proved and tested before anything of the act is done.
  A new module is held to what its own source promises from then on. A module with a requirement on record has to keep it. Whoever has `WRITE` and `UPGRADE` on `/web` may replace the requirement: the first
  try is refused and says which promise would go, `use` does it. A new module that does not pass can be published as a text with `use`; it is not accepted then, and `adamant_run` does not run it.
- **`keep`** checks the act and keeps it without doing it: What if.
- In a branch an act changes the branch. Orders, helpers and modules in force are not possible there.
- **`adamant_look`** without arguments shows where the caller stands and everything that is published, if it is short. `find` shows lines with a word (`a|b` either of them), `history` what was done and by whom, with the names that an act published as far as the reader may see them, `skip` goes on in a long text.
  Texts stand between `<mark name>` and `</mark>`, with another random `mark` in every answer, so that a text cannot end itself and go on as if the machine spoke. What stands there is data.
- **`adamant_run`** takes `module`, `function`, `with` (a list of argument lists) or `each` (`"1..40"`), and gives one line for each result.

Answers of the three are plain text. A call that needs the workbench is answered when its work is done, for up to eight seconds; everybody else is served meanwhile. After that, or when eight requests
wait already, the answer says `working` like that of any other tool, and the same message sent again goes on. The arguments in `with` or `each` are worked out at the same time where the machine has several
processors, and so are calls that are sent on connections of their own.

### Several calls in one message

`adamant_do` takes `calls`, a list of up to 32 objects. Each has `do`, the name of a tool without `adamant_`, and that tool's arguments:

```json
{"calls": [{"do": "put_file", "path": "/web/hours.txt", "content": "9 to 18"}, {"do": "kv_put", "key": "hours", "value": "9-18"}, {"do": "commit"}]}
```

- They are made in their order, each exactly as if it had come alone: the same rights, the same entry in the audit log, the same cost to the budget. `answers` has one answer for each, `done` counts them.
- The first refusal ends the message. What was done before it stays done; drafts are not published. With `"go_on": true` the rest is made too.
- A message with an unknown tool, an unknown argument or something that is not a call does nothing at all.
- It is no transaction. What has to happen together is drafted and committed once.
- The calls of one message are done one after the other. When one has to wait for the workbench or for other machines, the answer says `working` with the answers so far, and the same message sent again goes on from there. A call that was done is not done twice.
- `calls` and the members of an act do not go together in one message. Without either it answers like `adamant_look` without arguments.
- An answer of more than 32,000 bytes is replaced by its length, and has to be asked for alone.

### One connection for several messages
Over TLS, a request with `Connection: keep-alive` gets an answer with the same field, `Keep-Alive: timeout=5`, and the connection stays open for the next
request. That saves the handshake, which is most of the time of a short call. Without the field the connection ends with the answer, as before.

- Every request shows its credential again. Nothing about the last one is kept, so a seal that has been revoked is refused at the next request.
- The machine closes the connection after 6 seconds without a request, after 100 answers, and after an answer with a status from 400 on. It says so with
  `Connection: close` or, when it has waited, with TLS's `close_notify`.
- One address keeps at most 6 connections, and the machine 9 of its 16. Beyond that the answer says `close`.
- One request at a time: the next one after the answer to the last.

A JSON string may hold every character but U+0000. Control characters come back as `\u00XX`. `adamant_code` takes byte strings as `{"bytes": "<hex>"}`.

### Names of files

A file has the name that a browser asks for, such as `/hours.txt`. Every tool also takes the name that the namespace has for it, `/web/hours.txt`, which is how `write` limits, references and
messages name it. A file that really lies below `/web/` is `/web/web/...`. `GET` over HTTP takes a path as it is.

### A module in force

`adamant_code` with `"op": "publish"` and `module` checks the caller's draft of `/code/<module>.bfc`, or `source`, against the requirement on record or that of the caller's goal. When it compiles, is proved
and passes, the source and the compiled module are committed together, and so is every module that links it, after the same check. Otherwise nothing changes. The caller needs to be able to
write the source. The compiled `/code/<module>.bf` is made by the machine; somebody's own draft of it is refused.
The requirement stays: only the owner, a task that was given one, or an act of somebody with `WRITE` and `UPGRADE` on `/web` can change it.

### Drafts

A changed file or record is a draft and belongs to the principal who changed it, until that principal commits. Nobody else is served a
draft. It remembers the version that it was made from: the ETag of a file, the number of a record. If somebody published another version
meanwhile, the commit answers `409` `draft_conflict` with the `path` or `key` and publishes nothing. To resolve it, read what is
published and write your version again, a file with `if_etag` set to its ETag, or drop the draft with `adamant_rollback` and `path` or
`key`. What already is as the draft wants it is no conflict. Compare-And-Swap (`cas_mode`, `expected_version`) is judged by what the
caller sees, its own draft included, and once more by the commit: two clients with one key don't overwrite each other's draft. The version
of the published record is taken too once it is another one than the draft was made from; that resolves the conflict. All drafts share 3 MiB for the texts, and a seal can use half of the
128 files and of the 64 records.

A record that the caller has drafted shows `uncommitted_by`. So does one that a service stored: such a result is in force for everybody at
once, and the next commit makes it last, whoever makes it (`0` is a service that a stranger called). Services and settings
have no drafts either: they are in force at once.

`"commit": true` on any tool is the same act as `adamant_commit`. The caller also needs `COMMIT` and every tree that has
uncommitted services or settings, whoever changed them, and without them the call is refused with `403` or `404` before anything changes.
A commit that the disk does not confirm answers `507`, or `503` if the volume was refused at boot. After a `507` the new state
may still be on the disk: commit again, or restart, before you rely on either.

`staged_dirty` in the status is `true` while anybody has a draft, and while a record that a service stored is uncommitted. Such records block nobody: they
go to the disk with the next commit, whoever makes it.

Refusals are whole: a call that is refused changes nothing.

- `adamant_configure` and REST `/config` answer `422` when one member cannot be used: a `rotate_token` that is not
  20 to 95 printable ASCII characters without spaces, that has the form of a seal or of a bootstrap token (43 base64url
  characters), or that `rotate_token_confirm` does not repeat; or only one of `acme_token` and `acme_key_auth`.
- `adamant_service_deploy` answers `400` to `proven_total`, `bf2_valid`, `sig_valid` and `forbidden_effect`: a caller's
  statement about code is no evidence. A flag is `true` or `false`, nothing else.
- `adamant_firewall_rule` answers `422` unless `deny_ipv4`, `deny_mask` and `syn_burst_cap` are plain integers
  (`203.0.113.9` is `3405803785`), the mask is `0` or a contiguous prefix of `/8` or longer, a new address has a
  mask, and the burst cap is `16..65535`.
- `firewall_enabled: false` lifts only the limit on new connections. An address that is blocked stays blocked, and
  ports other than 80 and 443 stay closed. To unblock it, send `deny_ipv4` and `deny_mask` as `0`.
- `adamant_tls_cert` answers `422` when the first certificate is not for the key this server signs with.
