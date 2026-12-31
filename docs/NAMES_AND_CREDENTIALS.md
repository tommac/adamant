# Names and Credentials in Adamant

Tom Maciejewski

*25 December 2026. Describes Adamant 1.2.0.*

> Adamant is a small, experimental ARM64 operating system that is run by AI agents instead of people. It borrows an idea from Plan 9: give a program a view of the system, not the whole system. In Adamant the view belongs to the credential, and what an agent changes stays in its own view until it publishes it. This note explains how that works, what came from Plan 9, and where the result falls short of it.

*What has changed since then, in the source and not yet in a release: a seal belongs to a task, so it outlives a restart for the time it was given, and one seal can be ended with everything that was made from it. A seal can name several paths, some to read and others to write, and carry a budget. The [goal](AGENT_OS_GOAL.md) and the [protocol](AI_AGENT_PROTOCOL.md) describe this.*

## 1. Introduction

Adamant boots directly from UEFI on AWS Graviton. It serves a web site, a small key-value store and a few built-in functions. It has no shell, no terminal and no SSH. Its operators are AI agents, which call tools over TLS.

An agent that updates a web site has no need for the firewall, the audit log or the signing keys. Giving it one credential for the whole machine, with a list of things it must not do, is easy but unsafe. Plan 9 suggests something better. There, resources have names in a file tree, and each process can have its own arrangement of those names [1, 2]. A program works with the names it was given.

Adamant uses a small part of that idea. The machine is divided into eight named trees. Each credential lists the trees it can reach and what it may do there. An agent that is allowed to make credentials can hand out one like its own or a narrower one, but never a wider one.

## 2. The eight trees

| Tree | What it is for | What it contains |
|---|---|---|
| `/web` | The web site | Up to 128 files |
| `/kv` | Records with version numbers | Up to 64 records |
| `/dump` | Snapshots | Up to eight, each with `web` and `kv` inside |
| `/factotum` | The machine's keys | The public keys only |
| `/srv` | Deployed services | Up to 16 services |
| `/net` | Network and firewall | `status` |
| `/plumb` | Events sent to services | The services that take events |
| `/sys` | Settings, audit log and power | `status` and `audit` |

A tree is two things at once. It is a place to read by path, using the tool `ns_walk`. It is also a group of operations: `put_file` belongs to `/web`, and `audit_logs` belongs to `/sys`. Most work is done with these tools, not by reading and writing files.

Reading `/` gives the trees that the caller has, and reading a tree gives what is in it. An agent that knows nothing about the machine can start there, and in the web site it can search for a piece of text instead of reading every file. The trees are shallow. A Plan 9 user would expect `/net/tcp` to be a directory with connections in it, and there is no such thing here.

## 3. Credentials

The *owner token* can do everything. The owner uses it to make *seals*, which are the credentials meant for agents. A seal looks like this:

```text
cap_01000100010900030000001000000e10_6c6acca120ae12768ce8de03a7f9e8fa
```

The first part is readable. It contains the trees (`01`, only `/web`), the rights (`0003`, read and write), a serial number and a lifetime (`e10`, or 3,600 seconds). The second part is an HMAC-SHA-256 tag, cut to 128 bits, so a seal that has been changed is refused.

Seven rights are in use: read, write, execute, commit, administer, sign and power. They apply to every tree in the seal. A seal can't say "read `/web` but write `/kv`". That takes two seals, and a request can carry only one.

Every request is checked against one table, which gives the trees and rights that each operation needs. If a tree is missing from the seal, the answer is 404. If the tree is there but the right is missing, the answer is 403.

A seal can also cover less than a tree. Made with a path instead of a mask, it opens one part of `/web` or `/kv`: `/kv/orders/` is everything below it, `/kv/order-*` every record whose name starts that way, `/web/index.html` one file. The path stands at the end of the seal and is under the tag like everything else:

```text
cap_02000002010900030000001100000e10_…/kv/orders/
```

A seal ends when its lifetime runs out, if it was given one, when the machine restarts, or when the owner revokes all seals. A single seal can't be revoked.

## 4. An example

These calls were made to a build of 1.2.0 in a virtual machine. The name before `>` shows who is calling. Replies are shortened.

The owner makes a seal for an agent that looks after the web site. In `ns_mask`, 1 stands for `/web`. In `rights`, 3 stands for read and write.

```text
owner> factotum {"op": "mint_cap", "ns_mask": 1, "rights": 3, "ttl_s": 3600}
       {"ok": true, "ns_mask": 1, "rights": 3}
```

The agent can read a file, but it can't reach the records:

```text
web> ns_walk {"path": "/web/hello.txt"}
     {"path": "/hello.txt", "bytes": 3, "content": "one"}
web> ns_walk {"path": "/kv"}
     {"ok": false, "error": "not_found", "status": 404}
```

It can change the file, but the change is only a draft. Publishing it takes the commit right, which this seal lacks:

```text
web> put_file {"path": "/hello.txt", "content": "two"}
     {"ok": true, "staged": true, "committed": false}
web> commit {}
     {"ok": false, "error": "forbidden_by_factotum_or_capability_rights", "status": 403}
```

So one agent can prepare a change and another can approve it. The owner looks at the draft, which belongs to principal 16, and publishes it. No separate approval system is needed.

```text
owner> get_file {"path": "/hello.txt", "source": "staged", "principal": 16}
       {"path": "/hello.txt", "content": "two"}
owner> commit {"principal": 16}
       {"ok": true, "published": 1}
```

Seals can also make seals. Here the owner gives a deputy `/web` and `/factotum` (mask 9), with the rights to read, write and administer (67). The deputy then asks for everything, for longer:

```text
owner> factotum {"op": "mint_cap", "ns_mask": 9, "rights": 67, "ttl_s": 1000}
       {"ok": true, "ns_mask": 9, "rights": 67, "expires_uptime_s": 1000}
deputy> factotum {"op": "mint_cap", "ns_mask": 255, "rights": 511, "ttl_s": 100000}
        {"ok": true, "ns_mask": 9, "rights": 67, "expires_uptime_s": 1000}
```

The request succeeds, but the new seal is no wider than the deputy's own and expires at the same time.

A helper that processes orders gets those records and no others. It can't tell a record it may not see from one that does not exist:

```text
owner> factotum {"op": "mint_cap", "path": "/kv/orders/", "rights": 3, "ttl_s": 3600}
       {"ok": true, "ns_mask": 2, "path": "/kv/orders/", "rights": 3}
helper> kv_get {"key": "orders/1"}
        {"found": true, "value": "12 bolts"}
helper> kv_get {"key": "stock/bolts"}
        {"found": false}
helper> kv_get {"key": "no/such/key"}
        {"found": false}
```

## 5. Drafts

In Plan 9, two processes can have different files under the same name, because each arranges its own name space. Adamant has one case of this. A file that an agent changes becomes a *draft* that belongs to that agent. When it reads the file as staged it sees its draft, and everybody else, visitors of the site included, sees the published file. The commit publishes the drafts of the agent that asks for it, all of them or none, and leaves everybody else's alone.

Each draft remembers which version of the file it was made from. Here a second agent has the same rights and is faster:

```text
editor> put_file {"path": "/news.txt", "content": "Open on Monday"}
        {"ok": true, "staged": true, "committed": false}
rival> put_file {"path": "/news.txt", "content": "Closed on Monday", "commit": true}
       {"ok": true, "committed": true}
editor> commit {}
        {"ok": false, "error": "draft_conflict", "path": "/news.txt", "status": 409}
```

Nothing was published, and nothing was lost. The editor can read the new version, write its draft again on top of it, or drop it. There is no merging by the system.

Version 1.1 had one staging area for everybody, and it did not work. In a trial, three agents that knew nothing about the machine were each given a small job on it, beside the unfinished work of another agent. One published that work by accident. One destroyed part of it. One did nothing in the end, because it saw no way to publish its own change alone.

Records are drafts in the same way. Up to version 1.2 they were not: a write to `/kv` was in force at once, and the commit of one agent made the unfinished records of all agents last. In a trial two helpers translated words into two languages at the same time, and the first one to commit published the half that the other had written. Now a record that an agent writes is seen by nobody else until that agent commits. Each record has a version number, so that a writer can ask for the change to be made only if nobody else was there first, and the commit asks the same once more.

What a service stores is the exception. It answers strangers, who commit nothing, so its result is in force for everybody at once and becomes durable with the next commit, whoever makes it.

A few things a view does not hide. Whoever may read `/web` may read all drafts of files in it. A drafted record is shown to its author only. The status of the machine counts files and records for everybody. And that a hidden tree and a missing path take the same time to answer has not been measured; only the answers are the same, byte for byte.

## 6. Factotum

In Plan 9, factotum holds a user's keys and carries out authentication for other programs, so that they don't have to handle the keys. Plaintext passwords are the one exception [3]. Adamant keeps the central rule: programs ask for the use of a key and never receive it.

```text
signer> factotum {"op": "sign", "challenge": "hello"}
        {"ok": true, "alg": "Ed25519", "domain": "ADAMANT-ATTEST-v1"}
signer> factotum {"op": "export_private_key"}
        {"ok": false, "status": 403}
```

The signature covers a fixed prefix as well as the message, so it can't be passed off as a signature made for another purpose. Signing has its own right, separate from reading and administering.

The resemblance ends there. Adamant's factotum looks after only the machine's own keys. It holds no passwords, and it doesn't carry out authentication with other systems for anyone. It is also where seals are made. The nearest thing in Plan 9 is the capability that the host owner's factotum can create so that a process may change its user [3]. That one works once and then expires. A seal can be used many times, and it describes trees instead of a user.

## 7. The dump

Plan 9's file server took a snapshot of the file system every morning, and users could read old files by an ordinary path such as `/n/dump/1995/0315` [1]. Adamant's `/dump` works the same way on a small scale. A snapshot holds what is published, so this one contains the agent's change from section 4 and nobody's drafts. Then the file changes again, and both versions have a name:

```text
owner> snapshot_create {}
       {"ok": true, "slot": 0}
owner> put_file {"path": "/hello.txt", "content": "three", "commit": true}
       {"ok": true, "committed": true, "durable": true}
owner> ns_walk {"path": "/web/hello.txt"}
       {"content": "three"}
owner> ns_walk {"path": "/dump/0/web/hello.txt"}
       {"content": "two"}
owner> ns_walk {"path": "/dump/0/web/hello.txt", "op": "write"}
       {"ok": false, "error": "immutable_venti_dump_tree", "status": 405}
```

Views apply to the past as well. Reading an old record takes both `/dump` and `/kv`, so a snapshot is not a way around a seal:

```text
archivist> ns_walk {"path": "/dump/0/web/hello.txt"}
           {"content": "two"}
archivist> ns_walk {"path": "/dump/0/kv/orders/1"}
           {"ok": false, "error": "not_found", "status": 404}
```

The archivist's seal has `/web` and `/dump`, but not `/kv`.

The error message mentions Venti, but the storage is not like Venti. Venti names each block by the hash of its contents, so equal blocks are stored once [4]. An Adamant snapshot is a complete copy of the files, records and services, at most 6 MiB, and there are eight slots. Snapshots are taken on request, not every day.

## 8. The plumber

Plan 9's plumber compares a message with a list of rules and sends it to a named port, where a program such as the editor reads it [5]. Adamant's version has no rules. The sender names a numbered port, and the event goes to the service on that port, if that service was set up to accept events.

One detail may still be of interest. The service runs with the sender's rights, not its own. This service counts events in a record, so the sender needs access to `/kv` too:

```text
sender> plumb {"dst_port": 0, "param": 1}
        {"ok": false, "error": "plumb_sender_lacks_service_rights", "status": 403}
clerk> plumb {"dst_port": 0, "param": 1}
       {"ok": true, "delivered_port": 0, "result": 1}
```

The sender's seal has only `/plumb`. The clerk's has `/plumb` and `/kv`. Without this rule, sending an event would be a way to change records that the sender can't reach.

## 9. How it is written

The decisions are written in BAIFAI, a small language that I am developing alongside Adamant. The rest is ARM64 assembly, because BAIFAI can't yet generate bare-metal code that loops or touches memory. There is no C, Rust or Go in the image. Of its 182,756 executable bytes, 74,332 come from BAIFAI and 108,424 from assembly.

This is the function that narrows a view:

```text
fn rfork_namespace 3:
  (let ((inherited (band (band $0 255) (band $1 255)))
        (sandboxed (band inherited 111)))
    (sel (== $2 1) sandboxed inherited))
```

It takes three numbers: the parent's trees (`$0`), the requested trees (`$1`) and a flag (`$2`). `band` keeps only the bits that are set in both numbers, so the result can't contain a tree that the parent lacks. `sel` chooses between two values. If the flag is 1, as it is for a built-in function that an agent runs directly, the mask 111 also removes `/net` and `/sys`.

The compiler rejects a function unless it can prove that it always finishes with a result. For each function, the Lean proof assistant then checks that the machine code computes what the source says. A separate theorem states that `rfork_namespace` never adds a tree.

These proofs have a limit, and Adamant ran into it. In version 1.0.1 and earlier, the authorization function was correct and proven, but one set of network routes never called it. A seal with no rights at all could replace the owner token. Every theorem was true while this was so, because each was about a function and none was about its callers. In 1.1.0 all routes use the table from section 3. That they do is tested, not proven.

## 10. What is missing

Compared with Plan 9, the main differences are these.

**Views are chosen, not built.** A Plan 9 process assembles its name space with `bind` and `mount`, and can put one thing in place of another. An Adamant credential selects from eight fixed names, or one part of one. Nothing can be added or moved, and only files can be replaced, by drafts.

**The view is the protection.** In Plan 9, a name space arranges resources, and file permissions decide who may use them. In Adamant, published files and records have no owners or permissions of their own. Only the seal decides.

**A view belongs to a credential, not a process.** Whoever holds the seal has the view. A seal that leaks works for anyone until it ends.

**There is no 9P.** Plan 9 uses the same file operations for almost everything, and one protocol, 9P, to reach resources on other machines. One Adamant machine can't mount another machine's trees.

The last point deserves a reason, and for a long time it had none. Adamant has used MCP, the protocol through which AI programs call tools, since its first version, and nobody had weighed it against 9P. The question was asked before version 1.2. A language model does not open connections. It writes a call as text, and a program at its side sends it. That program exists for MCP; for 9P it would have to be written, and would still offer the model calls. 9P also keeps state between calls, such as which files are open, while an agent makes single calls with long pauses in between and may be replaced by another in the middle. So MCP stays as the carrier. What Plan 9 contributes is what the calls are about: one space of names, the same for files, records, old versions and the machine itself, and a different part of it for each caller.

## 11. Status

Adamant is a research system and should not be used for anything important. Version 1.2.0 has been tested in emulation, in a virtual machine and on one type of AWS server, `t4g.nano`. It has been running two public web sites there since 25 December 2026. There has been no independent security audit. The source is at <https://github.com/tommac/adamant>.

Adamant is an independent project. It contains no code from Plan 9 or 9front, and it is not affiliated with or endorsed by the Plan 9 Foundation or the 9front project. Plan 9 is a registered trademark of the Plan 9 Foundation.

## References

1. R. Pike, D. Presotto, S. Dorward, B. Flandrena, K. Thompson, H. Trickey and P. Winterbottom. "Plan 9 from Bell Labs." *Computing Systems* 8(3), 1995, 221–254.
2. R. Pike, D. Presotto, K. Thompson, H. Trickey and P. Winterbottom. "The Use of Name Spaces in Plan 9." *Operating Systems Review* 27(2), 1993, 72–76.
3. R. Cox, E. Grosse, R. Pike, D. Presotto and S. Quinlan. "Security in Plan 9." *Proc. 11th USENIX Security Symposium*, 2002, 3–16.
4. S. Quinlan and S. Dorward. "Venti: A New Approach to Archival Storage." *Proc. FAST 2002*, 89–102.
5. R. Pike. "Plumbing and Other Utilities." *Proc. 2000 USENIX Annual Technical Conference*, 159–170.
