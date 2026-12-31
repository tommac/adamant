# Adamant OS 1.2 — Formal Verification & Security Model

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

## 1. Zero-C / Zero-Rust Memory & Control-Flow Integrity

- **No C, Rust or Go**: every loaded byte comes from the assembled object files
  of the build (`tools/pe_efi.py` compares the sizes and refuses writable
  sections). This says how the image was built. It is not a security property.
- **Totality Proof Gate (`FLAG_TOTAL_PROVEN`)**: All <!--n functions-->229<!--/n--> BAIFAI functions are
  compiled by the pinned self-hosted BAIFAI compiler (`toolchain/rebuilt.bf`,
  whose SHA-256 is in `toolchain/lock.json`) with `--cross-check`. Every function carries a checked
  termination and bounds certificate (`total_proven: true`, acyclic call graph,
  at most <!--n max_stack_bytes-->1,840<!--/n--> bytes of stack inside a guarded `252 KiB` kernel stack).
- **<!--n theorems_machine_code-->244<!--/n--> Lean 4 theorems about the machine code**: `proof/prove.py` decodes
  the linked AArch64 machine words directly from `adamant.elf` / `adamant.bin`
  and proves in `leanprover/lean4:v4.37.1` (against `proof/Arm64.lean`) that
  every emitted AArch64 function—and the linked whole-program entry theorem
  `checked_program`—is semantically equivalent to its BAIFAI SSA specification.
- **Dual-Generation Boot Self-Reassembly**: Before serving a single packet,
  Adamant's `bf_emit` function re-encodes all <!--n words-->19,907<!--/n--> kernel machine
  words twice (`Gen1 -> Gen2`) and verifies 100% byte equality against the
  immutable reference text, halting with `'F'` on any single-bit discrepancy.

<!--coverage-->
Of the 1,052,420 executable bytes in the image, 79,628 (7.5%) are BAIFAI functions whose machine code Lean has checked against their source. Another 826,480 bytes are the program that runs without rights at EL0: storage, credentials, tasks, services, HTTP and MCP, written in BAIFAI and compiled by BAIFAI's native compiler. Its machine code is tested, not proven. It calls 82 of the checked functions instead of having copies of its own. 127,136 bytes are the supervisor's: start-up, page tables, exceptions, the drivers for disk and network card, ARP, IP and TCP, the clock, and what runs the program and the jobs, written in BAIFAI too and compiled by the same compiler; they are tested, not proven. The last 19,176 bytes are handwritten assembly: TLS and its cryptography. They are tested, not proven. All of these together can reach 211 of the 229 functions. A theorem about a function says nothing about the code that calls it. The build writes these numbers to `proof/build_record.json`; `tools/release_gate.py` recomputes them.
<!--/coverage-->

---

## 2. Native RFC 8446 TLS 1.3 Without OpenSSL

Adamant implements its entire TLS 1.3 server stack (`TCP :443`) natively in
BAIFAI functions (`crypto/*.bfc`) and handwritten AArch64 assembly
(`hal/arm64/{tls13,crypto_runtime,p256}.S`), which has been tested, not
proven, and has had no independent audit:

- **Cipher Suite & ALPN**: `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`) with RFC 7301 ALPN `"http/1.1"`
- **Key Exchange**: `X25519` with a new key for every handshake (`0x001d`, RFC 7748 constant-time
  Montgomery ladder using `bf_fe_ct_select` and `bf_x25519_clamp_*`)
- **Authentication**: **NIST P-256 (`ecdsa_secp256r1_sha256`, `0x0403`)** with
  complete formulas, constant-time table access and random projective coordinates, a
  certificate made at boot, PKCS#10 requests signed on the machine
  (`sign_p256`), and CA chains that are accepted only if the leaf is for this key
- **What is not offered**: other suites, groups or signatures, session
  resumption, 0-RTT. The machine does not check dates, names or the issuer's
  signatures of a chain the owner installs
- **Random numbers**: from `EFI_RNG_PROTOCOL` and `RNDR`, through a ChaCha20
  generator with fast key erasure. With neither, the machine refuses to boot
- **Timing**: instruction and address traces of the secret-dependent operations
  do not depend on the secret (`tests/security/test_crypto.py`), and
  `PSTATE.DIT` is set where the CPU has it. Public keys and signatures of the
  program at EL0, for attestations and certificate requests, are made by this
  assembly too (call 18 of `metal/program.bfc`; `tests/bare/signs.py` finds none of that
  arithmetic in the program). The program computes HMACs, hashes and the seal of
  the credential block itself. These have no branch on a secret in their source,
  but nobody has traced that compiled code. Power, electromagnetic and
  microarchitectural channels were not examined. On a machine with several
  processors that includes jobs of different tasks, which run at the same time
  and share caches; they have no clock and no memory in common
- **Boot Power-On Self-Test (POST)**: every boot checks known answers for SHA-256,
  ChaCha20-Poly1305 with rejection of a changed ciphertext, X25519, Ed25519 and a
  whole P-256 signature (RFC 6979) before it enables the network.

---

## 3. Who May Do What

1. **First owner**: a machine without an owner makes a random one-time token at
   boot and prints it on the serial console together with the SHA-256 of its TLS
   public key. The token can do one thing, once, over TLS: install an owner
   token. `adamantctl.py claim` reads the line, connects only to that key and
   replaces the token. Whoever can read the console before that
   (`ec2:GetConsoleOutput`) can claim the machine; a refused claim therefore
   means that somebody else did. The instance id is not a credential, and nothing
   from the metadata service or user data becomes one.
2. **TLS only**: on port 80 every control request, and every request with an
   `Authorization` header, gets `403` before the credential or the body is read.
   After 10 wrong credentials an address gets one try every 4 seconds.
3. **Capability seals**: `adamant_factotum(op="mint_cap")` makes seals
   (`cap_<32 hex>_<32 hex>`) with namespaces, rights and a lifetime,
   never more than the caller has. A field that `mint_cap` does not know is an error
   (`unknown_argument`), so a seal is never wider than its maker believes. The same
   holds for every argument of every tool and for the JSON bodies of the REST routes.
   - The tag is HMAC-SHA-256 cut to 128 bits, over the capability word, number,
     expiry, a 64-bit epoch and the path. On a disk that keeps the tasks its key is
     made from the root key, so a seal outlives a restart as its task does. Without
     such a disk the key is new at every start, because a number could be given
     twice. Kind and scope are checked at every use, and so are the task of the seal
     and every task above it.
   - A tree outside the seal answers **`404`**, with the same bytes as a path that
     does not exist. A missing right answers **`403`**. `tools/list` tells a
     seal about the calls that it can make, and no others. The audit log keeps the real reason.
   - With `path` instead of `ns_mask` a seal covers one part of `/web` or `/kv`:
     `/kv/orders/` everything below, `/kv/order-*` every name that starts like this,
     `/web/index.html` one file (`cap_covers`). The path follows the tag in the token
     and is under it, so it cannot be changed or cut off. Names outside it answer like
     names that do not exist. An operation that compares no names refuses such a seal
     (`PATHS` in the table), and so do all ACP opcodes but the public one. It cannot
     make other seals.
   - `revoke_all`, for the owner only, ends every seal at once (`401`). Replacing
     the owner token does not end seals.
4. **One table for every interface**: `authz_row` in `kernel/plan9_ns.bfc` names
   the namespaces and rights of every operation, and `authz_decide` applies it to
   MCP tools, the `/_adamant/*` REST routes, `/_acp`, namespace walks, RCPU, the
   Plumber, services and the `commit` flag. A commit needs every namespace that has
   uncommitted services or settings. `tests/security/test_authz_matrix.py` calls every operation
   of every interface with every single right or namespace missing. The table and
   the decision are proven to compute what their source says. That every action of
   the program needs such a decision is proven from its source (`wasm/gate.py`). The
   compiled program is tested, not proven.
   `adamant_do` makes several calls in one message. It has no rights of its own: each
   call asks the same table with the same credential, which is looked up again before
   each one, is charged by itself and leaves its own entry in the audit log
   (`tests/security/test_calls.py`).
   An act (`adamant_do` with `write`, `edit`, `order`, `give`, `end`) is made of the same calls, on a copy of the state
   that is thrown away when one of them is refused, so half an act is never published and never paid for (`tests/security/test_act.py`).
   Only its refusal is kept: in the audit log, and in the count of refused calls.
5. **Only the owner replaces the owner token**: the new token is sent twice, has
   20 to 95 printable characters, and is committed before it is acknowledged.
6. **Services** are private unless deployed with `public` (`ADMIN`). They can read
   or write one key, and only if the deployer had that right. An event sent
   through the Plumber runs with the sender's rights. What a service stores is
   uncommitted until the next commit, whoever makes it.
7. **Drafts**: a changed file or record is a draft of the principal who changed it. Nobody is
   served a draft, and a commit publishes only the caller's, all of them or none. A
   draft remembers the version it was made from; if the file or record was changed
   meanwhile, the commit answers `409` and changes nothing (`draft_publish_ok`).
   Publishing or dropping the drafts of somebody else needs `COMMIT` and `ADMIN` on
   `/web` and `/kv`. A seal has at most 64 drafts of files and 32 of records, with
   3 MiB together, half of the bank.

Limits of drafts and paths:

- Drafts are private to write, not to read: whoever may read `/web` can list all
  drafts and read them. A seal for one path sees only the drafts under it.
- ETags are 64-bit FNV-1a. They notice a change made by accident, not one that
  somebody computed to have the same ETag.
- Services, settings and what a service stores have no drafts. They are in force at once, and a
  commit by anybody who may commit `/kv` makes all uncommitted results of services durable, also
  with a seal for one path. The answer names only those that the caller may read.
  Up to 1.2.1 this was so for every record: the commit of one agent published what another had only half written.
- `adamant_code op publish` writes the compiled file, and those of the modules that link it, without asking whether
  the caller may write these names: they follow from the source, which the caller has to be able to write. Nobody can
  put a compiled file there by hand and have it published by this call.
- Drafts are in memory only. A restart drops them.
- That an act is refused once when something has changed or was not read is a warning to the caller, not a protection from them:
  `use` does the act. What protects is the table, the write paths and the budgets of the seal. What a session was shown and the act
  that it may still do are in memory only, at most 32 KB of names for each seal; whatever is dropped or lost with a restart is told
  again. A change is recognized by the ETag, so the limit above holds here too.
- `STALE` follows from what the writer said (`from`) or had read. It shows that a source changed, not that a text is wrong, and
  a text without the mark may still be. A reader who may not see a source is not told its name.
- Replacing the requirement of an accepted module by an act needs `WRITE` and `UPGRADE` on `/web` (row 58 of the table). Nobody has
  `UPGRADE` whom the operator did not give it. Without it a requirement can be met and not changed. A seal with write paths can have
  `UPGRADE` as long as `/sys` is not among its trees; it then counts below these paths only. The first requirement of a module is
  what its author promised in it: it holds whoever comes later, and says nothing about whether the promise is enough.

## 4. What the Disk Can and Cannot Do

- The superblock is authenticated with HMAC-SHA-256 under a key that exists only in
  the firmware variable `AdamantSeal`. No field is used before the MAC, the
  digest, the structure and the generation have been checked. A changed,
  replayed, exchanged or foreign volume is refused as a whole. The machine then
  serves its factory content, has no credential, refuses commits (`503`) and says
  `"storage":"rejected"` in its public status.
- Each volume names the image that wrote it by its SHA-256. The console prints the same
  value at boot (`[IMAGE] sha256=`); it equals `payload_sha256` in
  `proof/build_record.json`. It tells you which image runs only as far as you trust
  the image and the console: there is no measured boot.
- `AdamantFloor` holds the number and the MAC of the newest head on the disk, so
  that no older one counts, and none that failed under the same number. A head names the
  volume in force. Its first sector is written last, after everything else has been
  flushed, so a power cut leaves either the head before or the whole new one. If the
  firmware cannot store it at run time, the next boot does, and until then the status shows
  `"rollback_floor_pending":true`.
- The verifier of the owner token and the P-256 key are encrypted
  (ChaCha20-Poly1305) and bound to the area and generation. **Files, key-value
  data and snapshots are not encrypted.** Use EBS encryption for them.
- `"durable":true` in an answer means: written, flushed, read back. Without a
  variable store or a disk, commits stay in memory, and the answer says `false`.
- NVMe and ENA completions are checked against what was asked for. A device that
  answers wrongly or not at all is stopped. There is no IOMMU: a malicious device
  can still write to any memory.

**Limits.** The key is as safe as the firmware's variable store. Whoever can write
the disk *and* the variables can roll back both. An AMI must not be registered
with `UefiData` that contains `AdamantSeal`, or all its instances share one key.
Volumes of `v1.0.1` and earlier are not read; their TLS key was stored in clear,
so replace the certificate.

## 5. Network

- `bf_fw_ingress_decide` and `bf_fw_bucket_refill` limit the SYN rate and apply an
  IPv4 CIDR block at the packet ingress.
- A connection exists only after the ACK of the exact sequence number. Sequence
  numbers follow RFC 6528, resets and unexpected SYNs RFC 5961. Fragments, IPv6
  extension headers and wrong checksums are dropped. ARP and DHCP answers count
  only if they were asked for.
- A connection stays open for another request only when the client asked for it and
  its last request was not refused. Every request is authorized by itself. Such a
  connection ends after 6 seconds without a request or after 100 answers. There are
  at most 9 of them, 6 of one source, so 7 of the 16 slots go to new connections
  (`tcp_keep`, `tcp_kept_over`).
- There are 16 connections and no SYN cookies: a flood can delay new
  connections. The DHCP lease is not renewed. An attacker on the same link who
  answers first, or who can read the metadata traffic, can still give the machine
  a wrong address or a wrong displayed instance id, but no credential. The
  metadata service is asked until the id is known, for about two minutes at most.
- `bf_cap_egress_allowed` (denial of metadata and loopback addresses to workers)
  is proven, but the image never calls it. Do not count it as a protection.
  Workers have no network access at all. `tools/audit_reachability.py` lists every
  policy function that the image does not call.

## 6. What Has Not Been Shown

[`REVIEW_STATUS.md`](REVIEW_STATUS.md) lists every finding of the security review with its tests and what remains open.

All of this has been tested in emulation, on Unicorn and on a real EL1 virtual
CPU. Version 1.2.0 also passed its live qualification on one EC2 instance, a
`t4g.nano` ([`live_qualification_v1.2.0.json`](../cloud/aws/live_qualification_v1.2.0.json)).
There the firmware offered random numbers, kept its variables over a reboot and
over a stop and start, and could write them at run time. Version 1.2.1 passed
the same 26 checks of `verify-live` on another `t4g.nano`, without a stop and start
([`live_qualification_v1.2.1.json`](../cloud/aws/live_qualification_v1.2.1.json)). Not shown:

- that it runs for days on EC2, or that other instance types behave the same;
- that EBS honours Flush as assumed when the power fails;
- how ENA and NVMe resets, DMA without coherency and the time limit of the
  program behave on Graviton. The version in this tree has not run on EC2 at all.

There has been no independent audit, and nothing here protects against a
hypervisor, firmware or cloud account that works against you.
