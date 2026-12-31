# Status of the security review

A review of the whole source at commit `7ac7ecf` left 54 open findings: C-01, H-01 to H-18, M-01 to M-26 and L-01 to L-09.
F-01 to F-03 had been fixed before it ended. This page says for each one what changed, which tests show it, and what is still open.

The evidence is the build, the Lean proofs, and tests in two emulators: Apple's Hypervisor framework (HVF, a real ARM64 CPU at
EL1) and Unicorn. Release 1.2.0 also passed its live qualification on AWS, on one `t4g.nano`; see [Real hardware](#real-hardware).

| | Findings |
| :-- | :-- |
| Fixed | 52 |
| Partly fixed | 2: H-14, the supervisor and the handwritten assembly are not proven; M-24, nothing on GitHub requires a review before a change to `.github/` or `toolchain/` is merged |

"Fixed" means that the attack in the review fails and a test keeps it that way. Several fixes have a remaining limit. It is in
the last column, and the ones that need a decision or hardware are listed again at the end.

Tests named `test_x` are files in `tests/security/`; each test starts with the number of its finding, for example
`test_c01_token_replaced_in_ring_a`. Files such as `test_deploy_aws.py` are in `tests/`.

## Critical and high

| ID | What changed | Tests | What remains |
| :-- | :-- | :-- | :-- |
| C-01 | The whole superblock carries an HMAC-SHA-256 under a key kept in the firmware's variable store, not on the disk. It covers bank, generation, schema, image digest and the digest of the content. Nothing is used before the check passes. A refused volume gives factory content, no credential and no commits. | `test_storage`, `test_integration` | The key is as safe as the firmware's variable store. An AMI must not be registered with `UefiData` that contains `AdamantSeal`. |
| H-01 | Token verifier and TLS key are stored only in an encrypted block with a fresh salt per commit. Snapshots hold no secrets, volumes no instance id. `disk_enc` is refused instead of ignored. | `test_storage`, `test_integration` | Files, key-value records and snapshots are authenticated, not encrypted. Volumes written by v1.0.1 or earlier contain the old key in clear: replace it. |
| H-02 | Same MAC as C-01, plus a 64-bit generation and a floor in a firmware variable. An older volume or snapshot is refused. See also R-4. | `test_storage` | If the firmware cannot raise the floor while the system runs, the next boot does. |
| H-03 | The instance id authenticates nothing. The first credential is a random one-time token on the serial console, printed with the hash of the machine's TLS key. It can only be exchanged for an owner token. | `test_credentials` | Whoever reads the serial console before the owner can claim the machine. |
| H-04 | Metadata cannot create a credential. The client checks addresses, ports, sequence numbers, checksums and the exact HTTP form. | `test_network` | An attacker on the path can forge the instance id that is displayed. |
| H-05 | On port 80 every control-plane route and every request with an `Authorization` header is refused before the credential or body is read. | `test_authz_matrix`, `test_credentials` | |
| H-06 | The client verifies every certificate or an explicit pin before it sends a byte. No credential goes over HTTP or to another origin. | `test_client`, `test_adamantctl_tls.py`, `test_adamantctl_claim.py` | |
| H-07 | Attestation has its own key and a fixed prefix. The TLS key signs handshakes and complete, strictly parsed certificate requests for itself. Signing needs the right SIGN. | `test_crypto`, `test_tls`, `test_control_plane`, `test_authz_matrix` | |
| H-08 | Services are private unless an administrator makes them public. Key-value and Plumber access need the deployer's own rights and are checked again at each run. | `test_services` | |
| H-09 | Every commit passes one authorization table. Commit and rollback need rights over all changed namespaces. A failed commit is reported as failed. See also R-1 to R-3 and R-6. | `test_authz_matrix`, `test_control_plane` | What a service stores is committed with the next commit, whoever makes it. |
| H-10 | A connection needs the exact acknowledgement of an unpredictable sequence number. RST and SYN follow RFC 5961. | `test_network` | |
| H-11 | Handlers run at EL0 with their own code and stack pages and nothing else mapped. If the self-test at boot fails, no handler runs. | `test_arch` | Not tested on Graviton. |
| H-12 | The image refuses to start with the MMU off, drops from EL2 to EL1 on its own tables, and reads the registers back before it reports success. A start that ends leaves no key in memory. | `test_arch`, `test_start` | The EL2 test runs on HVF only. |
| H-13 | A deployment names the SHA-256 of the handler's code, which is compared with the running image. Claims such as `proven_total` or `sig_valid` are refused. A/B upgrades answer 501, because the machine cannot verify an image. | `test_services` | |
| H-14 | **Partly.** Tools are pinned by digest. A second front end lowers the sources again and parses the certificates. Every theorem's axioms are checked. The build counts, byte by byte, what is proven. | `test_evidence.py`, `test_build_toolchain.py`, `test_coverage.py`, `test_bridge.py`, `test_reproducible.py` | **The supervisor (`metal/`), the program at EL0 and the handwritten assembly of TLS and cryptography are measured but not proven**, and they are most of the executable bytes (`proof/build_record.json`). clang, rust-lld and the emulators are trusted. |
| H-15 | One validator checks all extents, counts, paths and overlaps before a volume is used and before each commit. | `test_storage` | |
| H-16 | Completions must match the one outstanding command. Lengths, offsets and doorbells are checked. After a timeout the device is stopped before its memory is reused. | `test_storage`, `test_network` | Without an IOMMU a malicious device can still write to memory. |
| H-17 | A release must have the digest written in `deploy_ec2.py`, with or without `kernel.o`. A local build needs its own flag and has to pass the release gate. | `test_deploy_aws.py` | The pin names v1.2.1, since its first run on AWS. The next release has to change tag and digest together again. |
| H-18 | Randomness comes from EFI_RNG and RNDR, is checked, and feeds a ChaCha20 generator. Without a source the image does not boot. Each handshake has its own key. | `test_crypto`, `test_tls` | Graviton2 has no RNDR and depends on EFI_RNG of the EC2 firmware. This image started on one (`t4g.nano`); other types were not tried. |

## Medium

| ID | What changed | Tests | What remains |
| :-- | :-- | :-- | :-- |
| M-01 | ARP and DHCP replies count only as answers to an own open request. | `test_network` | An attacker on the same link who answers first still wins. The lease is not renewed. |
| M-02 | Only a pure SYN opens a slot, every one is rate limited, and each phase has a deadline. | `test_network` | 16 connections, no SYN cookies. |
| M-03 | Fragments are dropped before ports are read. | `test_network` | |
| M-04 | One strict parser for all routes, one request per connection. | `test_http`, `test_control_plane` | |
| M-05 | Every response is checked against the buffer before it is copied; larger ones get 507. | `test_http` | Large bodies are refused, not streamed. |
| M-06 | Walks and handler inputs need READ, writes need WRITE. | `test_authz_matrix` | |
| M-07 | Kind and the complete scope are checked at each use. | `test_credentials` | |
| M-08 | Capabilities carry an HMAC-SHA-256 tag of 128 bits. | `test_credentials` | |
| M-09 | The leaf's public key must be the machine's own key; the algorithm is derived from it. `adamantctl acme-issue` checks key, dates and names, installs the certificate without a commit, connects as a visitor would, and commits only then. A certificate that fails is taken back. | `test_tls`, `test_client` | The machine itself has no clock and no list of CAs, so it does not check these. A client that sends `"commit": true` with the certificate skips the test. |
| M-10 | Owner tokens have a fixed grammar and are sent twice before the old one ends. | `test_credentials` | |
| M-11 | P-256 uses complete formulas, full table scans and blinding. Traces show the same instructions and addresses for every scalar tried. | `test_crypto` | Power, radiation and timing on real hardware were not measured. |
| M-12 | Hashes and MACs stream; every length is checked. | `test_crypto` | |
| M-13 | The machine never sends more than the peer's window; a theorem states it. | `test_network` | |
| M-14 | Only `true` and `false` are flags. Block descriptors are refused. | `test_arch`, `test_services`, `test_control_plane` | |
| M-15 | Flush before and after the superblock, then read back. Answers say `durable`, and a commit without a disk is not reported as durable. Every firewall setting is part of the volume. | `test_storage`, `test_integration` | A power cut on EBS was not tested. |
| M-16 | Snapshot, restore and power depend on one successful commit. Tests cut the power at every step. | `test_storage`, `test_integration` | If the disk has failed, the owner can power off with `"commit": false`. After a `507` only the next commit or start shows which state is on the disk. |
| M-17 | One counter gives versions; rollback and restore do not lower it. | `test_storage`, `test_integration` | |
| M-18 | GPT, partition, sector size and range are checked before the first write. | `test_storage` | |
| M-19 | Device memory is mapped non-cacheable. | `test_arch` | A device without coherent DMA needs hardware. |
| M-20 | One magic and one description of the format for tools and kernel. | `test_storage`, `test_cow_format.py` | |
| M-21 | A build without proofs is marked as a development build and refused by every release tool. Missing or empty test lists fail. | `test_release_gate.py`, `test_build_toolchain.py` | |
| M-22 | Links, devices, races and names beyond the limits are refused. | `test_site_files.py`, `test_build_inputs.py` | |
| M-23 | CIDR, VPC and subnet are required. Groups are compared rule by rule. The machine is claimed before it is opened to the public. | `test_deploy_aws.py`, `test_marketplace.py` | Tested against a fake AWS account. |
| M-24 | **Partly.** Actions by commit, read-only token, digests taken from the base branch. | `test_repo_config.py` | Since 1.2.1 the job `image` builds the image with the Linux tools of `toolchain/lock.json`, each with a checked digest, and fails unless it is the one `proof/build_record.json` names; on `cfb1515` all four jobs passed. **Open:** `sources` names every change of the lock and the workflow, but `main` is not protected, so nothing stops a merge without a review. |
| M-25 | Tokens come from files or stdin. Snapshot and AMI carry the image digest and are compared block by block. | `test_deploy_aws.py`, `test_marketplace.py` | Tags are not signatures. |
| M-26 | A handler stops after 1,024 instructions. A failed page-table allocation stops the boot. | `test_arch` | Services run on the first CPU. Since iteration 38 the others run jobs, each with its own state, stack and page tables (`test_cores`). |

## Low

| ID | What changed | Tests | What remains |
| :-- | :-- | :-- | :-- |
| L-01 | All checksums and the NDP hop limit are checked. | `test_network` | |
| L-02 | Exactly one valid `Host`. | `test_http` (under M-04) | |
| L-03 | The epoch has 64 bits and does not wrap. | `test_credentials` | |
| L-04 | Each record names principal and request and is linked by a keyed HMAC. | `test_control_plane`, `test_storage` | A caller with valid rights can fill the 64 records with its own operations. |
| L-05 | Alerts in clear are ignored once keys are active. | `test_tls` | |
| L-06 | HelloRetryRequest, fragmented messages, KeyUpdate and record limits work; tested with OpenSSL. | `test_tls` | One cipher suite, one group, one signature scheme. |
| L-07 | Every child process has a deadline and an output limit. | `test_safe_run.py` | No memory limit on macOS. |
| L-08 | The region is checked and quoted. | `test_repo_config.py` | |
| L-09 | VPC and subnet have to be named; the icon URL names a commit. | `test_deploy_aws.py`, `test_marketplace.py` | |

F-01 to F-03 are kept as `test_regressions`.

The review also has four side notes without a number:

- **Dates of the self-signed certificate** are still fixed in the image (23 December 2026 to 23 December 2027). `adamantctl` pins the
  key and does not depend on them. Other clients need an issued certificate, which they need in any case.
- **ECDSA nonces** now follow RFC 6979 with fresh random bytes added (M-11).
- **CORS** still allows every origin. No credential is sent by a browser on its own, because the machine uses no cookies.
- **Metrics and the discovery document** are still public. They contain no instance id and no credential.

## A second pass, over the fixes

After the fixes, the finished image was attacked once more in a separate pass that did not start from the tests. This was
internal work and is no independent audit. It found the defects below, and the first three broke the fix for H-09. They are
fixed, and the scripts of that pass now fail.

| ID | Defect | Fix | Tests |
| :-- | :-- | :-- | :-- |
| R-1 | Creating a snapshot committed only the running volume, but marked everything staged as committed. A seal without `/web` could then publish or discard a staged page. | A snapshot commits what is staged and keeps it, in one step, as its description says. | `test_r1_*` |
| R-2 | After 4096 record versions without a commit, the next put committed by itself. An anonymous caller of a public service could so make the drafts of others durable. | The machine reserves more versions by writing the last committed volume again. Nothing uncommitted goes with it, and an older volume that somebody put in its place is refused. | `test_r2_*`, `test_m16_*_reservation` |
| R-3 | What a service stored was not reported as uncommitted. | It is reported (`staged_dirty`), also after a rollback. It does not block a commit by others, or any caller of a public counter could stop them. | `test_r3_*` |
| R-4 | A commit that failed at its last step and the next one that succeeded had the same generation. Whoever had copied the first from the disk could put it back. | The rollback floor names the committed volume by its MAC, not only by its number. | `test_r4_*` |
| R-5 | `/_acp` stored records that are not UTF-8. Every later scan was then invalid JSON. We found the same for binary files in `adamant_get_file` and `adamant_ns_walk`, and later for records stored with `PUT /_adamant/kv/<key>`, which the first fix had left out. | Such records are refused with `400` on every way in, and such files are not shown (`415`). | `test_r5_*` |
| R-6 | A restart with `"commit": false` discarded the changes of others with the right `UPGRADE` alone. | It needs the rights of a rollback when something is uncommitted. | `test_r6_*` |
| R-7 | Numbers in a `Range` header wrapped at 2^64. | Larger numbers count as beyond every file. | `test_r7_*` |

One observation is not a defect: after a `507` the new volume may be on the disk or not. The next successful commit or the next
start decides it. That follows from a disk that does not answer. The second pass did not look at the IPv6 receive path, the EL0
sandbox, the NVMe driver, the TLS decisions or the cryptographic arithmetic.

## A third pass, before version 1.1.0

The release candidate was reviewed once more, by another internal pass. It is no independent audit either. The defects below
were reproduced on the candidate and are fixed.

| ID | Defect | Fix | Tests |
| :-- | :-- | :-- | :-- |
| R-8 | The machine did not start when the firmware gave a device register window without its length: the page-table check refused the length 0. It came with the fixes for H-12 and H-16. | Such a window stays unmapped, and the device, or the part of it, is not used. | `test_h16_a_bar_without_a_length_does_not_stop_the_boot` |
| R-9 | With few free connections left, new clients took each other's half-open connection, and those clients got a reset. A browser opens up to six at once. | A handshake keeps its connection for 125 ms, and for 2 s against everything but a free or closing one. A client that finds none tries again after a second. | `test_m02_parallel_handshakes_do_not_reset_each_other` |
| R-10 | Every full segment was a packet of 1400 bytes that must not be split, and the size the client asked for was ignored. Through a VPN or tunnel that carries less, no page arrived. | No packet of a connection is larger than 1280 bytes. The client's own limit is still not read. | `test_m13_every_segment_fits_a_path_of_1280_bytes` |
| R-11 | A response was given up when the path was down for 20 s. | Two more repetitions before that. The deadline of a response is unchanged. | `test_m13_a_response_survives_a_path_that_is_down_for_20_seconds` |
| R-12 | The keys of a TLS connection stayed in memory when it ended by a reset or a deadline, until a new connection took its place. | They are cleared by the next run of the timers. | `test_h18_session_secrets_are_wiped_when_the_client_is_gone` |

A boot that gets no address now says on the console how many frames arrived and how many were refused.

## A fourth pass, over this page

Every row above was compared once more with what the review asks for, by another internal pass. These gaps were found and closed:

| ID | Finding | What was missing | Fix | Tests |
| :-- | :-- | :-- | :-- | :-- |
| R-13 | M-15 | The SYN limit and the firewall's on/off switch were answered as `durable`, but a restart brought back the defaults. | Both are in the superblock, under its MAC. A limit the interface would refuse is not taken from a disk either. Older volumes read as the defaults. | `test_m15_every_firewall_setting_survives_a_restart`, `test_m15_a_limit_*` |
| R-14 | M-09 | A certificate became permanent without a test handshake. | See M-09. | `test_m09_a_certificate_is_tried_before_it_is_kept`, `test_m09_the_acme_command_keeps_only_what_it_tried` |
| R-15 | H-03 | The first claim was refused over MCP when it said `commit`, although the machine's own text allows it. | It is accepted on every interface. | `test_h03_the_claim_may_say_commit_on_every_interface` |
| R-16 | H-09 | Whoever had installed a certificate or changed the firewall could not commit it with a seal for that tree. | A commit needs the trees with changes, also `/factotum` and `/net`. | `test_h09_whoever_staged_a_change_may_commit_it` |
| R-17 | H-16 | One failed disk read during the boot made the volume unusable until the next boot. A controller that failed twice was not tried again. | The read is repeated, and the next commit restarts the controller. | `test_h16_one_failed_read_*`, `test_h16_a_controller_that_works_again_*` |
| R-18 | H-10 | A client that had filled the receive window had its bare acknowledgements ignored. | They count at the right edge of the window. | `tcp_bare_acks_from_the_right_edge_count` |
| R-19 | M-02 | Without a counter frequency from the firmware the kernel had no deadlines. | It assumes 1 GHz. On a slower counter every wait is longer. | `test_m02_a_counter_without_a_frequency_*` |
| R-20 | L-04 | A refused power request and a wrong seal in an ACP frame left no record. | Both are recorded. | `test_h03_a_refused_seal_in_a_frame_is_recorded`, `test_l04_a_refused_power_request_is_recorded` |
| R-21 | H-12 | The page tables stayed writable after they were in force. | They are mapped read-only. | every boot of the simulator checks it |

## Version 1.1.1: three gaps found while writing a design note

Writing a description of the names and credentials, with every example replayed against the machine, showed three places where
1.1.0 did less than its documents said. All three were reproduced on the 1.1.0 image first.

| ID | Defect | Fix | Tests |
| :-- | :-- | :-- | :-- |
| R-22 | `mint_cap` ignored a field it does not know. Whoever asked for a seal with `"prefix": "/kv/orders/"` got one for all of `/kv`, and no warning. | Such a request is refused as `unknown_argument`. | `test_m08_mint_cap_refuses_a_limit_it_does_not_know` |
| R-23 | A tree outside the seal and a missing path both answered `404`, with different texts, so a seal could find out which trees it was not given. In `/dump`, a snapshot number out of range answered `400` and showed the same. | One text for both. The audit log keeps the reason. | `test_m06_a_hidden_tree_answers_like_a_missing_path` |
| R-24 | `tools/list` showed all 23 tools to every seal. An agent read, and paid for, the description of tools it could not use. | The list follows the authorization table (`tool_listed`). | `test_h09_tools_list_shows_what_the_seal_can_use`, `tool_listed_follows_the_matrix` |

R-23 is about the bytes of the answer. Whether the two answers also take the same time was not measured.

## Version 1.2.0: three agents at work

Three agents that knew nothing about the machine each got a small job on 1.1.1: change two texts on a page and publish them;
hand a helper a credential for `orders/` only; take over from another agent and add a page. There were drafts of another agent
on the machine. None of them finished cleanly, for reasons that lie in the machine. The defects:

| ID | Defect | Fix | Tests |
| :-- | :-- | :-- | :-- |
| R-25 | A commit published whatever anybody had staged. One agent's snapshot published the unfinished page of another; one stopped with its work undone to avoid that. | A draft belongs to its author. Commit, the `commit` flag and snapshots publish nothing of others. | `test_d01_*`, `drafts_of_others_need_admin` |
| R-26 | A rollback destroyed what everybody had staged. | It drops the caller's drafts, or one of them. Those of others need `COMMIT` and `ADMIN` on `/web`. | `test_d01_a_draft_is_private_until_then`, `test_d05_*` |
| R-27 | Two agents that changed the same file overwrote each other without notice. | A draft remembers the ETag it was made from. The commit compares, and writing tools take `if_etag`. | `test_d02_*`, `draft_publishes_only_what_its_author_has_seen` |
| R-28 | R-22 was closed for `mint_cap` alone. Every other tool still ignored arguments it does not know. | The accepted names are taken from the text that `tools/list` shows, for MCP and for the REST bodies. | `test_u01_*` |
| R-29 | A seal opened a whole tree, never a part of it. | A seal can be limited to one path of `/web` or `/kv`. | `test_p01_*` to `test_p06_*`, `seal_path_covers`, `seal_path_has_one_tree` |
| R-30 | A restart dropped the work of others without a word. | It is refused with `409` while others have drafts, unless the caller may and does say `discard_drafts`. | `test_d06_*` |
| R-31 | The audit log named the tool and not the file or key. The holder of a seal could not see its rights or its end. `/`, `/dump` and `/net` could not be listed; one agent tried about 2,240 file names. | The log names the path or key to readers who may read that tree. `adamant_status` has `you`. Every tree can be listed. | `test_p07_*`, `test_u02_*` |
| R-32 | Nothing told a durable record from one that a restart would drop, and a commit made the records of others durable without a word. | A record that is not committed shows `uncommitted_by`. Commit and snapshot name the files and records, if the caller may read them. | `test_k01_*`, `test_k02_*` |
| R-35 | One agent's commit published the half-finished records of all others, by design and in every release up to 1.2.1. A trial with two agents that translated words at the same time showed it. | A record is a draft of its author, like a file: nobody else sees it, only its author's commit publishes it, and a newer published version is a conflict. Results of services stay in force at once. | `test_k01_*` to `test_k06_*`, `test_h09_commit_needs_*`, Parley's `sessions` |

R-33 was found while 1.2.0 was written, and no release has it: the first `adamant_edit_file` compared the old text at every place of the
file. A caller with `READ` and `WRITE` on one file could make 3 MB times 90 KB comparisons of it, minutes in which the machine serves
nobody. The search does not go back in the text now, and its time is the sum of the two lengths (`test_d07_no_text_makes_the_search_slow`).

The same three jobs were then given to three new agents, on 1.2.0 without `adamant_search`, `uncommitted_by` and the short status, which
came from their reports. All three finished, and the drafts of the other agent were untouched.

| Job | Calls, 1.1.1 → 1.2.0 | Refused or failed | Bytes sent to the agent |
| :-- | --: | --: | --: |
| Change two texts and publish | 125 → 22 | 79 → 0 | 191 KB → 61 KB |
| A credential for `orders/`, two changes | 55 → 29 | 12 → 7 | 99 KB → 29 KB |
| Take over and add a page | 2,379 → 44 | 2,294 → 0 | 560 KB → 108 KB |

The seven refusals of the second job were the agent's own checks that its helper cannot reach anything else. One run of each job says what
stood in the way, not how much faster agents are in general.

What this does not do is in [`SECURITY.md`](SECURITY.md#3-who-may-do-what), under "Limits of drafts and paths".

## After version 1.2.0: a start without its instance id

Two starts on EC2 printed `iid=` with nothing behind it, both on 25 December 2026: the first start of a test build, and release 1.2.0 on its
second instance after a stop and start. The id is only displayed, on the console and to the owner in the status, so nothing else failed.

| ID | Defect | Fix | Tests |
| :-- | :-- | :-- | :-- |
| R-34 | The metadata service was asked during the start only. Twelve refused connections used up all tries in 0.6 s, and one error answer ended the question at once. The id then stayed unknown until the next start. A silent service delayed the start by 10 s. | The start waits at most 0.6 s for the id. The running machine goes on asking, up to 40 connections in about two minutes, with pauses that double from 50 ms to 3.2 s. After a malformed answer it waits 3.2 s and asks for a new token; nothing of that answer is used. An id that comes later gets its own `[NET]` line. | `test_h04_a_service_that_is_not_up_yet_is_asked_again`, `test_h04_an_error_answer_is_not_the_last_word`, `test_h04_a_silent_metadata_service_does_not_hold_the_boot`, `imds_pauses` |

**What the service did at those two starts is not known.** In the simulator a refusal for 1 or 2 s gives the same empty line and makes the
start 0.61 s longer. The start on EC2 took 0.58 and 0.66 s longer than the two good ones, so a refusal fits best. An error answer such as 503
gives the same line without the delay, and other parts of a start vary too. The fix covers both. It has been tested in emulation only.

These limits are known and not changed:

- **Ten wrong credentials** from one address also lock out the owner at that address, until a try is free again. One comes back every four seconds.
- **DHCP** is not tried again when none of the five requests during the boot is answered.
- **All 16 connections** can be held by several addresses together. Each one ends at its deadline.
- **`firewall_drops`** also counts connections refused because all 16 are taken, and the status does not show the limit on new connections.
  An operator cannot tell the two apart from outside.

## Real hardware

All runs were on `t4g.nano` instances (Graviton2) in `us-east-1`. The instances of the test runs were terminated afterwards.

**Release 1.2.1** (`360ecd44e0f28a41…`), on 27 December 2026. [Record](../cloud/aws/live_qualification_v1.2.1.json). The AMI was made from
the release build of this checkout (`--allow-local-build`), whose digest is that of the file in the GitHub release.

- `deploy_ec2.py verify-live` passed its 26 checks, the same as for 1.2.0. After the reboot, which took at most 2.88 s, the instance
  answered as 1.2.1, and the console named the image of the release.
- Not repeated for 1.2.1: the stop and start, and the checks of what 1.2.0 added.

**Release 1.2.0** (`5d1cc0e9131f915c…`), on 25 December 2026. [Record](../cloud/aws/live_qualification_v1.2.0.json). `deploy_ec2.py`
downloaded the image from the GitHub release and checked its digest.

- `deploy_ec2.py verify-live` passed its 26 checks: the 23 of 1.1.0, the owner's commit, a dropped draft and the restored page.
  The reboot took at most 2.65 s: the script waits 2.5 s before it asks. Measured finely on 26 December, 30 reboots of this image took
  1.39 to 1.52 s ([trials](../cloud/aws/measurements_v1.2.0.json)).
- What 1.2.0 adds worked: a seal for `/kv/orders/` reads its own record and gets "not found" for another one, a draft is not public, the
  slower of two drafts of one page gets 409, search finds the published text, and an unknown argument is refused.
- Then the instance was stopped and started. Key, owner, generation, content hash, page, records, service and snapshot were unchanged, and
  commits worked. The stop took 268 s, the start 5.6 s. Ports 22, 23 and 8080 did not answer.
- **Inconclusive there, repeated on a second instance:** that the console prints no new bootstrap token after a stop and start. The first
  script read the console before it was complete. On the second instance the complete console had none. It also shows no instance id (R-34). That instance has served
  `adamant.baifai.dev` since then.
- `baifai.dev` runs an image of 1.2.0 with its own pages since 25 December 2026. That image passed the same suites and `verify-live`.

**The image of release 1.1.0** (`aa7423a5c6d7c137…`, commit `53692ce`), on 24 December 2026.
[Record](../cloud/aws/live_qualification_v1.1.0.json).

- `deploy_ec2.py verify-live` passed the 23 checks it had then: key and bootstrap token from the serial console, TLS 1.3, attestation, seals, a
  service, a snapshot, and key, owner, files, records and audit log after a reboot of 2.83 s.
- Then the instance was stopped and started. Key, owner, generation, content hash, page, record, service and
  snapshot were unchanged, and commits worked. The stop took 253 s, the start 6.4 s. The console printed no new bootstrap token.
- After a commit at run time `rollback_floor_pending` was `false`: this firmware can write its variables while the system runs.
- The console named the image by the `payload_sha256` of `proof/build_record.json`.
- **Inconclusive:** three further checks were meant to show that the limit on new connections (R-13) holds after a stop and start. They
  used `firewall_drops`, which reads the same with any limit once all 16 connections are taken. R-13 is shown in emulation only.

**An earlier image** (`6a9d33abe6548bc2…`, commit `d5a369a`), with the fixes of the first two passes, on 24 December 2026:

- `deploy_ec2.py verify-live` passed its 25 checks: key and bootstrap token from the serial console, TLS 1.3, attestation, seals, a service,
  a snapshot, and key, owner, files, records and audit log after a reboot of at most 2.65 s.
- A second test also stopped and started the instance and read its disk from outside. Key, owner, files and records were still there,
  and neither the TLS key nor the owner token was on the disk. Three of its 35 checks failed, because the test committed with a seal for
  `/web` while a record was waiting, which the machine has to refuse. `verify-live` has been corrected since.

## The browser port

`wasm/` makes the same decisions with the same policy functions, writes the same volume format and has the same corrections,
R-1 to R-7 included. `wasm/check.py` compares it with the ARM64 image request by request and runs those attack tests that apply to
a browser tab. A tab has no TLS, MMU or disk controller, so the findings about them do not apply. A volume of an older version is
refused with a message; "Start fresh" keeps it, but nothing can open it any more. The port has been published at
<https://adamant-wasm.baifai.dev> since 23 December 2026, without the corrections of the fourth pass.

## Before a release

The review asks for more than emulation. These points are open:

1. **Boot this image on one instance of each other type** before relying on it (H-18). A power cut on EBS and real NVMe and ENA resets
   have not been tried on any.
2. **Existing machines.** Format 1 volumes are not migrated. Export site and records, install the new image, claim it, import, and
   replace the certificate. Treat old snapshots and backups as containing keys.
3. **Done for v1.2.0 and v1.2.1:** published, run on AWS, then `RELEASE_TAG` and `PINNED_EFI_SHA256` changed together (H-17).
4. **CI.** Require a review of `.github/` and `toolchain/` before a merge (M-24). Since 1.2.1 the image is built there, with checked digests.
5. **H-14.** Prove the machine code of the supervisor and what remains of assembly, or keep saying that they are trusted.

Timing measurements on Graviton, and a review of the cryptography by somebody who did not write it, have not been done.
