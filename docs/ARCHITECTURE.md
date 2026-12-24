# Adamant OS 1.1 — System Architecture

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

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
code: <!--n functions-->211<!--/n--> total BAIFAI functions (<!--n words-->18,258<!--/n--> AArch64 words, checked by
<!--n theorems_machine_code-->226<!--/n--> Lean 4 theorems, <!--n proven_percent-->42.1%<!--/n--> of the executable bytes) and a larger
handwritten hardware layer, which is tested and not proven (`0` bytes of C, `0` bytes of Rust, `0` bytes of Go).

Human end-users consume the **workloads** hosted on Adamant—fast HTTPS/HTTP web
applications, REST/JSON endpoints, and transactional database-backed server
functions—while **agents** exclusively deploy, monitor, and self-heal the
machine over capability-sealed TLS 1.3 channels.

---

## 2. Structural Synthesis: Ideas Adapted from Plan 9 and 9front

Adamant adapts four foundational concepts from Bell Labs Plan 9 and 9front,
re-engineered for machine-to-machine operation:

| Plan 9 / 9front Idea | Adamant OS 1.1 Adaptation |
| :--- | :--- |
| **Per-process private namespaces (`rfork RFNAMEG`)** | Every delegated agent capability seal (`cap_<32 hex>_<32 hex>`) carries an attenuated 8-bit `ns_mask`. Subsystems outside that mask do not return "permission denied": they answer, byte for byte, like a path that does not exist (`404`), and their tools are missing from `tools/list`. |
| **Unified synthetic file trees (`9P`)** | Eight typed kernel trees (`/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, `/sys`) exposed deterministically over TLS 1.3 (`adamant_ns_walk` and binary `/_acp`). |
| **`factotum` holds the keys** | An Ed25519 key, new at every boot, signs attestations with a fixed prefix. The P-256 TLS key signs handshakes and certificate requests for itself; on disk it is in a block sealed under a key from a firmware variable. X25519 keys live for one handshake. Agents request signatures (`SIGN` right; `/factotum/sign` or `ACP` opcode `5`) and mint seals; no interface returns a private key (`403`). |
| **Venti + Fossil content-addressed `/dump` & `rcpu`** | Two volume areas on NVMe are authenticated with HMAC-SHA-256. Up to 8 snapshots are browsable live at `/dump/<0..7>/*` (`405` immutable), and `rcpu` evaluates one of seven built-in handlers. |

These are adaptations of published ideas, not compatible implementations:
Adamant does not speak 9P, and its `rfork`, `factotum`, Venti-style `/dump`,
plumber and `rcpu` features share the originals' intent rather than their
interfaces. Adamant is not affiliated with or endorsed by the Plan 9 Foundation
or the 9front project and contains none of their code. Plan 9 is a registered
trademark of the Plan 9 Foundation.

---

## 3. Physical 160 MiB Bare-Metal Workspace & 4-Level `W^X` MMU Layout

The first instructions of the image check the exception level and that the
firmware's MMU is on; otherwise it stops before it calls the firmware. An image
entered at EL2 continues at EL1 on tables of its own. At boot,
`hal/arm64/boot.S` allocates a 160 MiB workspace, terminates UEFI via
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
    EL0["WS + 0x0200000 .. 0x0240000 (256 KiB)<br/>EL0: 8 KiB Handler Code, 4 KiB Stack, Everything Around Them UNMAPPED"]
    NET["WS + 0x0300000 .. 0x1200000<br/>TCP Receive Buffers, TLS Sessions, HTTP Buffers: RW+NX"]
    COW["WS + 0x1200000 .. 0x5400000<br/>Live, Staged and Readback Volume, 8 Snapshots, 6 MiB Each: RW+NX"]
    TX["WS + 0x5400000 .. 0x9400000<br/>16 TCP Transmit Buffers, 4 MiB Each: RW+NX"]

    EFI --> G0 --> STK --> GEN1 --> GEN2 --> CTL --> DMA --> PT --> EL0 --> NET --> COW --> TX
```

`mmu_init_strict_wx` flushes active cache lines, switches `TTBR0_EL1` to the
new L0 root, disables unused `TTBR1_EL1` walks (`TCR_EL1.EPD1 = 1`), and sets
**`SCTLR_EL1.WXN = 1`**. One CPU runs everything; no code starts a second one.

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


1. **Inode Directory (128 files)**: Public web assets served by Beacon on
   `:80` and `:443` with FNV-64 `ETag` (`304 Not Modified`), directory `301`
   canonicalization, strict CSP, and HSTS.
2. **Key-Value Store (`64 x 256B`)**: records with 32-bit versions that are never
   issued twice, also after a rollback, a restore or a crash, supporting unconditional writes (`cas_mode=0`), optimistic
   Compare-And-Swap (`cas_mode=1`, returning `409 Conflict` on version skew),
   insert-if-absent (`cas_mode=2`), and prefix/range scans (`adamant_kv_scan`).
3. **Service Table (`16 x 256B`)**: built-in handlers mounted at
   `/api/<service>` (such as atomic counters, accumulators, watermarks, inventory
   floor debits, and keyed PRFs). A deployment names the handler's code by
   SHA-256, and the kernel compares it with the running code before every run.
   Handlers run at EL0 and see two code pages and one stack page. After 1024
   instructions, or on any fault, the kernel ends the run and reports it.
4. **Hash-Chained Security Audit Ring (`64 x 128B`)**: a record for every boot,
   change, refused change, minted or revoked seal, and power action, with the
   caller and the request number. Each link is an HMAC-SHA-256 over the previous
   link and the record. Count, first and last link are in the authenticated
   superblock, so changed, removed and reordered records on the disk are noticed.
   At most 16 of the 64 records are refusals; further refusals are only counted.
   Records since the last commit are lost at a crash.
