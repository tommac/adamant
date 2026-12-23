# Adamant OS 1.0 — System Architecture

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
code synthesized from **121 totality-proven pure BAIFAI functions** (`9,879`
AArch64 words, verified across **136 Lean 4 theorems**) paired with an audited
hardware abstraction layer (`0` bytes of C, `0` bytes of Rust, `0` bytes of Go).

Human end-users consume the **workloads** hosted on Adamant—fast HTTPS/HTTP web
applications, REST/JSON endpoints, and transactional database-backed server
functions—while **agents** exclusively deploy, monitor, and self-heal the
machine over capability-sealed TLS 1.3 channels.

---

## 2. Structural Synthesis: Ideas Adapted from Plan 9 and 9front

Adamant adapts four foundational concepts from Bell Labs Plan 9 and 9front,
re-engineered for machine-to-machine operation:

| Plan 9 / 9front Idea | Adamant OS 1.0 Adaptation |
| :--- | :--- |
| **Per-process private namespaces (`rfork RFNAMEG`)** | Every delegated agent capability seal (`cap_<meta16hex>_<mac16hex>`) carries an attenuated 8-bit `ns_mask`. Subsystems outside that mask do not return "permission denied"—they are **unnameable (`404`)** in that agent's universe. |
| **Unified synthetic file trees (`9P`)** | Eight typed kernel trees (`/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, `/sys`) exposed deterministically over TLS 1.3 (`adamant_ns_walk` and binary `/_acp`). |
| **`factotum` zero-key-exposure enclave** | Ed25519 and X25519 keys live in RAM. The P-256 TLS key is also written unencrypted to the NVMe volume header so certificates survive reboot. Agents request signatures (`/factotum/sign` or `ACP` opcode `5`) and mint/revoke attenuated sub-agent capability seals; the API decision function is proven to refuse raw key export (`403`). |
| **Venti + Fossil content-addressed `/dump` & `rcpu`** | Dual-ring NVMe storage is sealed by a **256-bit SHA-256 Merkle Root**. Up to 8 `O(1)` Copy-on-Write snapshots are browsable live at `/dump/<0..7>/*` (`405` immutable), and `rcpu` evaluates one of seven built-in, totality-proven handlers. |

These are adaptations of published ideas, not compatible implementations:
Adamant does not speak 9P, and its `rfork`, `factotum`, Venti-style `/dump`,
plumber and `rcpu` features share the originals' intent rather than their
interfaces. Adamant is not affiliated with or endorsed by the Plan 9 Foundation
or the 9front project and contains none of their code. Plan 9 is a registered
trademark of the Plan 9 Foundation.

---

## 3. Physical 32 MiB Bare-Metal Workspace & 4-Level `W^X` MMU Layout

At boot, `hal/arm64/boot.S` allocates a 32 MiB physical workspace, terminates
UEFI via `ExitBootServices`, self-reassembles the BAIFAI kernel twice in RAM
(`Gen1 -> Gen2`, requiring 100% byte identity with the reference image), and
constructs 4-level 48-bit ARMv8 page tables (`L0 -> L1 -> L2 -> L3`, 4 KiB
granule) checked at every page by `bf_mmu_pte_attr` and `bf_mmu_wx_valid`:

```mermaid
flowchart TD
    EFI["Loaded PE32+ Image (.text + .rodata)<br/>Mapped RO+X (AP=EL1_RO, UXN=1)"]
    G0["WS + 0x000000 (4 KiB)<br/>UNMAPPED Kernel Stack Guard Page"]
    STK["WS + 0x001000 .. 0x040000 (252 KiB)<br/>Kernel Stack — RW+NX (PXN=1, UXN=1)"]
    GEN1["WS + 0x040000 .. 0x080000 (256 KiB)<br/>Bootstrap Gen-1 Bank — UNMAPPED After Boot"]
    GEN2["WS + 0x080000 .. 0x0C0000 (256 KiB)<br/>Active Verified BAIFAI Gen-2 Kernel — Strict RO+X"]
    DMA["WS + 0x0C0000 .. 0x140000 (512 KiB)<br/>Control Block, NVMe/ENA Queues, 4-Level Page Tables — RW+NX"]
    EL0["WS + 0x140000 .. 0x180000 (256 KiB)<br/>4 KiB Lower Guard (UNMAPPED) + Worker Sandbox + 4 KiB Upper Guard (UNMAPPED)"]
    COW["WS + 0x180000 .. 0x2000000 (~30.5 MiB)<br/>TLS 1.3 Contexts, TCP Rings, Live/Staged 2 MiB Merkle CoW Volumes, 8x 2 MiB Snapshots — RW+NX"]

    EFI --> G0 --> STK --> GEN1 --> GEN2 --> DMA --> EL0 --> COW
```

On ARMv8 hardware (`CurrentEL == EL1`), `mmu_init_strict_wx` flushes active
cache lines, switches `TTBR0_EL1` to the verified L0 root, disables unused
`TTBR1_EL1` walks (`TCR_EL1.EPD1 = 1`), and sets **`SCTLR_EL1.WXN = 1`**.

---

## 4. Storage, ACID Database, & Built-In Server Functions

Each 2 MiB Copy-on-Write volume (`ADMNTCOW`) unifies four persistent tables
under one **256-bit SHA-256 digest** (`+0x80..0x9F`), called the Merkle root in
the API. It is a single linear hash over the volume span, not a hash tree:

1. **Inode Directory (`64 x 192B`)**: Public web assets served by Beacon on
   `:80` and `:443` with FNV-64 `ETag` (`304 Not Modified`), directory `301`
   canonicalization, strict CSP, and HSTS.
2. **ACID Transactional KV Store (`64 x 256B`)**: Monotonic 32-bit versioned
   records supporting unconditional writes (`cas_mode=0`), optimistic
   Compare-And-Swap (`cas_mode=1`, returning `409 Conflict` on version skew),
   insert-if-absent (`cas_mode=2`), and prefix/range scans (`adamant_kv_scan`).
3. **Service Table (`16 x 256B`)**: Stateful and stateless built-in
   BAIFAI handlers mounted at `/api/<service>` (such as atomic counters,
   accumulators, watermarks, inventory floor debits, and keyed PRFs). Handler
   code is fixed and proven total at build time. Deployment is refused (`422`)
   unless the caller sets `proven_total`; no proof is checked at run time, and
   runtime guard-page faults are isolated by `VBAR_EL1` without crashing the OS.
4. **Hash-Chained Security Audit Ring (`64 x 128B`)**: Event chain stepped
   via `bf_audit_chain_step` (64-bit FNV-1a chaining) on every boot, mutation,
   capability mint/revocation, and power transition. The chain detects
   accidental corruption and reordering; it is not cryptographic tamper
   evidence.
