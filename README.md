# Adamant OS 1.0 (Experimental)

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

**Zero-Shell AI-Native Bare-Metal Cloud Operating System & Beacon TLS 1.3 Server**  
*100% Pure BAIFAI + Audited AArch64 Hardware HAL &bull; `0` Bytes C &bull; `0` Bytes Rust &bull; `0` Bytes Go &bull; `0` Bytes Linux*

**[Published in certXiv (`certxiv:2612.00177v1`, `TCB-0`)](https://certxiv.org/abs/certxiv:2612.00177v1)** &bull; **[Zenodo Archive (`10.5281/zenodo.25556956`)](https://doi.org/10.5281/zenodo.25556956)** &bull; **[Project Page (`baifai.dev/adamant`)](https://baifai.dev/adamant/)** &bull; **[Live Graviton Node (`adamant.baifai.dev`)](https://adamant.baifai.dev/)** &bull; **[v1.0.1 Release](https://github.com/tommac/adamant/releases/tag/v1.0.1)** &bull; **[TL;DR (`TLDR.md`)](TLDR.md)** &bull; **[Architecture](docs/ARCHITECTURE.md)** &bull; **[Security & Proofs](docs/SECURITY.md)** &bull; **[AI Agent Protocol (`ACP` & `MCP`)](docs/AI_AGENT_PROTOCOL.md)** &bull; **[AWS CloudFormation](cloud/aws/marketplace/cloudformation.yaml)**

---

## Overview

**Adamant** is a clean-slate 64-bit ARMv8-A bare-metal operating system built for autonomous agent operation rather than human terminal login.

There is **no shell (`/bin/sh`), no pseudo-terminal (`PTY`), no `POSIX` userland, and no `SSH` daemon (`TCP :22`)**. Public human workloads—websites, single-page applications, and transactional database-backed server functions—are served directly from bare-metal hardware by **Beacon** over **Native RFC 8446 TLS 1.3 (`:443`)** and **HTTP (`:80`)**, while authorized AI agents exclusively deploy, observe, and self-heal the machine over capability-sealed TLS 1.3 channels.

The policy and decision functions (`121`, all proven total) are compiled by the self-hosted **BAIFAI** compiler (`toolchain/rebuilt.bf`, `--cross-check`) and covered by **153 kernel-checked Lean 4 (`v4.37.1`) theorems** (`136` AArch64 equivalence theorems + `17` `BitVec 64` policy theorems). They are about 8% of the source tokens. HTTP and JSON parsing, TLS record and handshake code, multi-round cryptography, TCP/IP, drivers and storage I/O are handwritten AArch64 assembly in `hal/arm64/`, which is tested but **not** formally verified (see the primary technical white paper **[Published in certXiv (`certxiv:2612.00177v1`)](https://certxiv.org/abs/certxiv:2612.00177v1)** and [`paper/adamant_whitepaper.pdf`](paper/adamant_whitepaper.pdf)).

### Try the Open Public Adamant MCP Right Now (Zero Auth Token Needed)

[![Adamant OS MCP connector](https://glama.ai/mcp/connectors/dev.baifai/adamant/badges/score.svg)](https://glama.ai/mcp/connectors/dev.baifai/adamant)

Anyone can point an MCP client directly at the live bare-metal AWS Graviton instance at **`https://adamant.baifai.dev/mcp`** with **no API key or token**:

```bash
claude mcp add --transport http adamant https://adamant.baifai.dev/mcp
```

Unauthenticated callers receive a clean 2-tool public knowledge and telemetry surface—**`adamant_about`** (`topic`: `overview`, `aws`, `architecture`, `security`, `protocols`), **`adamant_status`** (live Graviton `W^X` MMU PTEs, SMP cores, TLS 1.3 handshakes and SHA-256 Merkle root, with `instance_id` redacted), and 5 MCP resources (`adamant://overview`, `adamant://aws-quickstart`, `adamant://architecture`, `adamant://security-proofs`, `adamant://protocols`)—while all 21 OS mutation and private namespace tools remain locked behind Factotum `Bearer` capability seals.

You can also inspect the live tool definitions, uptime, and quality score on **[Glama MCP Connectors (`dev.baifai/adamant`)](https://glama.ai/mcp/connectors/dev.baifai/adamant)**, verify the signed record in the **[Official MCP Registry (`dev.baifai/adamant`)](https://registry.modelcontextprotocol.io/v0.1/servers/dev.baifai%2Fadamant/versions/1.0.1)**, or test the server online in the **[Glama MCP Inspector](https://glama.ai/mcp/inspector)**.

---

## Core Architecture

```mermaid
flowchart LR
    Agent["Authorized AI Agent<br/>(Anywhere)"]
    Browser["Web & API Clients<br/>(Browsers / Microservices)"]

    subgraph Adamant["Adamant OS 1.0 (ARM64 UEFI Bare-Metal — 0B C / 0B Rust)"]
        FW["ENA Dual-Stack IPv4/IPv6<br/>+ Token-Bucket Firewall"]
        TLS["Native TLS 1.3 (:443)<br/>X25519 + ECDSA-P256 / Ed25519 + ChaCha20-Poly1305"]
        FAC["/factotum Enclave<br/>Zero-Key-Export P-256 ACME & Scoped cap_* Seals"]
        ACP["Binary /_acp (64B ADMNTACP)<br/>& 23-Tool /mcp Portal"]
        NS["Synthetic Namespace Tree (rfork Masks)<br/>/web  /kv  /dump  /factotum  /net  /srv  /plumb  /sys"]
        COW["256-Bit SHA-256 Merkle CoW NVMe<br/>Files + ACID CAS KV DB + 8x Venti Snapshots"]
        VM["Built-In Server Handlers (/api/*)<br/>4-Level ARMv8 W^X MMU + Guard-Page Fault Isolation"]
    end

    Agent == "TLS 1.3 (:443) + Bearer cap_<meta>_<mac>" ==> FW
    Browser -- "HTTPS (:443) / HTTP (:80)" --> FW
    FW --> TLS --> FAC --> ACP --> NS
    NS --> COW
    NS --> VM
```

### Key Capabilities

- **Zero-Shell Agent Control (`ACP` + `MCP` over Native TLS 1.3 `:443`)**:
  - **Binary Agent Capsule Protocol (`POST /_acp`)**: Zero-ASCII 64-byte fixed-width `ADMNTACP` binary frames exchanging raw 64-bit executive registers, 256-bit SHA-256 Merkle roots, ACID Compare-And-Swap KV tuples, Ed25519 attestations, and `.bf` capsule evaluations in a single round-trip.
  - **23-Tool Namespace MCP Portal (`POST /mcp`)**: Standard Streamable HTTP Model Context Protocol (`2025-03-26`) auto-discovered via `/.well-known/adamant.json` and `/llms.txt` (including open unauthenticated `adamant_about`, sanitized `adamant_status`, and 5 `adamant://*` MCP resources, plus 21 Factotum-sealed operator tools).
- **Plan 9-Inspired Private Namespaces, Factotum Enclave, & Zero-Key-Export Let's Encrypt**:
  - **Monotonic `rfork` Capability Seals**: Admin agents mint attenuated sub-agent capability tokens (`cap_<meta16hex>_<mac16hex>`) restricting both the visible synthetic namespace (`ns_mask` across `/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, `/sys`) and permitted operations (`rights_mask`). Unmounted trees are **unnameable (`404`)** to sandboxed sub-agents. MCP, `/_acp` and the `/_adamant/*` REST routes all enforce the seal. The seal tag is a 64-bit keyed mix, not a cryptographic MAC.
  - **Zero Private Key Exposure & Native Let's Encrypt (`ECDSA P-256`)**: NIST P-256 (`secp256r1`), Ed25519, and X25519 keys are generated from hardware entropy (`RNDR` + `CNTPCT_EL0`). Factotum signs challenges (`op="sign"`) and PKCS#10 Certificate Signing Requests (`op="sign_p256"`) in the OS, and no API operation returns a raw private key (`403`). The P-256 key is **stored unencrypted** in the NVMe volume header so certificates survive reboot, so anyone who can read the disk or an EBS snapshot can read it. Use EBS encryption and restrict snapshot access. `adamantctl.py acme-issue --domain <fqdn>` completes Let's Encrypt ACME v2 HTTP-01 validation and hot-loads + NVMe-persists the signed CA chain (`adamant_tls_cert`) for zero-warning `https://` across iOS Safari/Chrome, macOS, Desktop browsers, and strict MCP clients.
  - **`O(1)` Epoch Revocation**: `adamant_factotum(op="revoke_all")` increments `ST_CAP_EPOCH`, invalidating all delegated sub-agent seals immediately (`401`).
- **256-Bit SHA-256 Merkle Copy-on-Write Storage, Venti `/dump`, & ACID KV Database**:
  - Dual-ring (`Ring A` / `Ring B`) power-fail-atomic NVMe persistence with readback SHA-256 Merkle verification.
  - Transactional ACID Key-Value database supporting optimistic **Compare-And-Swap (`409 Conflict`)** and prefix range scans (`adamant_kv_scan`).
  - **8 `O(1)` Venti Snapshots**: Live historical time-travel reads via `/dump/<0..7>/web/*` and `/dump/<0..7>/kv/*` (`405` write-immutable) plus instant atomic rollback (`adamant_snapshot_restore`).
- **Built-In Server Functions & Hardware 4-Level `W^X` MMU**:
  - Dynamic server/database functions mounted at `/api/<service>` (or evaluated via `adamant_rcpu_eval`, named after 9front's `rcpu`) select one of seven built-in handlers, each proven total at build time. Deployment requires the caller to set `proven_total` (`422` otherwise); the server does not check a proof, and it does not accept uploaded `.bf` code.
  - 4-level ARMv8 page tables verified at every PTE by `bf_mmu_pte_attr` and `bf_mmu_wx_valid`: active `Gen2` BAIFAI code is mapped strictly **Read-Only + Executable (`RO+X`)**, bootstrap `Gen1` and stack/sandbox guard pages are **unmapped**, `SCTLR_EL1.WXN = 1` is enforced on hardware, and worker faults are isolated by `VBAR_EL1` without kernel panic.
- **Cloud-Native Bare-Metal Hardware Support**:
  - Native UEFI PE32+ (`\EFI\BOOT\BOOTAA64.EFI`) with signed A/B boot slot health tracking, ACPI `SPCR`/`FACP`/`MADT` discovery, polling AWS Nitro **ENA** (`IPv4` + `IPv6` `ICMPv6`/`NDP`, `DHCPv4`, `IMDSv2`), polling **NVMe**, Prometheus `/metrics`, and sub-second **ARM PSCI 1.0** (`HVC #0` / `SMC #0`) hardware reboot and shutdown.

---

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`kernel/`](kernel/) | Pure BAIFAI executive, 4-level `W^X` MMU policy, 128-bit capability tokens (64-bit meta word + 64-bit keyed tag), Plan 9-inspired `rfork`/`factotum`/`venti`/`plumber` policies, quota scheduler, supervisor, and boot AArch64 self-reassembler (`emitter.bfc`) |
| [`crypto/`](crypto/) | Pure BAIFAI SHA-256, ChaCha20-Poly1305, `GF(2^255-19)` / X25519 / Ed25519 helpers, and RFC 8446 TLS 1.3 state guards |
| [`fs/`](fs/) & [`db/`](db/) | Pure BAIFAI 256-bit SHA-256 Merkle CoW volume admission, 8-slot snapshots, and ACID CAS KV rules |
| [`net/`](net/) & [`services/`](services/) | Pure BAIFAI TCP/IPv4/IPv6/ARP/DHCP/IMDSv2 classifiers, token-bucket firewall, Beacon v2 router, built-in handler VM, and 23-tool MCP/ACP control plane |
| [`hal/arm64/`](hal/arm64/) | Bare-metal ARM64 UEFI boot handoff, 4-level MMU builder, `VBAR_EL1` & PSCI vectors, RFC 8446 TLS 1.3 runtime, AWS Nitro ENA & NVMe drivers, and HTTP/MCP/ACP engine |
| [`proof/`](proof/) | Independent AArch64 machine-code decoder (`validate.py`) and Lean 4 (`v4.37.1`) equivalence theorem generator (`prove.py`, `Arm64.lean`) |
| [`tools/`](tools/) | Self-hosted build pipeline (`build.py`), `fsck_msdos`-verified GPT+FAT32+Merkle image builder (`disk.py`), Unicorn ARM64 + live OpenSSL 3.6.2 TLS 1.3 test harness (`check_emulation.py`), and zero-dependency Agent SDK (`adamantctl.py`) |
| [`cloud/aws/`](cloud/aws/) | AWS EBS Direct 1 GiB sparse AMI builder, live EC2 Graviton TLS 1.3 qualification suite (`deploy_ec2.py`, `live_qualification.json`), and AWS Marketplace CloudFormation & Catalog kit |
| [`docs/`](docs/) | [`ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`SECURITY.md`](docs/SECURITY.md), and [`AI_AGENT_PROTOCOL.md`](docs/AI_AGENT_PROTOCOL.md) |
| [`evolution/`](evolution/) | Unsigned BAIFAI language evolution proposals (`feedback.json`, `ADAMANT_ITERATIONS.md`) |

---

## Build, Prove, & Verify Locally

### Prerequisites
- Self-hosted BAIFAI VM runner (`BAIFAI_BIN`) + pinned [`toolchain/rebuilt.bf`](toolchain/rebuilt.bf)
- `clang` (AArch64 target assembler), `rust-lld`, `rust-objcopy`
- `elan` / Lean 4 (`leanprover/lean4:v4.37.1`)
- Python 3.12+ with `unicorn` (`2.1+`) and `OpenSSL 3.x` (`TLSv1.3`)

### Full Formal Proof + Disk Build + Unicorn ARM64 Emulation
```bash
make verify
```
This runs:
1. **`tools/build.py`**: Compiles all 19 `.bfc` modules (`121` functions) through `rebuilt.bf` (`build-total`), executes all `8` BAIFAI test suites, checks **136 Lean 4 machine-code equivalence theorems**, verifies `c_bytes == 0, rust_bytes == 0, go_bytes == 0`, and emits `BOOTAA64.EFI`.
2. **`tools/disk.py`**: Builds the deterministic 128 MiB GPT + FAT32 (`fsck_msdos`-checked) + SHA-256 Merkle CoW raw image (`target/adamant-os-arm64.raw`).
3. **`tools/check_emulation.py`**: Boots `BOOTAA64.EFI` inside Unicorn ARM64, enforces the 4-level `W^X` page tables via `mem_protect`, drives live OpenSSL 3.6.2 TLS 1.3 `:443` handshakes (including RFC 7301 ALPN `"http/1.1"` and strict `CERT_REQUIRED` CA chain verification) over simulated Nitro ENA, and verifies binary `/_acp`, 23-tool `/mcp` (including unauthenticated open `adamant_about`, `resources/read`, and `adamant_status` `instance_id` redaction), Factotum Ed25519 + NIST P-256 signing & `403` key isolation, `rfork` sub-agent capability attenuation & `O(1)` revocation, Venti `/dump/0/*` time-travel, guard-page worker fault isolation, IPv6 NDP/ICMPv6, firewall CIDR drops, NVMe reboot persistence, and PSCI `SYSTEM_RESET`.

---

## Start an Adamant Instance on AWS Graviton

> **Security notice.** Release `v1.0.1` and earlier let any delegated `cap_*` seal use the `/_adamant/*` REST routes without a rights check, including replacing the root token, and showed `instance_id` (the default root token) to delegated callers. Source builds from this revision enforce the seal on REST. With an older image, do not issue delegated seals.

> **Experimental on AWS.** Use a non-production AWS account or an isolated VPC, and terminate the instance when you finish. AWS resources created by these tools carry the tag `Stability=experimental`.

You only need **Python 3.10+** and the **AWS CLI v2** (`aws configure` with EC2 and EBS Direct `ebs:StartSnapshot` / `ebs:PutSnapshotBlock` / `ebs:CompleteSnapshot` permissions). You do **not** need Rust, Clang, or Lean 4 installed just to launch an instance: if `target/adamant/BOOTAA64.EFI` is not built locally, `deploy_ec2.py` downloads the verified [`v1.0.1` release](https://github.com/tommac/adamant/releases/tag/v1.0.1) and checks its SHA-256 (`4b30e17ef59300721c57155b0d4bd27366e9f59dde98673c62c9ac050c1cbe71`) and `0B C / 0B Rust` manifest before registering your AMI.

### Option A — One-Command CLI Launch (`t4g.nano`, ~60 seconds)
```bash
git clone https://github.com/tommac/adamant.git
cd adamant
python3 cloud/aws/deploy_ec2.py --region us-east-1 launch --instance-type t4g.nano
```
This uploads the 1 GiB sparse GPT+UEFI+Merkle image via AWS EBS Direct APIs, registers an ARM64 UEFI AMI in your account, creates the zero-SSH security group `adamant-os-sg` (**only TCP `:443`, TCP `:80`, and `ICMP`; port `:22` does not exist**), boots `t4g.nano` with `IMDSv2` required (`HttpTokens=required`), waits for Native TLS 1.3 `:443`, and prints your `https://<PUBLIC_IP>/mcp` endpoint and bootstrap token (`<INSTANCE_ID>`).

### Option B — AWS CloudFormation Stack (`cloudformation.yaml`)
Once you have registered an AMI (`python3 cloud/aws/deploy_ec2.py --region us-east-1 register-ami`), deploy reproducible stacks via [`cloud/aws/marketplace/cloudformation.yaml`](cloud/aws/marketplace/cloudformation.yaml):
```bash
aws cloudformation create-stack \
  --region us-east-1 \
  --stack-name my-adamant-os \
  --template-body file://cloud/aws/marketplace/cloudformation.yaml \
  --parameters \
    ParameterKey=AdamantAmiId,ParameterValue=ami-xxxxxxxxxxxxxxxxx \
    ParameterKey=InstanceType,ParameterValue=t4g.nano \
    ParameterKey=VpcId,ParameterValue=vpc-xxxxxxxxxxxxxxxxx \
    ParameterKey=SubnetId,ParameterValue=subnet-xxxxxxxxxxxxxxxxx
```

### Connect Any AI Agent & Optional Custom-Domain Let's Encrypt HTTPS
No SSH keys or bastion hosts exist. On first boot, the instance's root bootstrap credential is its hardware IMDSv2 `instance-id` (`i-...`):

```bash
# 1. Auto-discover machine capabilities & TLS 1.3 endpoints
python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> discover

# 2. Or add directly to Claude Code / any Streamable HTTP MCP agent
# (Use --domain + acme-issue below first for strict system-CA HTTPS without self-signed IP warnings)
claude mcp add --transport http adamant https://<YOUR_FQDN>/mcp \
  --header "Authorization: Bearer <INSTANCE_ID_OR_CAP_TOKEN>"

# 3. Point a DNS A record (<YOUR_FQDN> -> <PUBLIC_IP>) and issue a zero-key-export
# Let's Encrypt ECDSA-P256 certificate chain (Factotum signs CSR in-enclave; persisted to NVMe)
python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> --token <INSTANCE_ID> \
  acme-issue --domain <YOUR_FQDN>

# 4. Mint an attenuated Web-Deployer Sub-Agent Capability Seal (/web only, READ|WRITE|COMMIT)
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token <INSTANCE_ID> \
  factotum mint_cap --ns-mask 1 --rights 11

# 5. Deploy a website directory using ONLY the scoped sub-agent capability seal
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token cap_<META>_<MAC> \
  site-sync ./my-site

# 6. Deploy a built-in BAIFAI database handler at /api/inventory
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token <INSTANCE_ID> \
  kv-put db/inventory 500 --commit
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token <INSTANCE_ID> \
  service-deploy /api/inventory --op 7 --kv-key db/inventory --commit

# 7. Exchange a raw 64-byte binary ADMNTACP state-vector & SHA-256 Merkle root frame
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token <INSTANCE_ID> acp-state
```

---

## Relationship to Plan 9

Adamant is an independent project that adapts published ideas from Plan 9 from Bell Labs and 9front. It is not affiliated with or endorsed by the Plan 9 Foundation or the 9front project, contains none of their code, does not implement 9P, and is not a compatible implementation. Plan 9 is a registered trademark of the Plan 9 Foundation.

---

## License

MIT License — see [`LICENSE`](LICENSE).
