# Adamant OS 1.2 (Experimental)

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

**Zero-Shell AI-Native Bare-Metal Cloud Operating System & Beacon TLS 1.3 Server**  
*BAIFAI from the first instruction to the last tool, except TLS and its cryptography, which are AArch64 assembly &bull; `0` Bytes C &bull; `0` Bytes Rust &bull; `0` Bytes Go &bull; `0` Bytes Linux*

**[Published in certXiv (`certxiv:2612.00177v3`)](https://certxiv.org/abs/certxiv:2612.00177v3)** &bull; **[Zenodo Archive (`10.5281/zenodo.25667676`)](https://doi.org/10.5281/zenodo.25667676)** &bull; **[Project Page (`baifai.dev/adamant`)](https://baifai.dev/adamant/)** &bull; **[Live Graviton Node (`adamant.baifai.dev`)](https://adamant.baifai.dev/)** &bull; **[v1.2.0 Release](https://github.com/tommac/adamant/releases/tag/v1.2.0)** &bull; **[TL;DR (`TLDR.md`)](TLDR.md)** &bull; **[Architecture](docs/ARCHITECTURE.md)** &bull; **[Security & Proofs](docs/SECURITY.md)** &bull; **[AI Agent Protocol (`ACP` & `MCP`)](docs/AI_AGENT_PROTOCOL.md)** &bull; **[AWS CloudFormation](cloud/aws/marketplace/cloudformation.yaml)**

---

## Development

The [engineering plan](PLAN.md) sets the direction. The [evolution process](docs/EVOLUTION.md) and [open needs](evolution/ledger.json) govern proposed changes. Experimental milestones are separate from released capabilities.

## Overview

**Adamant** is a clean-slate 64-bit ARMv8-A bare-metal operating system built for autonomous agent operation rather than human terminal login.

There is **no shell (`/bin/sh`), no pseudo-terminal (`PTY`), no `POSIX` userland, and no `SSH` daemon (`TCP :22`)**. Public human workloads—websites, single-page applications, and transactional database-backed server functions—are served directly from bare-metal hardware by **Beacon** over **Native RFC 8446 TLS 1.3 (`:443`)** and **HTTP (`:80`)**, while authorized AI agents exclusively deploy, observe, and self-heal the machine over capability-sealed TLS 1.3 channels.

This file describes the source in this tree. Release `v1.0.1` and earlier behave differently in most of the points about credentials, storage and services; see the [security notice](#start-an-adamant-instance-on-aws-graviton).

The <!--n functions-->229<!--/n--> policy and decision functions, all proven total, are compiled by the self-hosted **BAIFAI** compiler (`toolchain/rebuilt.bf`, `--cross-check`) and covered by **<!--n theorems_total-->281<!--/n--> Lean 4 (`v4.37.1`) theorems**: <!--n theorems_machine_code-->244<!--/n--> say that the machine code of each function computes what its source says, <!--n theorems_policy-->20<!--/n--> state properties of <!--n policy_functions-->17<!--/n--> policy functions, and <!--n theorems_bridge-->17<!--/n--> connect the two. They are about 10% of the source tokens. Storage, credentials, tasks, services, HTTP, JSON and MCP are one BAIFAI program ([`bare/`](bare/README.md)), which BAIFAI's own native compiler makes and which runs without rights at EL0. Boot, page tables, exceptions, drivers and TCP/IP are BAIFAI at EL1 ([`metal/`](metal/README.md)). TLS record and handshake code and multi-round cryptography are handwritten AArch64 assembly in `hal/arm64/`. The machine code of these three is tested but **not** formally verified (see the primary technical white paper **[Published in certXiv (`certxiv:2612.00177v1`)](https://certxiv.org/abs/certxiv:2612.00177v1)** and [`paper/adamant_whitepaper.pdf`](paper/adamant_whitepaper.pdf)).

<!--coverage-->
Of the 1,069,716 executable bytes in the image, 79,628 (7.4%) are BAIFAI functions whose machine code Lean has checked against their source. Another 832,768 bytes are the program that runs without rights at EL0: storage, credentials, tasks, services, HTTP and MCP, written in BAIFAI and compiled by BAIFAI's native compiler. Its machine code is tested, not proven. It calls 82 of the checked functions instead of having copies of its own. 138,144 bytes are the supervisor's: start-up, page tables, exceptions, the drivers for disk and network card, ARP, IP and TCP, the clock, and what runs the program and the jobs, written in BAIFAI too and compiled by the same compiler; they are tested, not proven. The last 19,176 bytes are handwritten assembly: TLS and its cryptography. They are tested, not proven. All of these together can reach 211 of the 229 functions. A theorem about a function says nothing about the code that calls it. The build writes these numbers to `proof/build_record.json`; `tools/release_gate.py` recomputes them.
<!--/coverage-->

### Try It in a Browser Tab

**<https://adamant-wasm.baifai.dev>** runs the WebAssembly port inside your own tab, with nothing to install. You can edit its website, take snapshots and let an AI agent operate it over MCP. [`docs/TRY_IN_BROWSER.md`](docs/TRY_IN_BROWSER.md) has a tested prompt and what to expect; [`wasm/README.md`](wasm/README.md) describes the port. The paper *Equal Is Not Correct: Shared Defects in a Browser Port of an Experimental Operating System* reports what comparing it with ARM64 found and missed: **[Published in certXiv (`certxiv:2612.00182v1`)](https://certxiv.org/abs/certxiv:2612.00182v1)**.

### Adamant Without a Web Server: Parley

Websites are for people. For a machine that only AI uses, [`parley/`](parley/README.md) is the whole front door: an MCP server over standard input and output, written in BAIFAI, with the same kernel policy, files, key-value store, snapshots, seals and audit log. It has no port and no page. It runs as a program on Macs with Apple silicon and is experimental: tested, not proven. On the bare-metal image, MCP is still served by Beacon at `POST /mcp`.

### Try the Open Public Adamant MCP Right Now (Zero Auth Token Needed)

[![Adamant OS MCP connector](https://glama.ai/mcp/connectors/dev.baifai/adamant/badges/score.svg)](https://glama.ai/mcp/connectors/dev.baifai/adamant)

Anyone can point an MCP client directly at the live bare-metal AWS Graviton instance at **`https://adamant.baifai.dev/mcp`** with **no API key or token**:

```bash
claude mcp add --transport http adamant https://adamant.baifai.dev/mcp
```

Unauthenticated callers receive a clean 2-tool public knowledge and telemetry surface—**`adamant_about`** (`topic`: `overview`, `changes`, `rights`, `aws`, `architecture`, `security`, `protocols`), **`adamant_status`** (version, storage state and generation, and the numbers of files, records, services and audit entries, without `instance_id`), and 5 MCP resources (`adamant://overview`, `adamant://aws-quickstart`, `adamant://architecture`, `adamant://security-proofs`, `adamant://protocols`)—while all 23 OS mutation and private namespace tools remain locked behind Factotum `Bearer` capability seals.

You can also inspect the live tool definitions, uptime, and quality score on **[Glama MCP Connectors (`dev.baifai/adamant`)](https://glama.ai/mcp/connectors/dev.baifai/adamant)**, verify the signed record in the **[Official MCP Registry (`dev.baifai/adamant`)](https://registry.modelcontextprotocol.io/v0.1/servers/dev.baifai%2Fadamant/versions/1.0.1)**, or test the server online in the **[Glama MCP Inspector](https://glama.ai/mcp/inspector)**.

---

## Core Architecture

```mermaid
flowchart LR
    Agent["Authorized AI Agent<br/>(Anywhere)"]
    Browser["Web & API Clients<br/>(Browsers / Microservices)"]

    subgraph Adamant["Adamant OS 1.2 (ARM64 UEFI Bare-Metal — 0B C / 0B Rust)"]
        FW["ENA Dual-Stack IPv4/IPv6<br/>+ Token-Bucket Firewall"]
        TLS["Native TLS 1.3 (:443)<br/>X25519 + ECDSA-P256 + ChaCha20-Poly1305"]
        FAC["/factotum Enclave<br/>P-256 ACME Signing & Scoped cap_* Seals"]
        ACP["Binary /_acp (64B ADMNTACP)<br/>& 31-Tool /mcp Portal"]
        NS["Synthetic Namespace Tree (rfork Masks)<br/>/web  /kv  /dump  /factotum  /net  /srv  /plumb  /sys"]
        COW["Authenticated CoW NVMe Volume (HMAC-SHA-256)<br/>Files + CAS KV DB + 8x Venti Snapshots"]
        VM["Built-In Server Handlers (/api/*)<br/>at EL0, 4-Level ARMv8 W^X MMU"]
    end

    Agent == "TLS 1.3 (:443) + Bearer cap_*" ==> FW
    Browser -- "HTTPS (:443) / HTTP (:80)" --> FW
    FW --> TLS --> FAC --> ACP --> NS
    NS --> COW
    NS --> VM
```

### Key Capabilities

- **Zero-Shell Agent Control (`ACP` + `MCP` over Native TLS 1.3 `:443`)**:
  - **Binary Agent Capsule Protocol (`POST /_acp`)**: Zero-ASCII 64-byte fixed-width `ADMNTACP` binary frames exchanging raw 64-bit executive registers, SHA-256 volume digests, ACID Compare-And-Swap KV tuples, Ed25519 attestations, and runs of built-in handlers in a single round-trip.
  - **31-Tool Namespace MCP Portal (`POST /mcp`)**: Standard Streamable HTTP Model Context Protocol (`2025-03-26`) auto-discovered via `/.well-known/adamant.json` and `/llms.txt` (including open unauthenticated `adamant_about`, sanitized `adamant_status`, and 5 `adamant://*` MCP resources, plus 22 Factotum-sealed operator tools).
- **Plan 9-Inspired Private Namespaces, Factotum Enclave, & Zero-Key-Export Let's Encrypt**:
  - **Monotonic `rfork` Capability Seals**: an agent with `ADMIN` on `/factotum` mints narrower seals (`cap_<32 hex>_<32 hex>`) that limit the visible namespaces (`/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, `/sys`), the rights and the lifetime. A tree outside a seal answers exactly like a path that does not exist (**`404`**), and `tools/list` shows only the tools the seal can use. A seal can be limited to one path of `/web` or `/kv`, such as `/kv/orders/`; the path is signed with it. An argument that a tool does not know is refused, never dropped. The tag is HMAC-SHA-256 cut to 128 bits. Where the disk keeps the tasks, its key comes from the root key and a seal outlives a restart as its task does; elsewhere the key is new at every start. One authorization table decides for MCP, `/_acp`, the `/_adamant/*` REST routes, the `commit` flag, namespace walks, RCPU, the Plumber and services.
  - **Drafts, one set per agent**: what an agent changes in `/web` is its own draft. `adamant_commit` publishes the caller's drafts, all or none, and answers `409` when somebody else changed one of these files meanwhile. `adamant_search` finds a passage and `adamant_edit_file` changes it, without sending the file. See [`docs/AI_AGENT_PROTOCOL.md`](docs/AI_AGENT_PROTOCOL.md#drafts).
  - **TLS only**: port 80 serves the public site, ACME challenges, discovery and `adamant_about`. Every other control request there, and every request with an `Authorization` header, is refused before the credential is read.
  - **Keys and Let's Encrypt (`ECDSA P-256`)**: keys come from the firmware's `EFI_RNG_PROTOCOL` and the CPU's `RNDR`. Without either the machine refuses to boot; no clock counts as entropy. Each TLS handshake has its own X25519 key. The TLS key signs handshakes and PKCS#10 requests for itself (`op="sign_p256"`), and nothing else. A separate Ed25519 key signs attestations (`op="sign"`) with a fixed prefix. No interface returns a private key (`403`). On disk the P-256 key and the credential verifier are in one block sealed with ChaCha20-Poly1305 under a key from a firmware variable. Files, key-value data and snapshots are **not** encrypted, so use EBS encryption and restrict snapshot access. `adamantctl.py acme-issue --domain <fqdn>` completes Let's Encrypt HTTP-01 validation and installs the chain (`adamant_tls_cert`), which has to be for this machine's key. It connects with the new certificate as a visitor would before it commits it, and takes it back if that fails.
  - **`O(1)` Epoch Revocation**: `adamant_factotum(op="revoke_all")`, for the owner only, moves a 64-bit epoch and ends every seal at once (`401`).
- **Authenticated Copy-on-Write Storage, Venti `/dump`, & Key-Value Database**:
  - Two volume areas (`Ring A` / `Ring B`), each with an HMAC-SHA-256 over its superblock, which holds the SHA-256 of the volume (called `merkle_root` in the API; it is one linear hash, not a tree). A commit writes, flushes, reads back and only then reports success. A changed volume, an older one than the last committed, or one of another machine is refused: the machine then runs on its factory content, accepts no credential and stores nothing.
  - Without firmware variables or a disk, commits stay in memory. Every commit answer says so (`"durable": false`), and so does the public status.
  - Key-Value database supporting optimistic **Compare-And-Swap (`409 Conflict`)** and prefix range scans (`adamant_kv_scan`).
  - **8 Venti Snapshots**: Live historical time-travel reads via `/dump/<0..7>/web/*` and `/dump/<0..7>/kv/*` (`405` write-immutable) plus instant atomic rollback (`adamant_snapshot_restore`).
- **Built-In Server Functions & Hardware 4-Level `W^X` MMU**:
  - Server and database functions mounted at `/api/<service>` (or evaluated via `adamant_rcpu_eval`, named after 9front's `rcpu`) select one of seven built-in handlers, or a BAIFAI module that the machine itself has checked and accepted. A deployment names the handler's code by SHA-256 (`module_sha256`), and the kernel compares it with the running code at deployment and before every run. It accepts no uploaded code and no caller's statement about a proof (`400`). A service is private unless deployed with `public`, which needs `ADMIN`.
  - Handlers are functions of the program at EL0, which reaches its own memory and the calls of the kernel and nothing else. A request that takes too much time or memory is stopped, its change is undone, and the next one is answered. A self-test at boot has to show that nine ways out of EL0 are closed. Otherwise the program does not run and requests get `500`.
  - 4-level ARMv8 page tables whose descriptors are chosen by `bf_mmu_pte_attr` and checked by `bf_mmu_wx_valid`: active `Gen2` BAIFAI code is mapped **Read-Only + Executable (`RO+X`)**, bootstrap `Gen1` and guard pages are **unmapped**, and `SCTLR_EL1.WXN = 1`. If the tables cannot be completed or switched on, the boot stops.
- **Cloud-Native Bare-Metal Hardware Support**:
  - Native UEFI PE32+ (`\EFI\BOOT\BOOTAA64.EFI`) with ACPI `SPCR`/`FACP`/`MADT` discovery, polling AWS Nitro **ENA** (`IPv4` + `IPv6` `ICMPv6`/`NDP`, `DHCPv4`, `IMDSv2`), polling **NVMe**, Prometheus `/metrics`, and **ARM PSCI 1.0** (`HVC #0` / `SMC #0`) hardware reboot (median `3.24 s` in nine trials with an earlier image) and shutdown.

---

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`kernel/`](kernel/) | Pure BAIFAI executive, 4-level `W^X` MMU policy, the authorization table, capability words, Plan 9-inspired `rfork`/`factotum`/`venti`/`plumber` policies, quota scheduler, supervisor, and boot AArch64 self-reassembler (`emitter.bfc`) |
| [`crypto/`](crypto/) | Pure BAIFAI SHA-256, ChaCha20-Poly1305, `GF(2^255-19)` / X25519 / Ed25519 helpers, and RFC 8446 TLS 1.3 state guards |
| [`fs/`](fs/) & [`db/`](db/) | Pure BAIFAI volume admission, choice of the ring, 8-slot snapshots, and CAS KV rules |
| [`net/`](net/) & [`services/`](services/) | Pure BAIFAI TCP/IPv4/IPv6/ARP/DHCP/IMDSv2 classifiers, token-bucket firewall, Beacon v2 router, built-in handler VM, and 31-tool MCP/ACP control plane |
| [`hal/arm64/`](hal/arm64/) | RFC 8446 TLS 1.3 and its cryptography in assembly, the layout of the image and the numbers of its memory (`state.inc`) |
| [`metal/`](metal/) | The supervisor at EL1 in BAIFAI: start from UEFI, page tables, exceptions, PSCI, NVMe and ENA drivers, TCP/IP, and what runs the program and the jobs |
| [`bare/`](bare/README.md) & [`wasm/`](wasm/README.md) | The program: storage, credentials, tasks, orders, branches, services, HTTP and MCP in BAIFAI. `wasm/` has what the image, the browser build and Parley share, `bare/` what only the image needs |
| [`parley/`](parley/) | MCP server without a web server, in BAIFAI, with its tests; shares the storage and tool modules of [`wasm/`](wasm/) |
| [`proof/`](proof/) | Independent AArch64 machine-code decoder (`validate.py`) and Lean 4 (`v4.37.1`) equivalence theorem generator (`prove.py`, `Arm64.lean`) |
| [`tools/`](tools/) | Self-hosted build pipeline (`build.py`), `fsck_msdos`-verified GPT and FAT32 image builder (`disk.py`), ARM64 emulation + live OpenSSL TLS 1.3 test harness (`check_emulation.py`), and zero-dependency Agent SDK (`adamantctl.py`) |
| [`cloud/aws/`](cloud/aws/) | AWS EBS Direct 1 GiB sparse AMI builder, launch, claim and live qualification on EC2 Graviton (`deploy_ec2.py`; `live_qualification_v1.2.1.json`, `live_qualification_v1.2.0.json` and `live_qualification_v1.1.0.json` are the records of these versions, `live_qualification.json` that of an earlier image), and AWS Marketplace CloudFormation & Catalog kit |
| [`docs/`](docs/) | [`ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`SECURITY.md`](docs/SECURITY.md), [`REVIEW_STATUS.md`](docs/REVIEW_STATUS.md), [`AI_AGENT_PROTOCOL.md`](docs/AI_AGENT_PROTOCOL.md), the design note [`NAMES_AND_CREDENTIALS.md`](docs/NAMES_AND_CREDENTIALS.md), the goal [`AGENT_OS_GOAL.md`](docs/AGENT_OS_GOAL.md) and its [design](docs/AGENT_OS_DESIGN.md) |
| [`evolution/`](evolution/) | Unsigned BAIFAI language evolution proposals (`feedback.json`, `ADAMANT_ITERATIONS.md`) |

---

## Build, Prove, & Verify Locally

### Prerequisites
- Self-hosted BAIFAI VM runner (`BAIFAI_BIN`) + pinned [`toolchain/rebuilt.bf`](toolchain/rebuilt.bf)
- `clang` (AArch64 target assembler), `rust-lld`, `rust-objcopy`
- `elan` / Lean 4 (`leanprover/lean4:v4.37.1`)
- Python 3.12+ with `unicorn` (`2.1+`) and an OpenSSL with TLS 1.3

### Build, Proof Checks, Disk Image and Emulation
```bash
make verify
```
This runs:
1. **`tools/build.py`**: Chooses the host tools by the digests in `toolchain/lock.json`, compiles the <!--n modules-->20<!--/n--> `.bfc` modules (<!--n functions-->229<!--/n--> functions) through `rebuilt.bf` (`build-total`), checks the proof evidence from its bytes, runs the <!--n tests-->79<!--/n--> BAIFAI tests twice, checks <!--n theorems_total-->281<!--/n--> Lean 4 theorems and their axioms, records how many bytes are proven, and writes `BOOTAA64.EFI`. With `--skip-lean` or `--unpinned-tools` it writes `BOOTAA64.DEV.EFI` instead, which no release step accepts.
2. **`tools/disk.py`**: Builds the deterministic 256 MiB raw image with GPT, FAT32 (`fsck_msdos`-checked) and the system volume with its SHA-256 digest (`target/adamant-os-arm64.raw`).
3. **`tools/check_emulation.py`**: Boots `BOOTAA64.EFI` in a simulated machine, enforces the 4-level `W^X` page tables via `mem_protect`, drives live OpenSSL TLS 1.3 `:443` handshakes (including RFC 7301 ALPN `"http/1.1"` and strict `CERT_REQUIRED` CA chain verification) over simulated Nitro ENA, and verifies binary `/_acp`, 25-tool `/mcp` (including unauthenticated open `adamant_about`, `resources/read`, and `adamant_status` `instance_id` redaction), Factotum Ed25519 + NIST P-256 signing & `403` key isolation, `rfork` sub-agent capability attenuation & `O(1)` revocation, Venti `/dump/0/*` time-travel, guard-page worker fault isolation, IPv6 NDP/ICMPv6, firewall CIDR drops, NVMe reboot persistence, and PSCI `SYSTEM_RESET`.
4. **`tests/security/run.py`**: the adversarial suite, every test on a machine of its own. This suite and the one in step 3 run on Unicorn and, on an Apple silicon Mac, also on a real EL1 virtual CPU. A test that cannot run on one of them is listed as skipped, not as passed.
5. **`tools/release_gate.py`**: recomputes from the files what the build recorded (sources, tools, certificates, machine code, Lean proofs, coverage, disk image) and requires a passing report of both suites for exactly this `BOOTAA64.EFI`.
6. **`tools/check_reproducible.py`**, the unit tests in `tests/`, **`proof/check_committed.py --require-build`**, **`cloud/aws/marketplace/verify_ami.py`** and **`verify_adamant_paper.py`**: two builds in different directories have to give the same bytes, the committed Lean proofs have to be those of this image, and the paper has to be that of the release it describes, 1.2.0, whose checks pass on the commit it was written for.

---

## Start an Adamant Instance on AWS Graviton

> **Security notice.** **Stop every machine that runs release `v1.0.0`.** It tells anyone who asks its EC2 instance id, and that id is its root token unless you replaced it. Treat its token, its data and its TLS key as disclosed. Both old releases call themselves 1.0.0: `GET /_adamant/health` shows an instance id on `v1.0.0` and `redacted` on `v1.0.1`.
>
> Do not expose release `v1.0.1` either. It also takes the instance id as root token, accepts credentials over plain HTTP, keeps the TLS private key readable on the disk, trusts whatever volume it finds there, and its REST routes let any seal replace the root token. This source fixes these points and the others of a security review (see [`docs/SECURITY.md`](docs/SECURITY.md)). It has been tested in emulation and on AWS, on `t4g.nano` ([record](cloud/aws/live_qualification_v1.2.0.json)). No other instance type was tried.
>
> **Upgrading.** Volumes of `v1.0.1` and earlier are not read. Export your files and key-value data first. Their TLS key was on the disk in clear, so issue a new certificate and revoke the old one.
>
> **Before you rely on an instance type**, start one test instance: the image refuses to boot where neither the firmware nor the CPU offers random numbers. Graviton2 (`t4g`) has no `RNDR` and depends on the firmware, which offered them on the `t4g.nano` of our test.

> **Experimental on AWS.** Use a non-production AWS account or an isolated VPC, and terminate the instance when you finish. AWS resources created by these tools carry the tag `Stability=experimental`.

You need **Python 3.10+**, the `openssl` program and the **AWS CLI v2** with permission for `ec2:*` and for EBS Direct (`ebs:StartSnapshot`, `ebs:PutSnapshotBlock`, `ebs:CompleteSnapshot`, `ebs:ListSnapshotBlocks`, `ebs:GetSnapshotBlock`).

`deploy_ec2.py` uses one of two images and never decides between them by itself:

- **The pinned release.** Its SHA-256 is written in `deploy_ec2.py`, not fetched. It applies to a downloaded file and to one already in `target/adamant` alike. The release pinned today is [`v1.2.1`](https://github.com/tommac/adamant/releases/tag/v1.2.1) (`360ecd44e0f28a41eb00236b26c4cefe99e615ec75c31142e9f55821dbbc4a04`), which has run on AWS ([record](cloud/aws/live_qualification_v1.2.1.json)). `register-ami` refuses `v1.0.1` and earlier: they take the instance id as root token and cannot be claimed as described below.
- **An image you built**, with `--allow-local-build`. It has to pass `tools/release_gate.py`, which recomputes the evidence and runs both test suites again. For an image built with `ADAMANT_SITE_DIR`, `tools/check_baifai_site_emulation.py` takes the place of `tools/check_emulation.py`.

A development build (`--skip-lean`, `--unpinned-tools`) is refused in both cases.

### Option A: launch from the command line
```bash
git clone https://github.com/tommac/adamant.git
cd adamant
python3 cloud/aws/deploy_ec2.py --region us-east-1 launch \
  --admin-cidr <YOUR_ADDRESS>/32 --vpc-id vpc-xxxxxxxxxxxxxxxxx --subnet-id subnet-xxxxxxxxxxxxxxxxx
```
This uses the pinned release. For an image you built, run `make verify` first (see above) and add `--allow-local-build` after `launch`.

The command does the following, in this order:

1. It uploads the 1 GiB sparse image through EBS Direct, reads every block back, and registers an ARM64 UEFI AMI. Snapshot and AMI carry the SHA-256 of `BOOTAA64.EFI` and of the volume as tags. Before any later use the tags are compared again.
2. It starts the instance with `IMDSv2` required, in a security group that admits only `--admin-cidr` to TCP `:443`, TCP `:80` and ICMP echo. There is no default network, and `0.0.0.0/0` is refused. An existing group is reused only if every rule in it is one of these. Port `:22` does not exist.
3. It reads the serial console, on which the machine names its TLS key and a one-time token, connects to that key only, and replaces the token by an owner token of yours. The owner token goes to a file with mode 0600 and is not printed.

To serve pages to everybody, add `--public-web`. Ports 80 and 443 are then opened to the world after the machine has an owner, not before. If the claim fails, the instance is terminated.

### Option B: AWS CloudFormation (`cloudformation.yaml`)
After `deploy_ec2.py register-ami`, use [`cloud/aws/marketplace/cloudformation.yaml`](cloud/aws/marketplace/cloudformation.yaml):
```bash
aws cloudformation create-stack \
  --region us-east-1 \
  --stack-name my-adamant-os \
  --template-body file://cloud/aws/marketplace/cloudformation.yaml \
  --parameters \
    ParameterKey=AdamantAmiId,ParameterValue=ami-xxxxxxxxxxxxxxxxx \
    ParameterKey=InstanceType,ParameterValue=t4g.nano \
    ParameterKey=VpcId,ParameterValue=vpc-xxxxxxxxxxxxxxxxx \
    ParameterKey=SubnetId,ParameterValue=subnet-xxxxxxxxxxxxxxxxx \
    ParameterKey=AgentControlCidr,ParameterValue=<YOUR_ADDRESS>/32
```
Then claim the machine. The stack output `ClaimCommand` holds this command with your values:
```bash
aws ec2 get-console-output --region us-east-1 --instance-id <INSTANCE_ID> --latest --output json |
  python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> claim --console -
```
Only then set the stack parameter `PublicWeb` to `yes`, if everybody should reach the pages.

### Connect AI agents and issue a public certificate
There are no SSH keys and no bastion host. The instance id is not a credential. `claim` stores the owner token in `~/.config/adamant/tokens/<PUBLIC_IP>_443` and the machine's key in `~/.config/adamant/pins.json`; `adamantctl` checks that key before it sends anything. Tokens are read from a file or from `ADAMANT_TOKEN`, never from the command line.

```bash
OWNER=~/.config/adamant/tokens/<PUBLIC_IP>_443

# 1. Status, as the owner
python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> --token-file "$OWNER" status

# 2. Point a DNS A record (<YOUR_FQDN> -> <PUBLIC_IP>) and issue a Let's Encrypt ECDSA P-256 certificate.
#    The machine signs the request; its key never leaves it through an API. The CA has to reach port 80 (--public-web).
python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> --token-file "$OWNER" acme-issue --domain <YOUR_FQDN>

# 3. Give each agent a capability seal of its own, not the owner token: here /web only, READ|WRITE|COMMIT
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token-file "$OWNER" factotum mint_cap --ns-mask 1 --rights 11
#    or one part of a tree: factotum mint_cap --path /kv/orders/ --rights 11

# 4. Publish a website directory with that seal (in a file with mode 0600)
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token-file ./web-seal site-sync ./my-site

# 5. Bind a built-in database handler to /api/inventory
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token-file "$OWNER" kv-put db/inventory 500 --commit
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token-file "$OWNER" \
  service-deploy /api/inventory --op 7 --kv-key db/inventory --kv-read --kv-write --commit

# 6. Exchange a binary ADMNTACP frame
python3 tools/adamantctl.py --endpoint https://<YOUR_FQDN> --token-file "$OWNER" acp-state
```

An MCP client such as Claude Code takes the seal from its environment. In `.mcp.json`:
```json
{"mcpServers": {"adamant": {"type": "http", "url": "https://<YOUR_FQDN>/mcp",
  "headers": {"Authorization": "Bearer ${ADAMANT_AGENT_SEAL}"}}}}
```

---

## Relationship to Plan 9

The design note [Names and Credentials in Adamant](docs/NAMES_AND_CREDENTIALS.md) shows with examples what came from Plan 9, how it works here and where it falls short of the original.

Adamant is an independent project that adapts published ideas from Plan 9 from Bell Labs and 9front. It is not affiliated with or endorsed by the Plan 9 Foundation or the 9front project, contains none of their code, does not implement 9P, and is not a compatible implementation. Plan 9 is a registered trademark of the Plan 9 Foundation.

---

## License

MIT License — see [`LICENSE`](LICENSE).
