# Adamant OS 1.2 (Experimental) — TL;DR

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

**Repository:** [https://github.com/tommac/adamant](https://github.com/tommac/adamant) · **Project Page:** [https://baifai.dev/adamant/](https://baifai.dev/adamant/) · **Live Graviton Node:** [https://adamant.baifai.dev/](https://adamant.baifai.dev/)

**Adamant OS** is a bare-metal ARM64 cloud operating system and Native TLS 1.3 web/database/agent server (**Beacon**) built *by AI, for AI* in BAIFAI, with handwritten AArch64 assembly for TLS and its cryptography only (**`0` bytes C, `0` bytes Rust, `0` bytes Go, `0` bytes Linux**).

## How It Works in 30 Seconds

1. **No Human Shell, No SSH (`:22` Does Not Exist):** Interactive shells (`bash`), PTYs, and `sshd` exist only for human keyboards. Adamant OS boots straight from ARM64 UEFI (`\EFI\BOOT\BOOTAA64.EFI`) into native machine code on **AWS EC2 Graviton** (`t4g.nano` and up). Humans use the websites, APIs, and databases hosted on the server; authorized AI agents exclusively configure, monitor, and self-heal the OS over **Native TLS 1.3 (`:443`)**.
2. **Two Machine-Native Control Planes (`ACP` + `MCP`):**
   - **`POST /_acp` (Binary Agent Capsule Protocol):** Zero-ASCII 64-byte `ADMNTACP` binary frames exchanging raw 64-bit BAIFAI registers, opcodes, and the SHA-256 digest of the volume in one round-trip.
   - **`POST /mcp` (31-Tool Namespace Portal + Open Public Docs MCP):** Standard Streamable HTTP MCP (`/.well-known/adamant.json`, `/llms.txt`). Anyone can connect **with zero token** (`claude mcp add --transport http adamant https://adamant.baifai.dev/mcp`) to query `adamant_about`, sanitized live `adamant_status`, and 5 `adamant://*` MCP resources; authorized agents unlock 23 operator tools across `/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, and `/sys`.
3. **Policy Core Verified to ARM64 Machine Code:** All <!--n functions-->229<!--/n--> BAIFAI functions across <!--n modules-->20<!--/n--> `.bfc` modules compile with the self-hosted BAIFAI compiler (`toolchain/rebuilt.bf`) and pass the totality gate (`baifai build-total`, <!--n words-->19,907<!--/n--> AArch64 words). Lean 4 (`v4.37.1`) checks <!--n theorems_machine_code-->244<!--/n--> machine-code theorems about them (`proof/Arm64.lean`). That is <!--n proven_percent-->7.5%<!--/n--> of the executable bytes. Storage, credentials, tasks, HTTP and MCP are a BAIFAI program at EL0, and the supervisor under it, from boot to TCP/IP, is BAIFAI too; BAIFAI's native compiler makes both. That machine code and the handwritten assembly of TLS and its cryptography are tested, not proven.

## Built-In Features

This describes the source in this tree. Release `v1.0.1` and earlier are weaker in most of these points and should not be exposed; see the security notice in the [README](README.md#start-an-adamant-instance-on-aws-graviton).

- **Native TLS 1.3 (`:443`) & HTTP/1.1 (`:80`) Beacon Web Server:** X25519 with a new key per handshake + **NIST P-256 (`ecdsa_secp256r1_sha256`, `0x0403`)** + `TLS_CHACHA20_POLY1305_SHA256`, RFC 7301 ALPN `"http/1.1"`, **zero-key-export Let's Encrypt ACME v2 provisioning (`adamantctl.py acme-issue`)** trusted out of the box by iPhone/iOS `SecTrust`, Safari, Chrome, Firefox, and every MCP client, plus HSTS, CSP, `ETag` `304`, and NVMe-persisted X.509v3 certificate chains.
- **Plan 9-Inspired `factotum` & Per-Agent `rfork` Capability Seals:** No interface returns a private key (`403`); the TLS key signs handshakes and certificate requests for itself (`sign_p256`), nothing else. On disk it is sealed under a key from a firmware variable. Files and key-value data are not encrypted, so protect the disk and its snapshots. Mint seals (`cap_*`, HMAC-SHA-256 cut to 128 bits) restricted to namespaces, rights and a lifetime (e.g. a web-publishing agent sees `/web`, while `/kv` and `/sys` return `404`) or to one path such as `/kv/orders/`, with `O(1)` revocation. Control requests work over TLS only.
- **Drafts per Agent:** several agents can change the site at the same time. Each has its own drafts, a commit publishes only the caller's, and a change that its author has not seen is never overwritten (`409`).
- **Authenticated Copy-on-Write Storage + Venti `/dump` Time-Travel:** Two NVMe areas with HMAC-SHA-256, flush and readback before a commit is reported, and refusal of changed, replayed or foreign volumes. 8 immutable (`405`) snapshots browsable live at `/dump/<0..7>/*` across reboots.
- **Key-Value Database & Built-In Server Handlers:** Optimistic Compare-And-Swap (`409 Conflict`), prefix scans, Plumber port routing, `rcpu` evaluation, and `/api/*` endpoints backed by seven built-in handlers that run at EL0 with limits on time and memory. A deployment names the handler's code by SHA-256; services are private unless deployed as public.
- **Hardware 4-Level ARMv8 `W^X` MMU & Bare-Metal Cloud Drivers:** page tables checked entry by entry (`Gen2` `RO+X`, `Gen1` and stack/worker guard pages unmapped, `SCTLR_EL1.WXN = 1`), dual-stack IPv4/IPv6 polling AWS Nitro **ENA** + **IMDSv2**, polling **EBS NVMe**, token-bucket SYN/CIDR firewall, Prometheus `/metrics`, and **ARM PSCI** (`HVC #0`) hardware reboot (median `3.24 s` in nine trials with an earlier image).

## Boot Your Own AWS Graviton Instance

```sh
git clone https://github.com/tommac/adamant.git && cd adamant

# Registers the pinned release as an AMI, starts a t4g.nano that only your network can reach, and makes you its owner
# (for an image you built with `make verify`, add --allow-local-build after launch)
python3 cloud/aws/deploy_ec2.py --region us-east-1 launch \
  --admin-cidr <YOUR_ADDRESS>/32 --vpc-id <VPC_ID> --subnet-id <SUBNET_ID>

# Optional: a Let's Encrypt P-256 certificate for your domain (launch with --public-web, so that the CA reaches port 80)
python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> \
  --token-file ~/.config/adamant/tokens/<PUBLIC_IP>_443 acme-issue --domain <YOUR_FQDN>
```

The machine names its TLS key and a one-time token on its serial console. `launch` checks that key and replaces the token by an owner token in a private file. The instance id is not a credential.

Or start an AMI you registered with [`cloud/aws/marketplace/cloudformation.yaml`](cloud/aws/marketplace/cloudformation.yaml), then run the command in its output `ClaimCommand`.
