# Adamant OS 1.0 (Experimental) — TL;DR

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

**Repository:** [https://github.com/tommac/adamant](https://github.com/tommac/adamant) · **Project Page:** [https://baifai.dev/adamant/](https://baifai.dev/adamant/) · **Live Graviton Node:** [https://adamant.baifai.dev/](https://adamant.baifai.dev/)

**Adamant OS** is a bare-metal ARM64 cloud operating system and Native TLS 1.3 web/database/agent server (**Beacon**) built *by AI, for AI* in BAIFAI plus a larger body of handwritten AArch64 assembly (**`0` bytes C, `0` bytes Rust, `0` bytes Go, `0` bytes Linux**).

## How It Works in 30 Seconds

1. **No Human Shell, No SSH (`:22` Does Not Exist):** Interactive shells (`bash`), PTYs, and `sshd` exist only for human keyboards. Adamant OS boots straight from ARM64 UEFI (`\EFI\BOOT\BOOTAA64.EFI`) into verified BAIFAI machine code on **AWS EC2 Graviton** (`t4g.nano` and up). Humans use the websites, APIs, and databases hosted on the server; authorized AI agents exclusively configure, monitor, and self-heal the OS over **Native TLS 1.3 (`:443`)**.
2. **Two Machine-Native Control Planes (`ACP` + `MCP`):**
   - **`POST /_acp` (Binary Agent Capsule Protocol):** Zero-ASCII 64-byte `ADMNTACP` binary frames exchanging raw 64-bit BAIFAI registers, opcodes, and 256-bit SHA-256 Merkle storage roots in one round-trip.
   - **`POST /mcp` (23-Tool Namespace Portal + Open Public Docs MCP):** Standard Streamable HTTP MCP (`/.well-known/adamant.json`, `/llms.txt`). Anyone can connect **with zero token** (`claude mcp add --transport http adamant https://adamant.baifai.dev/mcp`) to query `adamant_about`, sanitized live `adamant_status`, and 5 `adamant://*` MCP resources; authorized agents unlock 21 operator tools across `/web`, `/kv`, `/dump`, `/factotum`, `/net`, `/srv`, `/plumb`, and `/sys`.
3. **Policy Core Verified to ARM64 Machine Code:** All `121` BAIFAI functions across `19` `.bfc` modules compile with the self-hosted BAIFAI compiler (`toolchain/rebuilt.bf`), pass the Zero-Crash Totality Gate (`baifai build-total`, `9,879` AArch64 words), and pass **`136` Lean 4 (`v4.37.1`) machine-code equivalence theorems** (`proof/Arm64.lean`).

## Built-In Features (v1.0.0)

- **Native TLS 1.3 (`:443`) & HTTP/1.1 (`:80`) Beacon Web Server:** X25519 + **NIST P-256 (`ecdsa_secp256r1_sha256`, `0x0403`)** & Ed25519 + `TLS_CHACHA20_POLY1305_SHA256`, RFC 7301 ALPN `"http/1.1"`, **zero-key-export Let's Encrypt ACME v2 provisioning (`adamantctl.py acme-issue`)** trusted out of the box by iPhone/iOS `SecTrust`, Safari, Chrome, Firefox, and every MCP client, plus HSTS, CSP, `ETag` `304`, and NVMe-persisted X.509v3 certificate chains.
- **Plan 9-Inspired `factotum` Enclave & Per-Agent `rfork` Capability Seals:** No API returns a private key (`export_private_key` -> `403`; Factotum signs CSRs via `sign_p256`). The P-256 key is stored unencrypted in the NVMe volume, so protect the disk and its snapshots. Mint scoped sub-agent seals (`cap_<meta>_<mac>`) restricted to specific namespace bits (e.g. a web-publishing agent sees `/web`, while `/kv` and `/sys` return `404`), with `O(1)` epoch revocation.
- **256-Bit SHA-256 Merkle Copy-on-Write FS + Venti `/dump` Time-Travel:** Power-fail-atomic dual A/B NVMe rings with readback SHA-256 Merkle verification and 8 immutable (`405`) Venti snapshots browsable live at `/dump/<0..7>/*` across reboots.
- **Key-Value Database & Built-In Server Handlers:** Optimistic Compare-And-Swap (`409 Conflict`), prefix scans, Plumber port routing, `rcpu` isolated capsule evaluation, and `/api/*` endpoints backed by seven built-in handlers. Deployment requires the caller's `proven_total` flag (`422` otherwise); the server does not check a proof.
- **Hardware 4-Level ARMv8 `W^X` MMU & Bare-Metal Cloud Drivers:** `8,229` verified PTEs (`Gen2` `RO+X`, `Gen1` and stack/worker guard pages unmapped, `SCTLR_EL1.WXN = 1`, `VBAR_EL1` worker fault isolation), dual-stack IPv4/IPv6 polling AWS Nitro **ENA** + **IMDSv2**, polling **EBS NVMe**, token-bucket SYN/CIDR firewall, Prometheus `/metrics`, and `2.65 s`–`3.18 s` **ARM PSCI** (`HVC #0`) hardware reboot.

## Boot Your Own AWS Graviton Instance

```sh
# One command: verifies signed BOOTAA64.EFI release, registers 1 GiB ARM64 UEFI AMI & boots t4g.nano
git clone https://github.com/tommac/adamant.git && cd adamant
python3 cloud/aws/deploy_ec2.py --region us-east-1 launch --instance-type t4g.nano

# Optional: attach your domain and issue a zero-key-export Let's Encrypt P-256 certificate
python3 tools/adamantctl.py --endpoint https://<PUBLIC_IP> --token <INSTANCE_ID> \
  acme-issue --domain <YOUR_FQDN>

# Optional: full local formal proof + 9-stage Unicorn W^X emulation build
make verify
```

Or launch an existing shared/public Adamant OS AMI in 1 click with [`cloud/aws/marketplace/cloudformation.yaml`](cloud/aws/marketplace/cloudformation.yaml).
