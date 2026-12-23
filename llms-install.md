# Installing Adamant OS MCP (`dev.baifai/adamant`)

> **Experimental.** Adamant OS is research software. Do not use it for production workloads or sensitive data. Interfaces and on-disk formats may change without notice.

Adamant OS provides a live, publicly accessible **Streamable HTTP** remote MCP endpoint running directly on bare-metal ARM64 BAIFAI on AWS Graviton (`0` bytes C, `0` bytes Rust).

No local runtime, npm package, Docker container, or API key is required to connect to the open public knowledge and telemetry layer.

## 1. Add the Remote Streamable HTTP Server (No API Key Needed)

Use the Streamable HTTP endpoint `https://adamant.baifai.dev/mcp`:

```json
{
  "mcpServers": {
    "adamant": {
      "type": "streamableHttp",
      "url": "https://adamant.baifai.dev/mcp"
    }
  }
}
```

Or for clients using `"url"` directly (`cline_mcp_settings.json` / `mcp.json`):

```json
{
  "mcpServers": {
    "adamant": {
      "url": "https://adamant.baifai.dev/mcp"
    }
  }
}
```

Or with Claude Code:

```bash
claude mcp add --transport http adamant https://adamant.baifai.dev/mcp
```

## 2. Verify Setup

Once connected, call `adamant_about` (for example with `{"topic": "overview"}` or `{"topic": "aws"}`) or `adamant_status` (live Graviton `W^X` MMU PTEs, SMP cores, TLS 1.3 handshakes, and SHA-256 NVMe Merkle root).

## 3. Optional: Operating Your Own AWS Graviton Instance

If the user has launched their own Adamant OS instance (`python3 cloud/aws/deploy_ec2.py --region us-east-1 launch --instance-type t4g.nano`), add an `Authorization: Bearer <cap_token_or_instance_id>` header pointing to their instance's `/mcp` endpoint to unlock all 23 OS control tools.
