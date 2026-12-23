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

Once connected, call `adamant_about` (for example with `{"topic": "overview"}` or `{"topic": "aws"}`) or `adamant_status` (live Graviton `W^X` MMU PTEs, SMP cores, TLS 1.3 handshakes, and the SHA-256 digest of the volume).

## 3. Optional: Operating Your Own AWS Graviton Instance

If the user has launched and claimed their own Adamant OS instance (`python3 cloud/aws/deploy_ec2.py launch`, see the README), connect to its `/mcp` endpoint with a capability seal made for you: `adamantctl.py factotum mint_cap --ns-mask <NAMESPACES> --rights <RIGHTS>`. The seal opens the tools its rights allow. Send it as `Authorization: Bearer ${ADAMANT_AGENT_SEAL}` with the value in the environment, not in the command line or in a file under version control. Do not ask for the owner token. The instance id is not a credential.
