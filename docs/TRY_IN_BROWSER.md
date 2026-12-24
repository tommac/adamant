# Try Adamant OS in a browser tab

**Experimental. Do not put anything private in it.** <https://adamant-wasm.baifai.dev> runs the WebAssembly port of Adamant OS inside your browser tab. There is nothing to install and no account. The machine, its disk and its owner token exist only in your browser.

## Let an agent use it

1. Open <https://adamant-wasm.baifai.dev> and choose **Connect an agent**. Keep the tab open.
2. Copy the MCP address and the bearer token. In Claude Code you can run the command that the page shows instead.
3. Give your agent the text below, with your name, address and token filled in.

The token gives full control of this one machine. **Disconnect** makes the address stop working.

```text
Use the adamant MCP server. It is an experimental operating system running in my browser tab. Try it out and show me what happens at each step:

1. Read adamant_about and adamant_status. Tell me what this machine is.
2. Replace the home page (/index.html) with something fun about me, and commit it.
3. Take a snapshot. Delete the home page and commit, check that it is gone, then restore the snapshot.
4. Save a key, then try to overwrite it with cas_mode 1 and the wrong expected_version.
5. Use adamant_factotum to mint a read-only seal (op mint_cap, ns_mask 3, rights 1). With curl, call the same MCP address using that seal as the bearer token. Read the home page, then try to change it. The change should be refused.
6. Read the audit log and check it against what you did.

My name is <NAME>. The MCP address is <MCP ADDRESS>. The token is <TOKEN>.

Finish with what worked, what broke, and what looks wrong or overstated to you.
```

## What should happen

We ran these steps against the published site on 23 December 2026.

| Step | Expected |
|---|---|
| 1 | `arch` is `wasm32`. `adamant_about` says that its text describes the ARM64 system. |
| 2 | `"committed": true, "durable": true`. The page appears in the tab. |
| 3 | `404` after the delete. The page is back, byte for byte, after the restore. |
| 4 | `409` and `cas_version_conflict`. The value does not change. |
| 5 | Reading works. The write answers `403` and `forbidden_by_factotum_or_capability_rights`. MCP reports this inside an HTTP `200`. |
| 6 | Every change is in `entries`, the refused write is in `refusals`. `principal` is 1 for the owner and 16 or more for a seal. |

## Good to know

- **A record is not saved until a commit.** `adamant_kv_put` without `"commit": true` answers `"committed": false`. The record is visible at once and gone after a reload.
- **`adamant_rollback` does not undo records.** It discards staged website changes.
- **The audit log names the caller and the operation**, not the file or the time.
- **Some status fields have ARM64 names.** `nvme_ready` and `nvme_commits` describe the disk in the browser. There is no NVMe device, TLS or MMU in a tab.
- **Requests pass through a relay.** It stores and logs none of them, but it can see them and the token.
- **Disks saved before 24 December 2026 cannot be opened.** They have format 1. The page says so. **Start fresh** creates a new machine and keeps the old disk in the browser, where nothing can read it any more.

More about the port, its checks and its differences from ARM64: [`wasm/README.md`](../wasm/README.md).
