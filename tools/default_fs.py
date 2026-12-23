"""Synthesize the deterministic factory 256-bit SHA-256 Merkle Copy-on-Write volume (`ADMNTCOW`).

Contains default Beacon web assets (`/index.html`, `/docs/index.html`, `/404.html`, `/assets/adamant.css`),
empty ACID KV & proof-carrying `/srv` tables, and a verified 256-bit SHA-256 Merkle root at `+0x80..0x9F`.
"""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import struct

COW_MAGIC = b"ADMNTCOW"
COW_HDR_BYTES = 0x0100
COW_INODE_OFF = 0x0100
COW_INODE_MAX = 128
COW_INODE_STRIDE = 192
COW_KV_OFF = 0x6100
COW_SVC_OFF = 0xA100
COW_AUDIT_OFF = 0xB100
COW_TLS_OFF = 0xD100
COW_DATA_OFF = 0xF100
COW_META_SPAN = 0xF000
COW_ARENA_CAP = 0x5E0000

MIME_BY_EXT = {
    ".html": 1,
    ".css": 2,
    ".js": 3,
    ".mjs": 3,
    ".json": 4,
    ".svg": 5,
    ".png": 6,
    ".ico": 7,
    ".woff2": 8,
    ".txt": 9,
    ".bfc": 9,
    ".pdf": 10,
    ".zip": 11,
    ".xml": 12,
    ".webp": 13,
    ".wasm": 14,
    ".jpg": 15,
    ".jpeg": 15,
}


def fnv64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


DEFAULT_FILES: dict[str, bytes] = {
    "/assets/adamant.css": b""":root {
  color-scheme: dark;
  --bg: #07090e;
  --panel: #0f141f;
  --border: #1f2a3d;
  --fg: #e6edf7;
  --muted: #8ea0bc;
  --accent: #38bdf8;
  --ok: #34d399;
}
* { box-sizing: border-box; }
body {
  margin: 0;
  font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
  background: radial-gradient(circle at 20% 0%, #111b2e 0%, var(--bg) 55%);
  color: var(--fg);
  line-height: 1.6;
}
main { max-width: 960px; margin: 0 auto; padding: 3.5rem 1.5rem; }
.badge {
  display: inline-block;
  padding: 0.25rem 0.75rem;
  border-radius: 999px;
  border: 1px solid var(--border);
  background: var(--panel);
  color: var(--ok);
  font-size: 0.82rem;
  letter-spacing: 0.04em;
  text-transform: uppercase;
}
h1 { font-size: 2.6rem; margin: 0.9rem 0 0.6rem; letter-spacing: -0.02em; }
p.lead { color: var(--muted); font-size: 1.15rem; max-width: 760px; }
.grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(270px, 1fr));
  gap: 1rem;
  margin-top: 2rem;
}
.card {
  background: var(--panel);
  border: 1px solid var(--border);
  border-radius: 12px;
  padding: 1.25rem;
}
.card h2 { font-size: 1.05rem; margin: 0 0 0.5rem; color: var(--accent); }
.card p { margin: 0; color: var(--muted); font-size: 0.94rem; }
pre {
  background: #05070b;
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 1rem;
  overflow-x: auto;
  color: #cbd5e1;
  font-size: 0.86rem;
}
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
""",
    "/index.html": """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Adamant OS 1.0 &mdash; Beacon Web &amp; Server Runtime</title>
  <link rel="stylesheet" href="/assets/adamant.css">
</head>
<body>
  <main>
    <span class="badge">Experimental &bull; Adamant OS 1.0 &bull; 100% Pure BAIFAI &bull; 0B C / 0B Rust &bull; Native TLS 1.3</span>
    <h1>Zero-Shell Bare-Metal Cloud OS</h1>
    <p class="lead">
      This instance runs directly on bare-metal ARM64 hardware without Linux, C, Rust, SSH, or a human shell.
      Public web pages and database-backed server functions are served by Beacon, while autonomous agents
      operate, observe, and self-heal the machine over TLS 1.3 capability channels.
    </p>
    <div class="grid">
      <section class="card">
        <h2>Zero-Shell Agent Portal</h2>
        <p>No PTY, no <code>sshd</code>, no command injection. Authorized agents transact via 64-byte binary <code>/_acp</code> frames or the 21-tool <code>/mcp</code> portal.</p>
      </section>
      <section class="card">
        <h2>Factotum &amp; Private Namespaces</h2>
        <p>Per-agent attenuated capability seals bind private <code>rfork</code> views across <code>/web</code>, <code>/kv</code>, <code>/dump</code>, <code>/factotum</code>, <code>/net</code>, <code>/srv</code>, <code>/plumb</code>, and <code>/sys</code>.</p>
      </section>
      <section class="card">
        <h2>SHA-256 Merkle State &amp; DB</h2>
        <p>Transactional Compare-And-Swap KV tuples, <code>O(1)</code> Venti <code>/dump</code> time-travel snapshots, and totality-proven <code>.bf</code> server functions.</p>
      </section>
    </div>
    <p style="margin-top:2rem;color:#8ea0bc;">
      Machine discovery: <a href="/.well-known/adamant.json">/.well-known/adamant.json</a> &bull;
      Agent spec: <a href="/llms.txt">/llms.txt</a> &bull;
      Telemetry: <a href="/metrics">/metrics</a> &bull;
      Architecture: <a href="/docs/">/docs/</a>
    </p>
  </main>
</body>
</html>
""".encode("utf-8"),
    "/docs/index.html": """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Adamant OS 1.0 &mdash; Agent &amp; Runtime Specification</title>
  <link rel="stylesheet" href="/assets/adamant.css">
</head>
<body>
  <main>
    <span class="badge">Experimental &bull; Specification &bull; Lean-4 Audited AArch64</span>
    <h1>Operating an Adamant Instance</h1>
    <p class="lead">
      Point any authorized agent at <code>https://&lt;host&gt;/mcp</code> or binary <code>https://&lt;host&gt;/_acp</code>
      with its Factotum capability seal (<code>cap_&lt;meta&gt;_&lt;mac&gt;</code>) or hardware bootstrap identity.
    </p>
    <pre>Synthetic Namespace Roots (rfork mask bits 0..7):
  bit 0 (  1) /web       Public CoW web assets served on :80 and TLS 1.3 :443
  bit 1 (  2) /kv        Transactional ACID Compare-And-Swap database tuples
  bit 2 (  4) /dump      Immutable SHA-256 content-addressed time-travel snapshots (/dump/0..7/*)
  bit 3 (  8) /factotum  Zero-key-exposure Ed25519 signing &amp; capability minting enclave
  bit 4 ( 16) /net       Dual-stack IPv4/IPv6 ENA &amp; token-bucket ingress firewall
  bit 5 ( 32) /srv       Proof-carrying .bf server functions (/api/* &amp; rcpu capsules)
  bit 6 ( 64) /plumb     Typed inter-service event router
  bit 7 (128) /sys       4-level W^X MMU telemetry, hash-chained audit ring, PSCI power</pre>
    <p><a href="/">&larr; Return to root</a></p>
  </main>
</body>
</html>
""".encode("utf-8"),
    "/404.html": """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <title>404 &mdash; Beacon on Adamant OS</title>
  <link rel="stylesheet" href="/assets/adamant.css">
</head>
<body>
  <main>
    <span class="badge">HTTP 404</span>
    <h1>Resource Not Found</h1>
    <p class="lead">The requested path is not present in the active SHA-256 Merkle Copy-on-Write volume.</p>
    <p><a href="/">&larr; Return to root</a></p>
  </main>
</body>
</html>
""".encode("utf-8"),
}


def load_site_files(site_dir: Path | None = None) -> dict[str, bytes]:
    env_dir = site_dir or (Path(os.environ["ADAMANT_SITE_DIR"]) if os.environ.get("ADAMANT_SITE_DIR") else None)
    if not env_dir:
        return dict(DEFAULT_FILES)
    root = env_dir.resolve()
    files: dict[str, bytes] = {}
    for p in sorted(root.rglob("*")):
        if p.is_file():
            rel = "/" + p.relative_to(root).as_posix()
            files[rel] = p.read_bytes()
    if len(files) > COW_INODE_MAX:
        raise ValueError(f"Site has {len(files)} files, exceeding COW_INODE_MAX={COW_INODE_MAX}")
    return files


def build_factory_cow_bytes(site_dir: Path | None = None) -> bytes:
    site_files = load_site_files(site_dir)
    arena = bytearray()
    inodes = bytearray(COW_INODE_MAX * COW_INODE_STRIDE)

    for idx, (path, content) in enumerate(sorted(site_files.items())):
        path_b = path.encode("utf-8")
        ext = Path(path).suffix.lower()
        mime_id = MIME_BY_EXT.get(ext, 0)
        data_off = len(arena)
        data_len = len(content)
        etag = fnv64(content)

        padded = (data_len + 7) & ~7
        arena.extend(content)
        arena.extend(b"\x00" * (padded - data_len))

        off = idx * COW_INODE_STRIDE
        struct.pack_into(
            "<IIIIQII",
            inodes,
            off,
            1,          # active
            mime_id,    # mime_id
            data_off,   # data_off
            data_len,   # data_len
            etag,       # etag_fnv64
            len(path_b),
            0,
        )
        inodes[off + 0x20 : off + 0x20 + len(path_b)] = path_b

    inode_count = len(site_files)
    arena_bytes = len(arena)
    assert (arena_bytes & 7) == 0
    if arena_bytes > COW_ARENA_CAP:
        raise ValueError(f"Site arena {arena_bytes} exceeds COW_ARENA_CAP={COW_ARENA_CAP}")

    # Pack cow_root_pack(gen=1, counts=(inode_count | (csp_strict=1 << 24)), snap_mask=0, commit_phase=3):
    #   [0:15]   gen15 = 1
    #   [15:16]  valid = 1 (commit_phase == 3)
    #   [16:24]  inode_count
    #   [24:32]  kv_count = 0
    #   [32:40]  snap_mask = 0
    #   [40:41]  csp_strict = 1
    meta_word = 1 | (1 << 15) | (inode_count << 16) | (1 << 40)

    total_unaligned = COW_DATA_OFF + arena_bytes
    total_aligned = (total_unaligned + 4095) & ~4095
    vol = bytearray(total_aligned)

    vol[COW_INODE_OFF : COW_INODE_OFF + len(inodes)] = inodes
    vol[COW_DATA_OFF : COW_DATA_OFF + arena_bytes] = arena

    hashed_span = COW_META_SPAN + arena_bytes
    merkle_root = hashlib.sha256(vol[COW_INODE_OFF : COW_INODE_OFF + hashed_span]).digest()

    vol[0x00:0x08] = COW_MAGIC
    struct.pack_into("<QQ", vol, 0x08, meta_word, arena_bytes)
    # Default Slot A v1 healthy + signed (0x00300001) at +0x68
    struct.pack_into("<Q", vol, 0x68, 0x00300001)
    vol[0x80:0xA0] = merkle_root
    return bytes(vol)


def emit_rodata_site_asm(out_asm: Path, site_dir: Path | None = None) -> dict[str, object]:
    site_files = load_site_files(site_dir)
    blob = build_factory_cow_bytes(site_dir)
    merkle_hex = blob[0x80:0xA0].hex()
    lines = [
        '.section .rodata.site,"a"',
        ".balign 16",
        ".global default_cow_begin, default_cow_end",
        "default_cow_begin:",
    ]
    for i in range(0, len(blob), 16):
        chunk = blob[i : i + 16]
        hexes = ", ".join(f"0x{b:02x}" for b in chunk)
        lines.append(f"    .byte {hexes}")
    lines.append("default_cow_end:")
    out_asm.write_text("\n".join(lines) + "\n")
    return {
        "factory_cow_bytes": len(blob),
        "default_files": len(site_files),
        "merkle_root_sha256": merkle_hex,
    }


if __name__ == "__main__":
    target = Path(__file__).resolve().parents[1] / "target/adamant/default_site.S"
    target.parent.mkdir(parents=True, exist_ok=True)
    print(emit_rodata_site_asm(target))
