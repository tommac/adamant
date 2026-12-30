"""Build the deterministic factory volume (`ADMNTCOW`, format 2 of tools/cow_format.py, bank 0).

Contains the default Beacon web assets (`/index.html`, `/docs/index.html`, `/404.html`, `/assets/adamant.css`) or a
site directory, empty KV and service tables, and no instance state. It is linked into the image; a copy on disk
counts only while it is byte-identical to the linked one.
"""
from __future__ import annotations

import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cow_format  # noqa: E402
import site_files  # noqa: E402

COW_INODE_MAX = cow_format.INODE_MAX
COW_ARENA_CAP = cow_format.ARENA_CAP
COW_PATH_MAX = 124          # 2..124 bytes at run time: cow_inode_admit (fs/merkle_cow.bfc), validate_site_path (HAL)
HTTP_FILE_MAX = 0x3E0000    # hal/arm64/state.inc: largest file one response can carry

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
  <title>Adamant OS 1.2 &mdash; Beacon Web &amp; Server Runtime</title>
  <link rel="stylesheet" href="/assets/adamant.css">
</head>
<body>
  <main>
    <span class="badge">Experimental &bull; Adamant OS 1.2 &bull; BAIFAI policy, AArch64 assembly &bull; 0B C / 0B Rust &bull; Native TLS 1.3</span>
    <h1>Zero-Shell Bare-Metal Cloud OS</h1>
    <p class="lead">
      This instance runs directly on bare-metal ARM64 hardware without Linux, C, Rust, SSH, or a human shell.
      Public web pages and database-backed server functions are served by Beacon, while autonomous agents
      operate, observe, and self-heal the machine over TLS 1.3 capability channels.
    </p>
    <div class="grid">
      <section class="card">
        <h2>Zero-Shell Agent Portal</h2>
        <p>No PTY, no <code>sshd</code>, no command injection. Authorized agents transact via 64-byte binary <code>/_acp</code> frames or the 25-tool <code>/mcp</code> portal.</p>
      </section>
      <section class="card">
        <h2>Factotum &amp; Private Namespaces</h2>
        <p>Per-agent attenuated capability seals bind private <code>rfork</code> views across <code>/web</code>, <code>/kv</code>, <code>/dump</code>, <code>/factotum</code>, <code>/net</code>, <code>/srv</code>, <code>/plumb</code>, and <code>/sys</code>.</p>
      </section>
      <section class="card">
        <h2>SHA-256 Merkle State &amp; DB</h2>
        <p>Transactional Compare-And-Swap KV tuples, eight read-only <code>/dump</code> snapshots, and built-in server functions with an instruction limit.</p>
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
  <title>Adamant OS 1.2 &mdash; Agent &amp; Runtime Specification</title>
  <link rel="stylesheet" href="/assets/adamant.css">
</head>
<body>
  <main>
    <span class="badge">Experimental &bull; Specification &bull; BAIFAI policy checked with Lean 4</span>
    <h1>Operating an Adamant Instance</h1>
    <p class="lead">
      Point any authorized agent at <code>https://&lt;host&gt;/mcp</code> or binary <code>https://&lt;host&gt;/_acp</code>
      with its Factotum capability seal (<code>cap_...</code>) or the owner token that was set when the machine was claimed.
    </p>
    <pre>Synthetic Namespace Roots (rfork mask bits 0..7):
  bit 0 (  1) /web       Public CoW web assets served on :80 and TLS 1.3 :443
  bit 1 (  2) /kv        Transactional ACID Compare-And-Swap database tuples
  bit 2 (  4) /dump      Read-only snapshots, authenticated before use (/dump/0..7/*)
  bit 3 (  8) /factotum  Zero-key-exposure Ed25519 signing &amp; capability minting enclave
  bit 4 ( 16) /net       Dual-stack IPv4/IPv6 ENA &amp; token-bucket ingress firewall
  bit 5 ( 32) /srv       Built-in server functions, named by the SHA-256 of their code (/api/*)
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


def load_site_files(site_dir: Path | None = None, hidden: list[str] | None = None) -> dict[str, bytes]:
    """Files to publish. Hidden entries are skipped (and appended to `hidden` when a list is given)."""
    env_dir = site_dir or (Path(os.environ["ADAMANT_SITE_DIR"]) if os.environ.get("ADAMANT_SITE_DIR") else None)
    if not env_dir:
        return dict(DEFAULT_FILES)
    site = site_files.read_site(env_dir, max_files=COW_INODE_MAX, max_file_bytes=HTTP_FILE_MAX, max_total_bytes=COW_ARENA_CAP, max_path=COW_PATH_MAX)
    if hidden is not None:
        hidden.extend(site.hidden)
    return site.files


def build_factory_cow_bytes(site_dir: Path | None = None) -> bytes:
    files: dict[str, tuple[int, bytes, int]] = {}
    for path, content in load_site_files(site_dir).items():
        if not 2 <= len(path.encode("utf-8")) <= COW_PATH_MAX:
            raise ValueError(f"Site path {path!r} is {len(path.encode('utf-8'))} bytes, which does not fit a CoW inode ({COW_PATH_MAX})")
        if len(content) > HTTP_FILE_MAX:
            raise ValueError(f"Site file {path!r} is {len(content)} bytes, exceeding HTTP_FILE_MAX={HTTP_FILE_MAX}")
        files[path] = (MIME_BY_EXT.get(Path(path).suffix.lower(), 0), content, fnv64(content))
    return cow_format.build_portable(cow_format.Spec(files))


def emit_rodata_site_asm(out_asm: Path, site_dir: Path | None = None) -> dict[str, object]:
    hidden: list[str] = []
    site_files = load_site_files(site_dir, hidden)
    if hidden:
        print(f"default_fs: {len(hidden)} hidden site entries are not published: {', '.join(hidden[:8])}", file=sys.stderr)
    # A site is in the image as the volume that a new machine starts with. The default pages are in the program itself (bare/site.bfc).
    volume = build_factory_cow_bytes(site_dir)
    merkle_hex, blob = volume[0x80:0xA0].hex(), volume if site_dir else b""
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
        "factory_cow_bytes": len(volume),
        "default_files": len(site_files),
        "merkle_root_sha256": merkle_hex,
    }


if __name__ == "__main__":
    target = Path(__file__).resolve().parents[1] / "target/adamant/default_site.S"
    target.parent.mkdir(parents=True, exist_ok=True)
    print(emit_rodata_site_asm(target))
