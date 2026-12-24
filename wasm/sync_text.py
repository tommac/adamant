#!/usr/bin/env python3
"""Generate text.bfc and site.bfc from the ARM64 sources (`--check` only compares).

The protocol text (HTTP headers, JSON fragments, MCP catalogs) lives once, in
hal/arm64/services_http_mcp.S. The factory website lives once, in
tools/default_fs.py. This script moves those bytes into BAIFAI literals; it
does not compile anything. Text that states a hardware fact about this
instance which is false in a browser is replaced through OVERRIDES and
SITE_OVERRIDES. `--arm64-text` prints both modules without replacements, for
the byte-for-byte comparison with the ARM64 build.
"""
from __future__ import annotations

from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.dont_write_bytecode = True
import default_fs  # noqa: E402

ASM = ROOT / "hal/arm64/services_http_mcp.S"

# label -> list of (exact old text, new text); both in assembler escape form.
OVERRIDES: dict[str, list[tuple[str, str]]] = {
    "hdr_server": [("Bare-Metal ARM64 UEFI", "WebAssembly in a browser")],
    "st_p1": [
        ('\\"arch\\":\\"arm64\\",\\"boot\\":\\"uefi-bare-metal\\"',
         '\\"arch\\":\\"wasm32\\",\\"boot\\":\\"browser-js-loader\\",\\"storage\\":\\"browser\\"'),
        ('\\"gen2_rox_verified\\":true,\\"tls13_port\\":443,\\"http_port\\":80',
         '\\"gen2_rox_verified\\":false,\\"tls13_port\\":null,\\"http_port\\":null'),
    ],
    "disc_json": [
        ('\\"tls13\\":{\\"port\\":443,\\"cipher\\":\\"TLS_CHACHA20_POLY1305_SHA256\\",\\"kex\\":\\"X25519\\",'
         '\\"sig\\":\\"ECDSA-P256-SHA256\\",\\"alpn\\":[\\"http/1.1\\"]}',
         '\\"platform\\":\\"wasm32 in a browser tab\\",\\"tls13\\":null'),
    ],
    "disc_llms": [
        ("Project Page:", "This instance runs as WebAssembly in a browser tab. It has no network listener, "
                          "MMU, NVMe or TLS hardware.\\n\\nProject Page:"),
    ],
    "mcp_pub_tools_res": [
        ("Open public live hardware telemetry (no auth token required). Inspect this bare-metal AWS Graviton "
         "node's ARMv8 4-level W^X MMU PTE count, SMP cores, Native TLS 1.3 handshake counter, 0B C / 0B Rust "
         "purity, and 256-bit SHA-256 NVMe Merkle root.",
         "Open public live telemetry (no auth token required) of this WebAssembly instance: generation, files, "
         "KV records, services, snapshots, audit chain and SHA-256 Merkle root. MMU, SMP and TLS fields read "
         "false or zero because a browser tab has none."),
    ],
    "mcp_tools_res": [
        ("Discard uncommitted staged changes and revert to the live committed Merkle root.",
         "Discard staged file, service and settings changes. Records written with adamant_kv_put are live at once "
         "and are not undone."),
        ("Create an O(1) SHA-256 Merkle Copy-on-Write snapshot (persisted to RAM and NVMe).",
         "Copy the whole live volume into the lowest free slot (0..7) and store it in this browser. Staged changes are "
         "not in the snapshot, but they are committed with it."),
        ("a record in the ACID Key-Value store.", "a record in the Key-Value store. The write is live at once; without "
         "commit it is lost when the page reloads."),
        ("Deploy a proof-carrying pure-BAIFAI dynamic microservice at /api/<name> backed by KV state.",
         "Bind one of seven built-in handlers (handler_op 1..7) to /api/<name>, optionally with a KV record as state. "
         "No code is uploaded, and proven_total is your own statement: nothing checks a proof."),
        ("Retrieve tamper-evident hash-chained security audit ledger entries.",
         "Read the audit log: changes and refusals with status, caller, target and time. Reads that succeed are not "
         "logged. The 64-bit hash chain shows gaps and accidents but is not cryptographic. unsaved_entries counts the "
         "newest entries that a page reload would lose; a commit stores them."),
        ("Zero-key-exposure cryptographic enclave: read", "Key service that never returns a private key: read"),
    ],
    "about_overview": [
        ('{\\"topic\\":\\"overview\\",',
         '{\\"topic\\":\\"overview\\",\\"this_instance\\":\\"WebAssembly port in a browser tab; '
         'the text below describes the ARM64 system\\",'),
        ("for live bare-metal Graviton hardware telemetry", "for live telemetry from this instance"),
    ],
}


# path -> same, applied to the factory website.
SITE_OVERRIDES: dict[str, list[tuple[str, str]]] = {
    "/index.html": [
        ("&bull; Native TLS 1.3</span>", "&bull; WebAssembly port</span>"),
        ("<h1>Zero-Shell Bare-Metal Cloud OS</h1>", "<h1>Zero-Shell Cloud OS, in a Browser Tab</h1>"),
        ("This instance runs directly on bare-metal ARM64 hardware without Linux, C, Rust, SSH, or a human shell.",
         "This instance runs as WebAssembly inside your browser. The kernel policy code is the same BAIFAI source\n"
         "      that the ARM64 build uses. The network, NVMe, MMU and TLS drivers of that build are not part of this port."),
        ("operate, observe, and self-heal the machine over TLS 1.3 capability channels.",
         "operate and observe the machine through capability-checked MCP and ACP requests."),
    ],
}


def strings() -> dict[str, str]:
    out: dict[str, str] = {}
    label = None
    for line in ASM.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^str_([a-z0-9_]+):\s*(.*)$", line)
        if m:
            label, line = m.group(1), m.group(2)
            out[label] = ""
        elif re.match(r"^\S", line):
            label = None
        m = re.match(r'^\s*\.(asciz|ascii)\s+"(.*)"\s*$', line)
        if m and label:
            out[label] += m.group(2)
    return out


def lit(raw: bytes) -> str:
    s = raw.decode("utf-8").replace("\\", "\\\\").replace('"', '\\"')
    return s.replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t")


def text_module(override: bool = True) -> str:
    used = set()
    for name in ("hal.bfc", "http.bfc", "ui.bfc"):
        p = HERE / name
        if p.exists():
            used |= set(re.findall(r"\(@t_([a-z0-9_]+)\)", p.read_text(encoding="utf-8")))
    have = strings()
    missing = sorted(used - set(have))
    if missing:
        raise SystemExit(f"labels not found in {ASM.name}: {missing}")
    lines = [
        "; Generated by wasm/sync_text.py from hal/arm64/services_http_mcp.S. Do not edit.",
        "; Browser-specific wording is listed in OVERRIDES in that script.",
    ]
    for label, value in have.items():
        if label not in used:
            continue
        for old, new in OVERRIDES.get(label, []) if override else []:
            if value.count(old) != 1:
                raise SystemExit(f"override for {label} no longer matches: {old[:60]}")
            value = value.replace(old, new)
        lines.append(f'fn t_{label}()->Bytes:(@s "{value}")')
    stale = sorted(set(OVERRIDES) - used)
    if stale:
        raise SystemExit(f"overrides for unused labels: {stale}")
    return "\n".join(lines) + "\n"


def site_module(override: bool = True) -> str:
    lines = ["; Generated by wasm/sync_text.py from tools/default_fs.py. Do not edit."]
    rows = []
    for i, (path, content) in enumerate(sorted(default_fs.DEFAULT_FILES.items())):
        for old, new in SITE_OVERRIDES.get(path, []) if override else []:
            if content.count(old.encode()) != 1:
                raise SystemExit(f"site override for {path} no longer matches: {old[:60]}")
            content = content.replace(old.encode(), new.encode())
        lines.append(f'fn site_{i}()->Bytes:(@s "{lit(content)}")')
        rows.append(f'(@s "{lit(path.encode())}") (@site_{i})')
    lines.append("; Alternating path, content; sorted by path.")
    lines.append("fn site_files()->[Bytes]:(list Bytes " + " ".join(rows) + ")")
    lines.append("; Console stylesheet, from wasm/console.css.")
    lines.append(f'fn ui_css()->Bytes:(@s "{lit((HERE / "console.css").read_bytes())}")')
    return "\n".join(lines) + "\n"


def main() -> None:
    check = "--check" in sys.argv[1:]
    if "--arm64-text" in sys.argv[1:]:
        # Unmodified wording, used only to compare responses with the ARM64 build.
        sys.stdout.write(text_module(override=False) + site_module(override=False))
        return
    for name, body in (("text.bfc", text_module()), ("site.bfc", site_module())):
        p = HERE / name
        if check:
            if not p.exists() or p.read_text(encoding="utf-8") != body:
                raise SystemExit(f"{name} is out of date: run python3 wasm/sync_text.py")
        else:
            p.write_text(body, encoding="utf-8")
    print("text.bfc and site.bfc " + ("match the ARM64 sources" if check else "written"))


if __name__ == "__main__":
    main()
