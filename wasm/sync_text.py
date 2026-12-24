#!/usr/bin/env python3
"""Generate text.bfc, tab.bfc and site.bfc from the ARM64 sources (`--check` only compares).

The protocol text (HTTP headers, JSON fragments, MCP catalogs) lives once, in
hal/arm64/services_http_mcp.S and auth.S. The factory website lives once, in
tools/default_fs.py. This script moves those bytes into BAIFAI literals; it
does not compile anything. Text that states a hardware fact about this
instance which is false in a browser is replaced through OVERRIDES and
SITE_OVERRIDES; the texts replaced that way are in tab.bfc, so that another
build (../parley) can bring its own. `--arm64-text` prints both modules without replacements, for
the byte-for-byte comparison with the ARM64 build.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.dont_write_bytecode = True
import default_fs  # noqa: E402

ASM = [ROOT / "hal/arm64/services_http_mcp.S", ROOT / "hal/arm64/auth.S"]
USERS = ("hal.bfc", "ledger.bfc", "json.bfc", "tools.bfc", "http.bfc", "ui.bfc")

# label -> list of (exact old text, new text); both in assembler escape form.
OVERRIDES: dict[str, list[tuple[str, str]]] = {
    "hdr_server": [("Bare-Metal ARM64 UEFI", "WebAssembly in a browser")],
    "st_p1": [
        ('\\"arch\\":\\"arm64\\",\\"boot\\":\\"uefi-bare-metal\\"',
         '\\"arch\\":\\"wasm32\\",\\"boot\\":\\"browser-js-loader\\"'),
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
                          "MMU, NVMe, TLS or serial console. The page that runs it has claimed it and holds the owner "
                          "token.\\n\\nProject Page:"),
    ],
    "mcp_pub_tools_res": [
        ("Open public live hardware telemetry (no auth token required). Inspect this bare-metal AWS Graviton "
         "node's ARMv8 4-level W^X MMU PTE count, SMP cores, Native TLS 1.3 handshake counter, 0B C / 0B Rust "
         "purity, and 256-bit SHA-256 NVMe Merkle root.",
         "Open public live telemetry (no auth token required) of this WebAssembly instance: generation, files, "
         "KV records, services, snapshots, audit chain and SHA-256 Merkle root. MMU, SMP and TLS fields read "
         "false or zero because a browser tab has none."),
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
    "/docs/index.html": [
        ("Experimental &bull; Specification &bull; BAIFAI policy checked with Lean 4", "Experimental &bull; Specification of the ARM64 system"),
    ],
}


def strings() -> dict[str, str]:
    out: dict[str, str] = {}
    label = None
    for line in "\n".join(p.read_text(encoding="utf-8") for p in ASM).splitlines():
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


def handler_text() -> bytes:
    """The form that computes every built-in service, exactly as services/runtime/app_vm.bfc has it."""
    src = (ROOT / "services/runtime/app_vm.bfc").read_text(encoding="utf-8")
    form = re.search(r"^fn app_exec_node .*?(?=\n(?:;|fn |\n))", src, re.S | re.M)
    if not form or form.group(0).count("(") != form.group(0).count(")"):
        raise SystemExit("app_exec_node not found in services/runtime/app_vm.bfc")
    return form.group(0).encode()


def text_module(override: bool = True, tab: bool | None = None) -> str:
    """The texts; with `tab` only those in OVERRIDES (what an instance says about itself), or only the others."""
    used = set()
    for name in USERS:
        p = HERE / name
        if p.exists():
            used |= set(re.findall(r"\(@t_([a-z0-9_]+)\)", p.read_text(encoding="utf-8")))
    have = strings()
    missing = sorted(used - set(have))
    if missing:
        raise SystemExit(f"labels not found in {[p.name for p in ASM]}: {missing}")
    lines = [
        "; Generated by wasm/sync_text.py from hal/arm64/services_http_mcp.S and auth.S. Do not edit.",
        "; Browser-specific wording is listed in OVERRIDES in that script.",
    ]
    for label, value in have.items():
        if label not in used or (tab is not None and tab != (label in OVERRIDES)):
            continue
        for old, new in OVERRIDES.get(label, []) if override else []:
            if value.count(old) != 1:
                raise SystemExit(f"override for {label} no longer matches: {old[:60]}")
            value = value.replace(old, new)
        lines.append(f'fn t_{label}()->Bytes:(@s "{value}")')
    stale = sorted(set(OVERRIDES) - used)
    if stale:
        raise SystemExit(f"overrides for unused labels: {stale}")
    if tab is not True:
        lines.append("; SHA-256 of the source text of the service handlers, app_exec_node (handler_text above).")
        lines.append(f'fn handler_src()->Bytes:b"{hashlib.sha256(handler_text()).hexdigest()}"')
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
    for name, body in (("text.bfc", text_module(tab=False)), ("tab.bfc", text_module(tab=True)), ("site.bfc", site_module())):
        p = HERE / name
        if check:
            if not p.exists() or p.read_text(encoding="utf-8") != body:
                raise SystemExit(f"{name} is out of date: run python3 wasm/sync_text.py")
        else:
            p.write_text(body, encoding="utf-8")
    print("text.bfc, tab.bfc and site.bfc " + ("match the ARM64 sources" if check else "written"))


if __name__ == "__main__":
    main()
