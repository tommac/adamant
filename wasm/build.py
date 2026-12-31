#!/usr/bin/env python3
"""Build Adamant OS for WebAssembly with the BAIFAI toolchain.

  1. tab.bfc and site.bfc must match their sources (sync_text.py --check).
  2. gate.py proves that no call reaches a privileged action without the kernel's
     decision; the build stops if one can.
  3. The pinned guest compiler, written in BAIFAI, compiles the kernel modules
     and the wasm HAL; its output is cross-checked by the native host.
  4. native/wasm/wasm_aot.bfc from the BAIFAI repository, also guest-compiled,
     emits the WebAssembly module. No C, Rust, LLVM or Emscripten is involved.
  5. loader.html and the module are joined into one page.

Python only moves files and checks results here.
"""
from __future__ import annotations

import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BAIFAI = Path(os.environ.get("BAIFAI_ROOT", ROOT.parent / "baifai"))
OUT = ROOT / "target/wasm"
COMPILE_STEPS = 5_000_000_000    # as in tools/build.py: an interpreted compiler needs more than the 500 million that BAIFAI allows by default
# Left out: modules for hardware a browser tab does not have (boot-time self-reassembler, scheduler,
# network, DNS). Of net/firewall only the check of a rule before it is stored is used.
KERNEL = """kernel/core kernel/capabilities kernel/tasks kernel/nodes kernel/supervisor kernel/plan9_ns fs/merkle_cow fs/snapshots
db/kv_store crypto/sha2 crypto/x25519_ed25519 crypto/chacha20_poly1305 crypto/tls13 net/firewall
services/beacon/server services/runtime/app_vm services/mcp/control_plane""".split()
HAL = "lib crypto x509 text tab site authority hal ledger journal json tools lineage orders papers branches code states handoff calls act nodes mail http ui".split()


def run(cmd: list, **kw) -> str:
    """Run a command with all the stack that the system allows: BAIFAI's bootstrap compiler calls itself once for each level of a program, and
    with the usual 8 MiB it stopped on this one. A shell raises the limit, because Python can't on macOS."""
    r = subprocess.run(["/bin/sh", "-c", 'ulimit -s hard 2>/dev/null; exec "$0" "$@"', *map(str, cmd)], text=True, capture_output=True, **kw)
    if r.returncode:
        raise SystemExit(f"failed: {' '.join(map(str, cmd))}\n{(r.stdout + r.stderr)[-3000:]}")
    return r.stdout


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def which_program(text: bytes) -> str:
    """The function by which a program knows its own sources: receipts of adopted branches name them."""
    return f'; Which program this is\nfn program_sha()->S:"{hashlib.sha256(text).hexdigest()}"\n'


def compile_module(name: str, sources: list[Path], out: Path, unsupported_ok: bool = False) -> dict:
    """Guest-compile `sources` into out/name.bf and lower that to out/name.wasm."""
    guest = ROOT / "toolchain/rebuilt.bf"
    pinned = json.loads((ROOT / "toolchain/lock.json").read_text())["baifai_guest_compiler"]["sha256"]
    if sha(guest) != pinned:
        raise SystemExit("toolchain/rebuilt.bf does not match toolchain/lock.json")
    host = os.environ.get("BAIFAI_BIN", BAIFAI / "target/release/baifai")
    out.mkdir(parents=True, exist_ok=True)
    bfc, bf, wasm = (out / f"{name}.{e}" for e in ("bfc", "bf", "wasm"))
    text = "!bf2 adamant_wasm\n" + "\n".join(p.read_text(encoding="utf-8") for p in sources)
    bfc.write_text(f"{text}\n{which_program(text.encode())}", encoding="utf-8")
    rep = json.loads(run([host, "--json", "self-build", "--compiler", guest, "--cross-check", "--max-steps", COMPILE_STEPS, bfc, bf]))
    if not (rep.get("success") and rep.get("cross_checked")) or rep.get("partial"):
        raise SystemExit(f"guest build of {name} failed its cross-check: {json.dumps(rep)[:2000]}")
    cmd = [sys.executable, "-B", BAIFAI / "native/wasm/build.py", bf, "-o", wasm, "--work", out / f"work.{name}"]
    # Wasm doesn't check contracts. Newer versions of BAIFAI refuse a module that has some, unless told to leave them out.
    if "--drop-contracts" in (BAIFAI / "native/wasm/build.py").read_text(encoding="utf-8"):
        cmd.append("--drop-contracts")
    low = json.loads(run(cmd + (["--allow-unsupported"] if unsupported_ok else []), cwd=BAIFAI))
    return {"nodes": rep.get("nodes"), "guest_compiler_sha256": pinned, "cross_checked": True, "lowering": low,
            "bf_sha256": sha(bf), "wasm_sha256": sha(wasm), "wasm_bytes": wasm.stat().st_size}


def main() -> None:
    run([sys.executable, "-B", HERE / "sync_text.py", "--check"])
    authority = json.loads(run([sys.executable, "-B", HERE / "gate.py"]))
    sources = [ROOT / f"{m}.bfc" for m in KERNEL] + [HERE / f"{m}.bfc" for m in HAL]
    rep = compile_module("adamant", sources, OUT)
    page = (HERE / "loader.html").read_text(encoding="utf-8")
    if page.count("@@WASM@@") != 1:
        raise SystemExit("loader.html must contain the module placeholder exactly once")
    b64 = base64.b64encode((OUT / "adamant.wasm").read_bytes()).decode()
    (OUT / "index.html").write_text(page.replace("@@WASM@@", b64), encoding="utf-8")
    loader = re.search(r"<script>\n(.*?)</script>", page, re.S).group(1)
    rep |= {"sources": {str(p.relative_to(ROOT)): sha(p) for p in sources},
            "page_sha256": sha(OUT / "index.html"), "page_bytes": (OUT / "index.html").stat().st_size,
            "loader_js_bytes": len(loader.encode()), "total_proven": False, "authority": authority}
    (OUT / "manifest.json").write_text(json.dumps(rep, indent=2) + "\n")
    print(json.dumps({k: rep[k] for k in ("nodes", "wasm_bytes", "wasm_sha256", "page_bytes", "loader_js_bytes")}, indent=2))
    print(f"open {OUT / 'index.html'}")


if __name__ == "__main__":
    main()
