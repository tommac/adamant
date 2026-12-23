"""End-to-end formally verified build pipeline for Adamant OS 1.0 (`BOOTAA64.EFI` / `adamant.efi`).

Enforces:
  1. 100% pure BAIFAI self-hosted compilation via `toolchain/rebuilt.bf` (`--cross-check`)
  2. Strict Totality Gate (`build-total`: every function proven total, `validate.guest_digest` checked)
  3. 8/8 BAIFAI kernel, RFC crypto, Plan 9/9front namespace, & Factotum capability test suites
  4. Independent AArch64 translation validation (`proof/validate.py`)
  5. Lean 4 (`leanprover/lean4:v4.37.1`) machine-code equivalence proofs + `#print axioms` audit (`proof/prove.py`)
  6. Zero-C / Zero-Rust / Zero-Go ELF64 symbol & section purity (`tools/pe_efi.py`)
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "proof"))

import backend  # noqa: E402
import default_fs  # noqa: E402
import mcp_catalog  # noqa: E402
import pe_efi  # noqa: E402
import prove  # noqa: E402
import validate  # noqa: E402

MODULES = [
    "kernel/core.bfc",
    "kernel/capabilities.bfc",
    "kernel/scheduler.bfc",
    "kernel/supervisor.bfc",
    "kernel/plan9_ns.bfc",
    "fs/merkle_cow.bfc",
    "fs/snapshots.bfc",
    "db/kv_store.bfc",
    "crypto/sha2.bfc",
    "crypto/chacha20_poly1305.bfc",
    "crypto/x25519_ed25519.bfc",
    "crypto/tls13.bfc",
    "net/tcp_ip.bfc",
    "net/firewall.bfc",
    "net/dns.bfc",
    "services/beacon/server.bfc",
    "services/runtime/app_vm.bfc",
    "services/mcp/control_plane.bfc",
    "kernel/emitter.bfc",
]


def find_baifai_host() -> str:
    env_bin = os.environ.get("BAIFAI_BIN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    candidates = [
        ROOT / "toolchain/baifai",
        ROOT.parent / "baifai/target/os-aws/toolchain/baifai",
        ROOT.parent / "baifai/target/release/baifai",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    found = shutil.which("baifai")
    if found:
        return found
    raise FileNotFoundError("Could not locate BAIFAI host VM runner (set BAIFAI_BIN)")


def find_llvm_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    rustup = Path.home() / ".rustup/toolchains"
    if rustup.exists():
        matches = sorted(rustup.rglob(name))
        if matches:
            return str(matches[0])
    raise FileNotFoundError(f"Required tool {name!r} not found")


def run_checked(cmd: list[str], env: dict[str, str] | None = None) -> str:
    res = subprocess.run(cmd, text=True, capture_output=True, env=env)
    if res.returncode != 0:
        raise RuntimeError(f"Command failed ({' '.join(cmd)}):\n{res.stderr or res.stdout}")
    return res.stdout


def build_all(skip_lean: bool = False) -> dict:
    out = ROOT / "target/adamant"
    out.mkdir(parents=True, exist_ok=True)

    lock = json.loads((ROOT / "toolchain/lock.json").read_text())
    guest_bf = ROOT / "toolchain/rebuilt.bf"
    guest_sha = hashlib.sha256(guest_bf.read_bytes()).hexdigest()
    if guest_sha != lock["baifai_guest_compiler"]["sha256"]:
        raise ValueError(f"Pinned guest compiler digest mismatch: {guest_sha}")
    lean_sha = hashlib.sha256((ROOT / "proof/Arm64.lean").read_bytes()).hexdigest()
    if lean_sha != lock["lean_proof_model"]["sha256"]:
        raise ValueError(f"Pinned Arm64.lean digest mismatch: {lean_sha}")
    emit_sha = hashlib.sha256((ROOT / "kernel/emitter.bfc").read_bytes()).hexdigest()
    if emit_sha != lock["boot_self_reassembler"]["sha256"]:
        raise ValueError(f"Pinned emitter.bfc digest mismatch: {emit_sha}")

    baifai = find_baifai_host()
    clang = shutil.which("clang") or "/usr/bin/clang"
    lld = find_llvm_tool("rust-lld")
    objcopy = find_llvm_tool("rust-objcopy")

    # 1. Concatenate all 19 pure BAIFAI OS modules
    combined = "\n\n".join(f"; --- {m} ---\n" + (ROOT / m).read_text().strip() for m in MODULES) + "\n"
    bfc_path = out / "adamant.bfc"
    bfc_path.write_text(combined)

    # 2. Run Self-Hosted BAIFAI Guest Compiler + Zero-Crash Totality Proof Gate (build-total)
    env = os.environ.copy()
    env["BAIFAI_COMPILER"] = str(guest_bf)
    if shutil.which("lean") is None and (Path.home() / ".elan/bin").exists():
        env["PATH"] = f"{Path.home() / '.elan/bin'}:{env.get('PATH', '')}"

    total_bf = out / "adamant.total.bf"
    proof_raw = run_checked([baifai, "--json", "build-total", str(bfc_path), str(total_bf)], env=env)
    proof_report = json.loads(proof_raw)
    recovered_guest_sha = validate.guest_digest(total_bf.read_bytes(), proof_report)

    # 3. Compile & Execute all 8 BAIFAI OS Test Suites via Self-Hosted Guest Compiler
    tests_bfc = out / "adamant_tests_full.bfc"
    tests_bfc.write_text(combined + "\n" + (ROOT / "tests/adamant_tests.bfc").read_text())
    tests_bf = out / "adamant_tests.bf"
    test_build = json.loads(
        run_checked(
            [baifai, "--json", "self-build", "--compiler", str(guest_bf), "--cross-check", str(tests_bfc), str(tests_bf)],
            env=env,
        )
    )
    if not (test_build.get("success") and test_build.get("cross_checked") and not test_build.get("partial")):
        raise RuntimeError("Guest test compilation failed cross-check")
    test_run = json.loads(run_checked([baifai, "--json", "run", str(tests_bf)], env=env))
    if not test_run.get("success") or any(t["status"] != "passed" for t in test_run.get("tests", [])):
        raise RuntimeError(f"BAIFAI test suite failed: {test_run}")

    # 4. Inspect Verified Flat-SSA JSON & Lower to AArch64 PIC Assembly + Self-Reassembly Records
    ir_raw = run_checked([baifai, "inspect", str(total_bf)], env=env)
    ir_module = json.loads(ir_raw)
    id_to_sym = {"#" + d["node_id"]: "@" + d["bind"] for d in ir_module["declarations"]}
    binds = {d["bind"] for d in ir_module["declarations"]}
    clean_decls = []
    for d in ir_module["declarations"]:
        (blk,) = d["body"]["b"]
        norm_insts = []
        for row in blk["i"]:
            if row[1] == "call" and isinstance(row[2], str) and row[2] in id_to_sym:
                row = [row[0], "call", id_to_sym[row[2]], *row[3:]]
            norm_insts.append(row)
        clean_decls.append(
            {
                "bind": d["bind"],
                "k": d["k"],
                "eff": d["eff"],
                "in": d["in"],
                "out": d["out"],
                "body": {"b": [{"p": blk["p"], "i": norm_insts, "t": blk["t"]}]},
            }
        )
    clean_aliases = {
        a: id_to_sym.get(t, t)
        for a, t in ir_module.get("aliases", {}).items()
        if a not in binds
    }
    clean_module = {
        "ir_version": ir_module["ir_version"],
        "name": ir_module.get("name", "adamant"),
        "declarations": clean_decls,
        "aliases": clean_aliases,
    }
    (out / "adamant.bf2.json").write_text(json.dumps(clean_module, indent=2) + "\n")

    kernel_asm, offsets = backend.lower(clean_module)
    kernel_s = out / "kernel.S"
    kernel_s.write_text(kernel_asm)
    (out / "offsets.json").write_text(json.dumps(offsets, indent=2) + "\n")

    # 5. Synthesize Factory 256-Bit SHA-256 Merkle CoW Volume (.rodata.site) & Public Docs MCP (.rodata.mcpdocs)
    site_dir = Path(os.environ["ADAMANT_SITE_DIR"]).resolve() if os.environ.get("ADAMANT_SITE_DIR") else None
    site_s = out / "default_site.S"
    fs_meta = default_fs.emit_rodata_site_asm(site_s, site_dir=site_dir)
    mcp_docs_s = out / "mcp_docs.S"
    mcp_meta = mcp_catalog.emit_mcp_docs_asm(mcp_docs_s, site_dir=site_dir)

    # 6. Assemble & Link Bare-Metal AArch64 ELF64 (0B C, 0B Rust, 0B Go)
    boot_o = out / "boot.o"
    kernel_o = out / "kernel.o"
    site_o = out / "default_site.o"
    mcp_docs_o = out / "mcp_docs.o"
    asm_flags = [
        clang,
        "--target=aarch64-unknown-none-elf",
        "-march=armv8-a",
        "-ffreestanding",
        "-nostdlib",
        "-fno-builtin",
        f"-I{ROOT / 'hal/arm64'}",
        "-c",
    ]
    run_checked([*asm_flags, str(ROOT / "hal/arm64/boot.S"), "-o", str(boot_o)])
    run_checked([*asm_flags, str(kernel_s), "-o", str(kernel_o)])
    run_checked([*asm_flags, str(site_s), "-o", str(site_o)])
    run_checked([*asm_flags, str(mcp_docs_s), "-o", str(mcp_docs_o)])

    elf_path = out / "adamant.elf"
    run_checked(
        [
            lld,
            "-flavor",
            "gnu",
            "--nostdlib",
            "--no-rosegment",
            "-T",
            str(ROOT / "hal/arm64/layout.ld"),
            str(boot_o),
            str(kernel_o),
            str(mcp_docs_o),
            str(site_o),
            "-o",
            str(elf_path),
        ]
    )
    bin_path = out / "adamant.bin"
    run_checked([objcopy, "-O", "binary", str(elf_path), str(bin_path)])

    elf_bytes = elf_path.read_bytes()
    bin_bytes = bin_path.read_bytes()

    # 7. Independent AArch64 Machine-Code Translation Validation & Lean 4 Proof Gate
    k_code, k_offsets, k_vma = validate.linked_text(elf_bytes, bin_bytes)
    tv_report = validate.validate(clean_module, k_code, k_offsets)

    lean_report = {"skipped": True}
    if not skip_lean:
        lean_path = out / "AdamantVerified.lean"
        os.environ["PATH"] = env["PATH"]
        lean_report = prove.prove(clean_module, k_code, k_offsets, lean_path)

    # 8. Package PE32+ ARM64 UEFI Executable & Verify Zero-C/Rust/Go Purity
    purity = pe_efi.check_elf_purity(elf_bytes, bin_bytes, min_baifai_symbols=len(clean_decls))
    efi_bytes = pe_efi.build_pe_efi(bin_bytes)
    efi_meta = pe_efi.verify_pe_efi(efi_bytes, bin_bytes)

    (out / "BOOTAA64.EFI").write_bytes(efi_bytes)
    (out / "adamant.efi").write_bytes(efi_bytes)

    manifest = {
        "os": "Adamant OS",
        "version": "1.0.0",
        "paradigm": "by-ai-for-ai-zero-shell",
        "guest_compiler_sha256": guest_sha,
        "guest_module_sha256": recovered_guest_sha,
        "program_id": proof_report["program_id"],
        "total_proven": proof_report["total_proven"],
        "baifai_functions": len(clean_decls),
        "test_suites_passed": len(test_run["tests"]),
        "translation_validation": {**tv_report, "kernel_vma": hex(k_vma)},
        "lean4_proof": lean_report,
        "purity": purity,
        "pe_efi": efi_meta,
        "factory_merkle_cow": fs_meta,
        "mcp_docs": mcp_meta,
    }
    (out / "build_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")

    # Emit unsigned BAIFAI language evolution draft separate from signed population
    draft = {
        "status": "unsigned_proposal",
        "signed_population_modified": False,
        "project": "Adamant OS 1.0",
        "proposals": [
            {
                "id": "BFC-HEX-001",
                "title": "Native hexadecimal (0x...) and binary (0b...) integer literals in .bfc compact wire",
                "observation": "Hardware MMU PTE attributes, PSCI SMC64/HVC64 IDs, and RFC 8439/6234 crypto constants required decimal conversion in .bfc source and tests, causing avoidable literal transcription retries.",
                "proposal": "Extend the .bfc compact lexer to parse signed/unsigned 0x[0-9a-fA-F_]+ and 0b[01_]+ literals directly into canonical 64-bit i64 AST integers prior to canonical wire hashing.",
                "acceptance_test": "Assemble `(assert (== 0x84000009 2214592521))` via `rebuilt.bf --cross-check` and verify identical Flat-SSA node digest.",
            },
            {
                "id": "BFC-LETDO-002",
                "title": "Implicit sequential `(do ...)` block in multi-expression `let` bodies",
                "observation": "Test suites with multiple `(assert ...)` statements inside `(let ((...)) ...)` failed with `E_COMPACT_SYNTAX: 'let' expects 2 argument(s)` until wrapped in explicit `(do ...)`.",
                "proposal": "Desugar `(let (<bindings>) e1 e2 ... en)` with n >= 2 into `(let (<bindings>) (do e1 e2 ... en))` in compact macro lowering.",
                "acceptance_test": "Compile a `test` node with `(let ((x 1)) (assert (== x 1)) (assert (!= x 0)))` through `self-build --cross-check`.",
            },
            {
                "id": "BFC-DBM-003",
                "title": "Join-point path merging in `build-total` DBM zone prover for wide pure `sel` routers",
                "observation": "Pure finite-domain HTTP/MCP dispatchers with >9 sequential `sel` arms exceeded `MAX_DBM_PATHS = 512` unless factored into sub-routers (`beacon_route_public`, `admin_route_v2`).",
                "proposal": "Coalesce identical post-branch abstract DBM zones at pure `sel` join SSA rows when neither arm feeds arithmetic divisors or array indices.",
                "acceptance_test": "Prove a 25-arm pure `sel` integer dispatcher total in `build-total` with <= 52 explored abstract zones.",
            },
        ],
    }
    (out / "draft.json").write_text(json.dumps(draft, indent=2) + "\n")
    return manifest


if __name__ == "__main__":
    skip = "--skip-lean" in sys.argv
    m = build_all(skip_lean=skip)
    print(json.dumps(m, indent=2))
