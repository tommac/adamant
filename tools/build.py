"""Build pipeline of Adamant OS: BAIFAI source -> proven AArch64 code -> `BOOTAA64.EFI`.

  tools/build.py                     release build: everything below, or no image
  tools/build.py --skip-lean         development build: no Lean check, proof cache allowed
  tools/build.py --skip-total        development build without the proof of totality either: seconds and little memory, where that takes minutes and 14 GiB
  tools/build.py --unpinned-tools    development build with tools toolchain/lock.json does not list
  tools/build.py --update-proof      release build that also refreshes the committed proof files, the build record and the
                                     numbers in the documents (tools/claims.py)

  1. The host tools are chosen by digest (tools/toolchain.py).
  2. The guest compiler `toolchain/rebuilt.bf` compiles all modules (`build-total`, in an empty directory, so that no
     cached proof is used); proof/evidence.py checks the module, its certificates and the host's report from their bytes.
  3. Every BAIFAI test runs twice: compiled on the host, and in the evaluator of proof/bfc.py. tests/required_tests.json
     lists tests that may not disappear.
  4. tools/el0_program.py builds the program at EL0 with BAIFAI's native compiler. It calls the kernel's checked code where that decides.
     tools/metal.py makes the supervisor's own code from metal/, with the same compiler.
  5. The program of forge/, written in BAIFAI, makes the image from the kernel's module, metal/, hal/arm64 and that program. clang, lld and the Python packagers
     make it a second time, and every byte must be the same.
     BAIFAI's own tools go into the image as one more program, with the sources of all of this (tools/workbench.py). From these that program makes the image
     a third time, and every byte must be the same again.
  6. proof/validate.py decodes the linked machine code; Lean checks the theorems about it and the axioms they use.
  7. proof/coverage.py records which bytes are proven and which are only tested.

A development build writes BOOTAA64.DEV.EFI, marked in its header. No release step accepts it.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "proof"))

import artifacts  # noqa: E402
import backend  # noqa: E402
import bfc  # noqa: E402
import bridge  # noqa: E402
import checked_code  # noqa: E402
import claims  # noqa: E402
import committed  # noqa: E402
import coverage  # noqa: E402
import default_fs  # noqa: E402
import el0_program  # noqa: E402
import evidence  # noqa: E402
import forge  # noqa: E402
import metal  # noqa: E402
import pe_efi  # noqa: E402
import prove  # noqa: E402
import safe_run  # noqa: E402
import toolchain  # noqa: E402
import validate  # noqa: E402
import workbench  # noqa: E402

MODULES = [
    "kernel/core.bfc",
    "kernel/capabilities.bfc",
    "kernel/scheduler.bfc",
    "kernel/supervisor.bfc",
    "kernel/program.bfc",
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

REQUIRED_TESTS = "tests/required_tests.json"
# Everything besides the site content that decides what the image is.
GENERATORS = (
    "tools/build.py", "tools/forge.py", *forge.SOURCES, "tools/metal.py", *(p for p in metal.TARGET if p not in metal.SOURCES), *metal.SOURCES, "tools/workbench.py", *workbench.SOURCES, *workbench.BAIFAI, "tools/backend.py", "tools/default_fs.py", "tools/pe_efi.py", "tools/site_files.py", "wasm/sync_text.py",
    "tools/artifacts.py", "tools/toolchain.py", "tools/safe_run.py", "toolchain/lock.json", "toolchain/rebuilt.bf",
)
# What a build and the checks after it write. Removed first, so that no old result stands beside a new image.
RESULTS = (
    *artifacts.EFI_NAME.values(), "adamant.efi", "build_manifest.json", "disk_manifest.json", "esp_fat32.img", "proof.json",
    *(f"{suite}_report.{cpu}.json" for suite in ("emulation", "site_emulation", "security") for cpu in ("hvf", "unicorn")), "adamant.total.bf", "adamant.elf", "adamant.bin", "program.img", *metal.FILES, "site.img", forge.NAME, workbench.NAME, workbench.TOOLS, workbench.ARCHIVE,
    *(f"{artifacts.TESTS}/{name}" for name in (artifacts.EFI_NAME[artifacts.DEVELOPMENT], "adamant.elf", "adamant.bin", "program.img", *metal.FILES, "build_record.json", "adamant.bf2.json", "units")),
)
TOOL_TIMEOUT = 300.0
# Steps for one run of the guest compiler. BAIFAI's hosts stop at 500 million unless told otherwise, and the program at EL0 takes 583 million, and with
# its tests 735 million, where the compiler is interpreted (the published command for Linux). TOOL_TIMEOUT ends a run that never does.
COMPILE_STEPS = 5_000_000_000
# Proving the whole kernel takes 11 to 13 GiB, and with BAIFAI 2.2.0 three and a half minutes on an Apple M-series core.
# BAIFAI 2.2.0 and later stop at 8 GiB unless BAIFAI_MAX_MEMORY says otherwise; older hosts ignore the variable.
TOTAL_MEMORY_MIB, TOTAL_TIMEOUT = "14336", 1800.0


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


HOSTILE_JOB = "tests/bare/probe.S"      # a job that tries what a job may not: the last program of the image for tests, and in no other


def input_digests(root: Path = ROOT) -> dict[str, str]:
    """Digest of every file that decides the image, by its path in the checkout."""
    names = {*MODULES, *GENERATORS, *el0_program.INPUTS, HOSTILE_JOB}
    for pattern in ("hal/arm64/*", "tests/*_tests.bfc", "proof/*.py", "proof/*.lean", "AdamantProof/OSInvariants.lean"):
        names |= {p.relative_to(root).as_posix() for p in root.glob(pattern) if p.is_file() and not p.name.startswith(".")}
    return {name: sha256((root / name).read_bytes()) for name in sorted(names)}


def combined_source(root: Path = ROOT) -> str:
    return "\n\n".join(f"; --- {m} ---\n" + (root / m).read_text().strip() for m in MODULES) + "\n"


def test_source(root: Path = ROOT) -> str:
    return combined_source(root) + "\n" + "\n".join(p.read_text() for p in sorted((root / "tests").glob("*_tests.bfc")))


def run_checked(cmd: list[str], env: dict[str, str] | None = None, timeout: float = TOOL_TIMEOUT) -> str:
    """Output of one build step. The environment is empty but for `env`: CPATH and its like must not reach a compiler."""
    clean = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "HOME": os.environ.get("HOME", "/"), "TMPDIR": tempfile.gettempdir(), **(env or {})}
    r = safe_run.run(cmd, env=clean, timeout=timeout, max_output=64 << 20, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"{Path(cmd[0]).name} failed with status {r.returncode}:\n{(r.stderr or r.stdout)[-4000:]}")
    return r.stdout


def require_all_tests_ran(source: str, test_run: dict, required: list[str] | None = None) -> list[str]:
    """Every `test` declared in the source must have run and passed, and no test on record may be gone."""
    declared = sorted(re.findall(r"^[ \t]*test[ \t]+([^\s:]+)[ \t]*:", source, re.M))
    ran = test_run.get("tests") or []
    if test_run.get("success") is not True or any(t.get("status") != "passed" for t in ran):
        raise RuntimeError(f"BAIFAI test suite failed: {test_run}")
    if not declared:
        raise RuntimeError("BAIFAI test suite declares no tests")
    if sorted(t.get("name") for t in ran) != declared:
        missing = sorted(set(declared) - {t.get("name") for t in ran})
        raise RuntimeError(f"BAIFAI test suite ran {len(ran)} of {len(declared)} declared tests; not run: {missing}")
    if required is not None:
        gone = sorted(set(required) - set(declared))
        if gone or not required:
            raise RuntimeError(f"{REQUIRED_TESTS} lists BAIFAI tests that no longer exist: {gone or 'the list is empty'}")
    return declared


def pinned_inputs(root: Path = ROOT) -> tuple[dict, str]:
    """(lock file, guest compiler digest) once the three pinned files match the lock file."""
    lock = toolchain.load_lock(root / "toolchain/lock.json")
    for path, key in (("toolchain/rebuilt.bf", "baifai_guest_compiler"), ("proof/Arm64.lean", "lean_proof_model"), ("kernel/emitter.bfc", "boot_self_reassembler")):
        got = toolchain.file_sha256(root / path)
        if got != lock[key]["sha256"]:
            raise ValueError(f"{path} is not the file toolchain/lock.json lists ({got})")
    for path, want in lock["baifai_tools"]["files"].items():
        if (got := toolchain.file_sha256(root / path)) != want:
            raise ValueError(f"{path} is not the file toolchain/lock.json lists ({got})")
    if set(lock["baifai_tools"]["files"]) != set(workbench.BAIFAI):
        raise ValueError("toolchain/lock.json does not list the files of the workbench")
    return lock, lock["baifai_guest_compiler"]["sha256"]


def run_baifai(baifai: str, args: list[str], env: dict[str, str], timeout: float = TOOL_TIMEOUT) -> str:
    """The JSON reply of one BAIFAI command, whole. BAIFAI 2.2.0 and later leave rows out of a long reply unless asked with
    --full; 2.0.0 knows no --full and is asked again without."""
    try:
        return run_checked([baifai, "--json", "--full", *args], env=env, timeout=timeout)
    except RuntimeError as exc:
        if "unexpected argument '--full'" not in str(exc):
            raise
        return run_checked([baifai, "--json", *args], env=env, timeout=timeout)


def guest_compiler(baifai: str, out: Path):
    """compile_(name, source) -> module, by the guest compiler, whose output the host compares with that of its own assembler."""
    env, guest = {"BAIFAI_COMPILER": str(ROOT / "toolchain/rebuilt.bf")}, str(ROOT / "toolchain/rebuilt.bf")

    def compile_(name: str, source: bytes) -> bytes:
        path, module = out / f"{name}.bfc", out / f"{name}.bf"
        path.write_bytes(source)
        built = json.loads(run_baifai(baifai, ["self-build", "--compiler", guest, "--cross-check", "--max-steps", str(COMPILE_STEPS), str(path), str(module)], env))
        if not (built.get("success") is True and built.get("cross_checked") is True and built.get("partial") is False):
            raise RuntimeError(f"guest compilation of {name} failed its cross-check")
        return module.read_bytes()
    return compile_


def linking_compiler(baifai: str, out: Path):
    """linked(name, source, modules) -> module, for a source that names those modules with !use. They stand beside it."""
    out.mkdir(exist_ok=True)
    compile_ = guest_compiler(baifai, out)

    def linked(name: str, source: bytes, modules: dict[str, bytes]) -> bytes:
        for other, data in modules.items():
            if not (out / f"{other}.bf").exists() or (out / f"{other}.bf").read_bytes() != data:
                (out / f"{other}.bf").write_bytes(data)
        return compile_(name, source)
    return linked


def compile_total(baifai: str, source: Path, out: Path, *, fresh: bool) -> tuple[bytes, str]:
    """(module, the host's report). A fresh proof runs in an empty directory: the host keeps its cache beside the output."""
    env = {"BAIFAI_COMPILER": str(ROOT / "toolchain/rebuilt.bf"), "BAIFAI_MAX_MEMORY": TOTAL_MEMORY_MIB}
    with tempfile.TemporaryDirectory(prefix="total-", dir=out) as tmp:
        target = (Path(tmp) if fresh else out) / "adamant.total.bf"
        report = run_baifai(baifai, ["build-total", str(source), str(target)], env, TOTAL_TIMEOUT)
        module = target.read_bytes()
    (out / "adamant.total.bf").write_bytes(module)
    (out / "proof.json").write_text(report)
    return module, report


def run_baifai_tests(baifai: str, out: Path, required: list[str]) -> list[str]:
    """Both runs of the BAIFAI tests; they must agree on the list."""
    env = {"BAIFAI_COMPILER": str(ROOT / "toolchain/rebuilt.bf")}
    text = test_source()
    guest_compiler(baifai, out)("adamant_tests", text.encode())
    names = require_all_tests_ran(text, json.loads(run_baifai(baifai, ["run", str(out / "adamant_tests.bf")], env)), required)
    second = sorted(bfc.run_tests(*bfc.lower(text)))
    if second != names:
        raise RuntimeError("the second evaluator did not run the same BAIFAI tests")
    return names


def assemble(tools: dict[str, toolchain.Tool], kernel_asm: str, out: Path, program_image: bytes, parts: dict[str, bytes], site_dir: Path | None) -> tuple[bytes, bytes, dict[str, bytes], dict]:
    """(ELF, payload, object files, site facts). hal/arm64 takes the program and the `parts` from `out`: the supervisor's own code, the tools and the sources."""
    (out / "kernel.S").write_text(kernel_asm)
    fs_meta = default_fs.emit_rodata_site_asm(out / "default_site.S", site_dir=site_dir)
    for name, data in {"program.img": program_image, **parts}.items():
        (out / name).write_bytes(data)
    objects: dict[str, bytes] = {}
    for source in (ROOT / "hal/arm64/boot.S", out / "kernel.S", out / "default_site.S"):
        obj = out / f"{source.stem}.o"
        run_checked(
            [tools["clang"].path, "--target=aarch64-unknown-none-elf", "-march=armv8-a", "-ffreestanding", "-nostdlib", "-nostdinc",
             f"-I{ROOT / 'hal/arm64'}", f"-I{out}", "-c", str(source), "-o", str(obj)]
        )
        objects[source.name] = obj.read_bytes()
    elf, image = out / "adamant.elf", out / "adamant.bin"
    run_checked(
        [tools["rust-lld"].path, "-flavor", "gnu", "--nostdlib", "--no-rosegment", "-T", str(ROOT / "hal/arm64/layout.ld"),
         *(str(out / f"{Path(n).stem}.o") for n in objects), "-o", str(elf)]
    )
    run_checked([tools["rust-objcopy"].path, "-O", "binary", str(elf), str(image)])
    return elf.read_bytes(), image.read_bytes(), objects, fs_meta


def forged(tool: bytes, kernel_asm: str, out: Path, payload: bytes, kind: str) -> tuple[bytes, dict[str, int]]:
    """(the EFI file, the address of each name), made by the program of forge/ from the same sources. What clang, lld, llvm-objcopy and tools/pe_efi.py gave
    for them is only compared with it, byte for byte."""
    files = {**forge.hal(), "kernel.S": kernel_asm.encode(), **{n: (out / n).read_bytes() for n in ("site.img", "program.img", *metal.FILES, workbench.TOOLS, workbench.ARCHIVE)}}
    mine, names = forge.link(tool, files)
    if mine != payload:
        at = next((i for i, (a, b) in enumerate(zip(mine, payload)) if a != b), min(len(mine), len(payload)))
        raise RuntimeError(f"the BAIFAI linker gives another image than clang and lld, from {0x1000 + at:#x} on")
    efi = forge.efi(tool, mine, kind)
    if efi != pe_efi.build_pe_efi(payload, kind):
        raise RuntimeError("the BAIFAI packager gives another EFI file than tools/pe_efi.py")
    return efi, names


def image_for_tests(tools: dict[str, toolchain.Tool], tool: bytes, kernel_asm: str, out: Path, program_image: bytes, parts: dict[str, bytes], site_dir: Path | None, code: bytes) -> dict:
    """The same kernel around the program with messages for the tests, in its own directory. Tests that look into the program run on this one.
    It bears the mark of a development build, so nothing ships it."""
    own = out / artifacts.TESTS
    own.mkdir(exist_ok=True)
    elf, image, _, _ = assemble(tools, kernel_asm, own, program_image, parts, site_dir)
    if validate.linked_text(elf, image)[0] != code:
        raise RuntimeError("the image for the tests has other checked code than the image")
    efi, _ = forged(tool, kernel_asm, own, image, artifacts.DEVELOPMENT)
    (own / "build_record.json").write_text(json.dumps({"payload_bytes": len(image), "payload_sha256": sha256(image)}) + "\n")
    shutil.copyfile(out / "adamant.bf2.json", own / "adamant.bf2.json")
    (own / "units").write_text("The program in this image has messages for tests.\n")
    artifacts.write_atomic(own / artifacts.EFI_NAME[artifacts.DEVELOPMENT], efi)
    return {"efi_sha256": sha256(efi), "program_sha256": sha256(program_image), "same_checked_code": True}


def build_all(skip_lean: bool = False, update_proof: bool = False, unpinned_tools: bool = False, skip_total: bool = False) -> dict:
    skip_lean = skip_lean or skip_total
    if update_proof and (skip_lean or unpinned_tools):
        raise ValueError("--update-proof needs a release build: do not combine it with --skip-total, --skip-lean or --unpinned-tools")
    out = artifacts.OUT
    out.mkdir(parents=True, exist_ok=True)
    for stale in (*(out / name for name in RESULTS), *(out.parent / name for name in artifacts.DISK_NAME.values())):
        stale.unlink(missing_ok=True)

    lock, guest_sha = pinned_inputs()
    run_checked([sys.executable, "-I", "-B", str(ROOT / "wasm/sync_text.py"), "--check"])     # bare/site.bfc is made from tools/default_fs.py
    if (broken := metal.wrong(MODULES)):
        raise RuntimeError("; ".join(broken))
    inputs = input_digests()
    required = json.loads((ROOT / REQUIRED_TESTS).read_text())["baifai"]
    wanted = ("baifai", "clang", "rust-lld", "rust-objcopy") + (() if skip_lean else ("lean",))
    tools = {name: toolchain.find(name, unpinned=unpinned_tools, lock=lock) for name in wanted}
    reasons = ["the Lean check was skipped"] if skip_lean else []
    reasons += ["totality was not proven"] if skip_total else []
    reasons += [f"{t.name} is not listed in toolchain/lock.json" for t in tools.values() if not t.pinned]
    if unpinned_tools and not any(not t.pinned for t in tools.values()):
        reasons.append("--unpinned-tools was given")
    kind = artifacts.DEVELOPMENT if reasons else artifacts.RELEASE

    compile_ = guest_compiler(tools["baifai"].path, out)

    # The kernel: compiled by the guest compiler, proven total, and compared with our own reading of the source.
    source = combined_source()
    (out / "adamant.bfc").write_text(source)
    fresh = kind == artifacts.RELEASE
    if skip_total:                                      # our own reading of the source alone, which a release compares with the compiler's
        module_bytes = compile_("kernel", source.encode())
        module, evidence_record = {"ir_version": 2, "declarations": list(bfc.lower(source)[0].values()), "aliases": {}}, {"skipped": True}
    else:
        module_bytes, report = compile_total(tools["baifai"].path, out / "adamant.bfc", out, fresh=fresh)
        cacheless = toolchain.keeps_no_proof_cache({"version": tools["baifai"].version, "sha256": tools["baifai"].sha256})
        module, evidence_record = evidence.check(source, module_bytes, report, guest_compiler_sha256=guest_sha, fresh=fresh, cacheless=cacheless)
    (out / "adamant.bf2.json").write_text(json.dumps(module, indent=2) + "\n")
    tests = run_baifai_tests(tools["baifai"].path, out, required)

    # The machine code.
    kernel_asm, offsets = backend.lower(module)
    tool = forge.make(compile_)
    if forge.kernel(tool, module_bytes, source.encode()) != (kernel_asm.encode(), offsets):
        raise RuntimeError("the BAIFAI compiler of the kernel gives other instructions than tools/backend.py")
    (out / "offsets.json").write_text(json.dumps(offsets, indent=2) + "\n")
    program_image, tests_image, program_record = el0_program.build(compile_, checked_code.listing(offsets), lock)
    site_dir = Path(os.environ["ADAMANT_SITE_DIR"]).absolute() if os.environ.get("ADAMANT_SITE_DIR") else None
    box = workbench.make(compile_, linking_compiler(tools["baifai"].path, out / "box"), forge.module(compile_))
    parts = {**metal.make(compile_), workbench.TOOLS: forge.tools(tool, [box]), workbench.ARCHIVE: workbench.archive(MODULES)}
    elf, image, objects, fs_meta = assemble(tools, kernel_asm, out, program_image, parts, site_dir)
    code, linked, vma = validate.linked_text(elf, image)
    validation = validate.validate(module, code, linked)

    hostile, _ = forge.link(tool, {"probe.S": (ROOT / HOSTILE_JOB).read_bytes()}, ("probe.S",))
    test_image = image_for_tests(tools, tool, kernel_asm, out, tests_image, {**parts, workbench.TOOLS: forge.tools(tool, [box, hostile])}, site_dir, code)

    # The theorems. The committed AdamantProof/ copies are what readers check, so they must be this build's.
    lean_text = prove.generated_text(module, code, linked)
    refreshed = {"committed_identical": None} if skip_total else committed.check(ROOT, lean_text.encode(), offsets, linked, update_proof)
    lean_report: dict = {"skipped": True, **refreshed}
    os_report: dict = {"skipped": True}
    lean_path = out / "AdamantVerified.lean"
    lean_path.unlink(missing_ok=True)
    if not skip_lean:
        lean_report = {**prove.prove(module, code, linked, lean_path, tools["lean"].path), **refreshed}
        os_report = bridge.gate(ROOT, lean_path, linked, out, tools["lean"].path, update_proof)

    cover = coverage.compute(elf, image, module, lean_checked=not skip_lean)
    purity = pe_efi.check_elf_purity(elf, image, min_baifai_symbols=len(module["declarations"]), objects=objects)
    efi, _ = forged(tool, kernel_asm, out, image, kind)
    efi_meta = pe_efi.verify_pe_efi(efi, image, kind)
    made = workbench.digests(workbench.again(box, parts[workbench.ARCHIVE], kind, (out / "site.img").read_bytes()))
    wanted_again = {"program.img": program_image, "box.img": box, workbench.TOOLS: parts[workbench.TOOLS], **{n: parts[n] for n in metal.FILES}, "kernel.S": kernel_asm.encode(), "image": image, "efi": efi}
    if (other := [n for n, data in wanted_again.items() if made.get(n) != sha256(data)]):
        raise RuntimeError(f"the tools in the image make something else of its sources: {other}")

    record = {"compared": False}
    if kind == artifacts.RELEASE and site_dir is None:
        facts = committed.build_record(
            ROOT, modules=MODULES, cover=cover, offsets=linked, lean=lean_report, bridge=os_report, efi=efi_meta, site=fs_meta, tests=tests,
            max_stack=validation["max_stack_bytes"],
        )
        record = {"compared": True, **committed.check_record(ROOT, facts, update_proof)}
        if update_proof:
            record["documents_updated"] = claims.write(ROOT)

    # Nothing may have changed while the build ran.
    toolchain.recheck(list(tools.values()))
    if input_digests() != inputs:
        raise RuntimeError("a source file changed during the build; run it again")

    manifest = {
        "os": "Adamant OS",
        "version": "1.2.1",
        "build": kind,
        "development_reasons": reasons,
        "guest_compiler_sha256": guest_sha,
        "guest_module_sha256": evidence_record.get("guest_module_sha256"),
        "host_toolchain": toolchain.identity(list(tools.values())),
        "inputs": inputs,
        "default_content": site_dir is None,
        "program_id": evidence_record.get("program_id"),
        "total_proven": not skip_total,
        "evidence": evidence_record,
        "baifai_functions": len(module["declarations"]),
        "baifai_tests": tests,
        "test_suites_passed": len(tests),
        "translation_validation": {**validation, "kernel_vma": hex(vma)},
        "lean4_proof": lean_report,
        "os_invariants": os_report,
        "coverage": cover,
        "build_record": record,
        "purity": purity,
        "pe_efi": efi_meta,
        "factory_merkle_cow": fs_meta,
        "program": program_record,
        "supervisor": {"image_sha256": sha256(parts["metal.img"]), "image_bytes": len(parts["metal.img"]), "names_sha256": sha256(parts["metal.S"]), "modules": len(metal.SOURCES), "proven": False},
        "forge": {"image_sha256": sha256(tool), "makes": ["kernel instructions", "payload", "EFI file"], "same_bytes_as": ["tools/backend.py", "clang", "rust-lld", "rust-objcopy", "tools/pe_efi.py"]},
        "workbench": {"image_sha256": sha256(box), "image_bytes": len(box), "sources_sha256": sha256(parts[workbench.ARCHIVE]), "sources_bytes": len(parts[workbench.ARCHIVE]), "makes_the_image_again": True},
        "test_image": test_image,
    }
    # The image last but one, the manifest last: a build that was interrupted leaves no manifest.
    (out / "draft.json").write_text(json.dumps(DRAFT, indent=2) + "\n")
    (out / forge.NAME).write_bytes(tool)
    (out / workbench.NAME).write_bytes(box)
    artifacts.write_atomic(out / artifacts.EFI_NAME[kind], efi)
    if kind == artifacts.RELEASE:
        artifacts.write_atomic(out / "adamant.efi", efi)
    artifacts.write_atomic(out / "build_manifest.json", (json.dumps(manifest, indent=2) + "\n").encode())
    return manifest


# Unsigned BAIFAI language proposals, kept apart from the signed population.
DRAFT = {
    "status": "unsigned_proposal",
    "signed_population_modified": False,
    "project": "Adamant OS 1.2",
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


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Build Adamant OS. Without options: a release build with every check.")
    ap.add_argument("--skip-lean", action="store_true", help="development build without the Lean check")
    ap.add_argument("--skip-total", action="store_true", help="development build without the proof of totality and the Lean check")
    ap.add_argument("--unpinned-tools", action="store_true", help="development build with tools toolchain/lock.json does not list")
    ap.add_argument("--update-proof", action="store_true", help="refresh the committed AdamantProof files, proof/build_record.json and the numbers in the documents")
    args = ap.parse_args()
    m = build_all(args.skip_lean, args.update_proof, args.unpinned_tools, args.skip_total)
    shown = {**m, "inputs": f"{len(m['inputs'])} files", "coverage": {k: v for k, v in m["coverage"].items() if k not in ("functions", "data")}}
    print(json.dumps(shown, indent=2))
    if m["build"] != artifacts.RELEASE:
        print(f"DEVELOPMENT BUILD ({'; '.join(m['development_reasons'])}): {artifacts.EFI_NAME[m['build']]} cannot be released", file=sys.stderr)
