#!/usr/bin/env python3
"""The last check before an image leaves this machine. It recomputes what can be recomputed and believes no `true`.

  tools/release_gate.py            check target/adamant with the suite reports it finds
  tools/release_gate.py --rerun    run the emulation and security suites first, on unicorn and, where there is one, on hvf

For an image built here the gate derives again, from the files and the checkout: the evidence of the proof host, the
translation validation, the Lean files (checked by Lean once more), the byte coverage, the EFI container, the linked
objects, the BAIFAI tests (in the second evaluator), the disk image and the numbers in proof/build_record.json. Two things
are records that are only bound to the image by digest: which host tools ran, and the results of the two suites
(--rerun removes the second). For the pinned release download, the digest in this repository is the authority
(cloud/aws/deploy_ec2.py checks it) and the gate checks that the manifest belongs to the file.

Nothing here talks to AWS or the network.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Callable

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "proof")]

import artifacts  # noqa: E402
import bfc  # noqa: E402
import bridge  # noqa: E402
import build  # noqa: E402
import checked_code  # noqa: E402
import claims  # noqa: E402
import committed  # noqa: E402
import coverage  # noqa: E402
import default_fs  # noqa: E402
import disk  # noqa: E402
import el0_program  # noqa: E402
import evidence  # noqa: E402
import forge  # noqa: E402
import metal  # noqa: E402
import pe_efi  # noqa: E402
import prove  # noqa: E402
import safe_run  # noqa: E402
import suite_records  # noqa: E402
import toolchain  # noqa: E402
import validate  # noqa: E402
import workbench  # noqa: E402

# Each suite writes its own report, one per simulator backend. An image with the default pages can only pass the first, an image built with
# ADAMANT_SITE_DIR (the baifai.dev pages and documents) can only pass the second.
EMULATION_REPORTS = {
    "emulation": "tools/check_emulation.py",
    "site_emulation": "tools/check_baifai_site_emulation.py",
}
SUITE_TIMEOUT = 5 * 3600.0  # stops a hang; the whole security suite took almost three hours on GitHub, two tests at a time


class UnverifiedBuild(RuntimeError):
    pass


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _need(ok: object, message: str) -> None:
    if not ok:
        raise UnverifiedBuild(message)


def _same(name: str, recorded: object, computed: object) -> None:
    """Compared as JSON text, where 1, 1.0 and true differ."""
    _need(json.dumps(recorded, sort_keys=True) == json.dumps(computed, sort_keys=True), f"{name} in build_manifest.json is not what the files give")


def _manifest(out: Path) -> tuple[dict, bytes]:
    manifest_path, efi_path = out / "build_manifest.json", out / artifacts.EFI_NAME[artifacts.RELEASE]
    if (out / artifacts.EFI_NAME[artifacts.DEVELOPMENT]).exists():
        raise UnverifiedBuild(f"{out} holds a development build: run tools/build.py without --skip-lean and --unpinned-tools")
    _need(manifest_path.is_file() and efi_path.is_file(), f"{out}: build_manifest.json or BOOTAA64.EFI is missing")
    manifest = json.loads(manifest_path.read_text())
    _need(isinstance(manifest, dict), "build_manifest.json is not an object")
    return manifest, efi_path.read_bytes()


def _statement_problems(manifest: dict, efi: bytes) -> list[str]:
    """What the manifest itself must state. This is all there is to check for the pinned download."""
    problems: list[str] = []

    def need(ok: object, problem: str) -> None:
        if not ok:
            problems.append(problem)

    def part(key: str) -> dict:
        return manifest[key] if isinstance(manifest.get(key), dict) else {}

    proof, purity = part("lean4_proof"), part("purity")
    functions, theorems, tests = manifest.get("baifai_functions"), proof.get("theorems"), manifest.get("test_suites_passed")
    try:
        need(artifacts.kind_of(efi) == artifacts.RELEASE and manifest.get("build", artifacts.RELEASE) == artifacts.RELEASE, "this is a development build")
    except artifacts.ArtifactError as exc:
        problems.append(str(exc))
    need(part("pe_efi").get("efi_sha256") == _sha(efi), "BOOTAA64.EFI is not the image build_manifest.json describes")
    need(manifest.get("total_proven") is True, "strict totality was not proven")
    need(not proof.get("skipped") and type(theorems) is int, "the Lean 4 machine-code proof was skipped")
    need(
        type(functions) is int and functions > 0 and proof.get("functions") == functions
        and type(theorems) is int and theorems > functions,
        "the Lean 4 proof does not cover every BAIFAI function",
    )
    need(type(tests) is int and tests >= 1, "no BAIFAI test ran")
    need(all(type(purity.get(k)) is int and purity[k] == 0 for k in ("c_bytes", "rust_bytes", "go_bytes")), "the image is not pure BAIFAI/assembly")
    return problems


def check_lean(root: Path, text: str, module: dict, offsets: dict[str, int]) -> tuple[dict, dict]:
    """Lean once more, on the text derived from the machine code just now. Returns (proof record, bridge record)."""
    lean = toolchain.find("lean", lock=toolchain.load_lock(root / "toolchain/lock.json")).path
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "AdamantVerified.lean"
        path.write_text(text, encoding="utf-8")
        return prove.check(module, text, path, lean), bridge.gate(root, path, offsets, Path(tmp), lean)


def check_program(root: Path, offsets: dict[str, int]) -> tuple[bytes, bytes, dict]:
    """The program at EL0, compiled once more from the sources in this checkout: (the program, the one for the tests, its record)."""
    lock = toolchain.load_lock(root / "toolchain/lock.json")
    baifai = toolchain.find("baifai", lock=lock).path
    with tempfile.TemporaryDirectory() as tmp:
        return el0_program.build(build.guest_compiler(baifai, Path(tmp)), checked_code.listing(offsets), lock, root)


def check_tools(root: Path) -> dict[str, bytes]:
    """The BAIFAI tools of the build, the supervisor's own code, and what the image carries of the tools and of its sources, made once more from this checkout: {name in the build directory: bytes}."""
    lock = toolchain.load_lock(root / "toolchain/lock.json")
    baifai = toolchain.find("baifai", lock=lock).path
    with tempfile.TemporaryDirectory() as tmp:
        compile_ = build.guest_compiler(baifai, Path(tmp))
        tool = forge.make(compile_, root)
        box = workbench.make(compile_, build.linking_compiler(baifai, Path(tmp) / "box"), forge.module(compile_, root), root)
        return {**metal.make(compile_, root), forge.NAME: tool, workbench.NAME: box, workbench.TOOLS: forge.tools(tool, [box]), workbench.ARCHIVE: workbench.archive(build.MODULES, root)}


def made_again(box: bytes, sources: bytes, site: bytes) -> dict[str, str]:
    """SHA-256 of everything that the workbench of the image makes of the sources in the image"""
    return workbench.digests(workbench.again(box, sources, artifacts.RELEASE, site))


def failures(text: str) -> str:
    """The tests of a suite that failed, all of them by name, and then what it printed below each. Hundreds of tests that passed would hide that. The end of the output, if it names no test."""
    kept, inside = [], False
    for line in text.splitlines():
        inside = line.startswith("FAIL ") or inside and line.startswith("      ")
        if inside:
            kept.append(line)
    if not kept:
        return text[-3000:]
    return "\n".join([*(line for line in kept if line.startswith("FAIL ")), text.splitlines()[-1], "\n".join(kept)[:60_000]])


def run_suites(root: Path, default_content: bool) -> None:
    """Run both suites now, on every backend this machine should cover. Their old reports are removed first."""
    out = root / "target/adamant"
    emulation = EMULATION_REPORTS["emulation" if default_content else "site_emulation"]
    for suite in (*EMULATION_REPORTS, "security"):
        for backend in suite_records.BACKENDS:
            (out / suite_records.report_name(suite, backend)).unlink(missing_ok=True)

    wanted = suite_records.wanted_backends()
    # A test on Unicorn keeps one processor busy. Where nothing else runs beside it, as on GitHub, each processor gets one.
    jobs = ["-j", str(max(2, min(4, os.cpu_count() or 1)))] if len(wanted) == 1 else []

    def on(backend: str) -> None:
        for script, *more in ((emulation,), ("tests/security/run.py", *jobs)):
            env = {**os.environ, "ADAMANT_SIM": backend}
            r = safe_run.run([sys.executable, "-B", str(root / script), *more], cwd=root, env=env, timeout=SUITE_TIMEOUT, text=True, merge_stderr=True)
            _need(r.returncode == 0, f"{script} failed on {backend}:\n{failures(r.stdout)}")
            if script.startswith("tests/"):
                print("\n".join(l for l in r.stdout.splitlines() if l.startswith("skip") or " passed, " in l), file=sys.stderr)

    with ThreadPoolExecutor(len(wanted)) as pool:
        list(pool.map(on, wanted))


def _recompute(root: Path, out: Path, manifest: dict, efi: bytes) -> list[str]:
    problems: list[str] = []
    have: dict[str, object] = {}

    def step(what: str, fn: Callable[[], object], *needs: str) -> None:
        """One independent check. A step whose input could not be established is not run: its input is already a problem."""
        if any(n not in have for n in needs):
            return
        try:
            have[what] = fn()
        except (ValueError, RuntimeError, OSError, KeyError, TypeError, IndexError, AssertionError, SyntaxError) as exc:
            problems.append(f"{what}: {str(exc) or type(exc).__name__}")

    def sources() -> str:
        build.pinned_inputs(root)
        now, then = build.input_digests(root), manifest.get("inputs")
        _need(isinstance(then, dict) and then, "the manifest lists no inputs")
        changed = sorted(k for k in {*now, *then} if now.get(k) != then.get(k))
        _need(not changed, f"changed since the build: {', '.join(changed[:6])}")
        source = build.combined_source(root)
        _need((out / "adamant.bfc").read_text() == source, "adamant.bfc is not the source in this checkout")
        return source

    def tools() -> None:
        lock, listed = toolchain.load_lock(root / "toolchain/lock.json"), manifest.get("host_toolchain")
        _need(isinstance(listed, dict) and set(listed) == set(toolchain.TOOLS), "the manifest does not name every host tool")
        bad = [n for n in toolchain.TOOLS if not toolchain.is_pinned(n, listed[n], lock)]
        _need(not bad, f"not listed in toolchain/lock.json: {', '.join(bad)}")
        _need(manifest.get("development_reasons") == [], "the manifest gives reasons for a development build")

    def module() -> dict:
        lock = toolchain.load_lock(root / "toolchain/lock.json")
        cacheless = toolchain.keeps_no_proof_cache((manifest.get("host_toolchain") or {}).get("baifai"), lock)
        ir, record = evidence.check(have["sources"], (out / "adamant.total.bf").read_bytes(), (out / "proof.json").read_bytes(),
                                    guest_compiler_sha256=lock["baifai_guest_compiler"]["sha256"], cacheless=cacheless)
        _same("evidence", manifest.get("evidence"), record)
        _same("program_id", manifest.get("program_id"), record["program_id"])
        _same("baifai_functions", manifest.get("baifai_functions"), record["functions"])
        return ir

    def baifai_tests() -> list[str]:
        ran = sorted(bfc.run_tests(*bfc.lower(build.test_source(root))))
        _same("baifai_tests", manifest.get("baifai_tests"), ran)
        _same("test_suites_passed", manifest.get("test_suites_passed"), len(ran))
        gone = sorted(set(suite_records.load_required(root)["baifai"]) - set(ran))
        _need(not gone, f"BAIFAI tests on record no longer exist: {', '.join(gone)}")
        return ran

    def container() -> dict:
        meta = pe_efi.verify_pe_efi(efi, (out / "adamant.bin").read_bytes())
        _same("pe_efi", manifest.get("pe_efi"), meta)
        return meta

    def code() -> tuple[bytes, dict]:
        linked = validate.linked_text((out / "adamant.elf").read_bytes(), (out / "adamant.bin").read_bytes())
        report = validate.validate(have["module"], linked[0], linked[1])
        _same("translation_validation", manifest.get("translation_validation"), {**report, "kernel_vma": hex(linked[2])})
        return linked[0], linked[1]

    def lean() -> tuple[dict, dict]:
        text = prove.generated_text(have["module"], *have["code"])
        _need((root / committed.LEAN).read_bytes() == text.encode(), f"{committed.LEAN} in the checkout is not the Lean proof of this image")
        _need(json.loads((root / committed.OFFSETS).read_text()) == have["code"][1], f"{committed.OFFSETS} is not of this image")
        proof, bridged = check_lean(root, text, have["module"], have["code"][1])
        recorded = manifest.get("lean4_proof") or {}
        _same("lean4_proof", {k: recorded.get(k) for k in proof}, proof)
        _same("os_invariants", manifest.get("os_invariants"), bridged)
        return proof, bridged

    def program() -> dict:
        """Nothing proves this machine code. What can be said is which sources it comes from."""
        made, for_tests, record = check_program(root, have["code"][1])
        _same("program", manifest.get("program"), record)
        _need((out / "program.img").read_bytes() == made, "program.img is not what the sources of the program give")
        _need((out / artifacts.TESTS / "program.img").read_bytes() == for_tests, "the program for the tests is not what its sources give")
        return record

    def tools_in_the_image() -> dict:
        """The image carries its compiler, its linker and its sources. They are those of this checkout, and they give this image."""
        made, image = check_tools(root), (out / "adamant.bin").read_bytes()
        for name, data in made.items():
            _need((out / name).read_bytes() == data, f"{name} is not what the sources give")
        box, sources = made[workbench.NAME], made[workbench.ARCHIVE]
        _need(made[workbench.TOOLS] in image and sources in image, "the tools or the sources in the image are others")
        again = made_again(box, sources, (out / "site.img").read_bytes())
        _need(again.get("efi") == _sha(efi), "the tools in the image make another image of the sources in it")
        record = {"image_sha256": _sha(box), "image_bytes": len(box), "sources_sha256": _sha(sources), "sources_bytes": len(sources), "makes_the_image_again": True}
        block, texts = made["metal.img"], made["metal.S"]
        _need(block in image, "the supervisor's code in the image is another one")
        _same("supervisor", manifest.get("supervisor"), {"image_sha256": _sha(block), "image_bytes": len(block), "names_sha256": _sha(texts), "modules": len(metal.SOURCES), "proven": False})
        _same("workbench", manifest.get("workbench"), record)
        _same("forge", (manifest.get("forge") or {}).get("image_sha256"), _sha(made[forge.NAME]))
        return record

    def cover() -> dict:
        got = coverage.compute((out / "adamant.elf").read_bytes(), (out / "adamant.bin").read_bytes(), have["module"], lean_checked=True)
        _same("coverage", manifest.get("coverage"), got)
        program = (out / "program.img").read_bytes()          # the step before has made it again from the sources; the image fills its last page with zeros
        _need(_sha(program) == have["program"]["image_sha256"] and got["program"]["sha256"] == _sha(program + bytes(-len(program) % 4096)), "the program in the image is another one")
        return got

    def purity() -> None:
        objects = {name: (out / f"{Path(name).stem}.o").read_bytes() for name in ("boot.S", "kernel.S", "default_site.S")}
        got = pe_efi.check_elf_purity((out / "adamant.elf").read_bytes(), (out / "adamant.bin").read_bytes(), len(have["module"]["declarations"]), objects)
        _same("purity", manifest.get("purity"), got)

    def content() -> bytes:
        """The pages in the image. With ADAMANT_SITE_DIR they come from outside the checkout and only their root is compared."""
        _, symbols = coverage.read_elf((out / "adamant.elf").read_bytes())
        at = {name: addr - coverage.BASE for addr, _, name in symbols}
        blob = (out / "adamant.bin").read_bytes()[at["default_cow_begin"] : at["default_cow_end"]]
        if manifest.get("default_content") is True:       # these pages are in the program (bare/site.bfc)
            _need(blob == b"", "the image has a site beside the default pages")
            build.run_checked([sys.executable, "-I", "-B", str(root / "wasm/sync_text.py"), "--check"])
        volume = blob or default_fs.build_factory_cow_bytes()
        _same("factory_merkle_cow root", manifest["factory_merkle_cow"]["merkle_root_sha256"], volume[0x80:0xA0].hex())
        return blob

    def disk_image() -> str:
        _need(not (root / "target" / artifacts.DISK_NAME[artifacts.DEVELOPMENT]).exists(), "a development disk image is present")
        raw = (root / "target" / artifacts.DISK_NAME[artifacts.RELEASE]).read_bytes()
        want = disk.disk_bytes(disk.esp_bytes(efi), default_fs.build_factory_cow_bytes())
        _need(raw == want, "the disk image is not the one tools/disk.py makes from this BOOTAA64.EFI")
        return _sha(raw)

    def numbers() -> None:
        if manifest.get("default_content") is not True:
            return  # proof/build_record.json describes the image with the default pages
        facts = committed.build_record(
            root, modules=build.MODULES, cover=have["coverage"], offsets=have["code"][1], lean=have["lean"][0], bridge=have["lean"][1],
            efi=have["container"], site=manifest["factory_merkle_cow"], tests=have["BAIFAI tests"],
            max_stack=manifest["translation_validation"]["max_stack_bytes"],
        )
        committed.check_record(root, facts)

    def public_claims() -> None:
        found = claims.problems(root)
        _need(not found, "; ".join(found))

    def emulation() -> None:
        suite = "emulation" if manifest.get("default_content") is True else "site_emulation"
        for backend in suite_records.wanted_backends():
            path = out / suite_records.report_name(suite, backend)
            report = json.loads(path.read_text()) if path.is_file() else {}
            _need(
                report.get("verified") is True and report.get("efi_sha256") == _sha(efi) and report.get("backend") == backend,
                f"no passing emulation report for this BOOTAA64.EFI on {backend}: run ADAMANT_SIM={backend} {EMULATION_REPORTS[suite]}",
            )

    def security() -> dict:
        reports, found = {}, []
        own = out / artifacts.TESTS / artifacts.EFI_NAME[artifacts.DEVELOPMENT]
        for_tests = _sha(own.read_bytes())
        _need((manifest.get("test_image") or {}).get("efi_sha256") == for_tests, "the image for the tests is not the one of this build")
        for backend in suite_records.wanted_backends():
            path = out / suite_records.report_name("security", backend)
            _need(path.is_file(), f"the security suite did not run on {backend}: tests/security/run.py --backend {backend}")
            report = json.loads(path.read_text())
            found += suite_records.problems(root, report, backend=backend, efi_sha256=_sha(efi), test_image_sha256=for_tests, disk_sha256=have.get("disk image"))
            reports[backend] = report
        _need(not found, "; ".join(found))
        nowhere = suite_records.passed_nowhere(reports)
        _need(len(reports) == 1 or not nowhere, f"security tests passed on no backend: {', '.join(nowhere[:5])}")
        return {
            "backends": sorted(reports),
            "passed": {b: sum(t["result"] == "passed" for t in r["tests"].values()) for b, r in reports.items()},
            "of_these_on_the_image_for_tests": {b: sum(t["result"] == "passed" and t.get("image") == "tests" for t in r["tests"].values()) for b, r in reports.items()},
            "skipped": {b: suite_records.skipped(r) for b, r in reports.items()},
            "passed_on_no_backend": nowhere,
        }

    step("sources", sources)
    step("host tools", tools)
    step("module", module, "sources")
    step("BAIFAI tests", baifai_tests)
    step("container", container)
    step("code", code, "module")
    step("lean", lean, "code")
    step("program", program, "sources", "code")
    step("tools in the image", tools_in_the_image, "sources")
    step("coverage", cover, "module", "program")
    step("purity", purity, "module")
    step("content", content)
    step("disk image", disk_image)
    step("build record", numbers, "coverage", "lean", "container", "BAIFAI tests")
    step("public claims", public_claims, "build record")
    step("emulation", emulation)
    step("security suite", security)
    if not problems:
        manifest["gate"] = {"disk_sha256": have["disk image"], "security_suite": have["security suite"]}
    return problems


def require_verified_build(out: Path, *, local_build: bool, root: Path = ROOT, rerun: bool = False) -> dict:
    """The manifest of a build that may be released, or `UnverifiedBuild` with everything that is wrong."""
    manifest, efi = _manifest(out)
    problems = _statement_problems(manifest, efi)
    if local_build and not problems:
        if rerun:
            run_suites(root, manifest.get("default_content") is True)
        problems = _recompute(root, out, manifest, efi)
    if problems:
        raise UnverifiedBuild(f"refusing to ship {out / 'BOOTAA64.EFI'} ({_sha(efi)[:12]}): " + "; ".join(problems))
    return manifest


def main() -> int:
    ap = argparse.ArgumentParser(description="Decide whether target/adamant may be released.")
    ap.add_argument("--rerun", action="store_true", help="run the emulation and security suites again")
    args = ap.parse_args()
    try:
        m = require_verified_build(artifacts.OUT, local_build=True, rerun=args.rerun)
    except (UnverifiedBuild, ValueError, OSError) as exc:
        print(f"release gate: {re.sub(r'; ', chr(10) + '  ', str(exc))}", file=sys.stderr)
        return 1
    print(json.dumps({
        "releasable": True,
        "efi_sha256": m["pe_efi"]["efi_sha256"],
        **m["gate"],
        "executable_bytes": m["coverage"]["executable"],
        "suites": "run by the gate" if args.rerun else "reports bound to this image by digest",
        "host_tools": "recorded by the build; listed in toolchain/lock.json",
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
