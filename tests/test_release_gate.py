#!/usr/bin/env python3
"""Offline tests for tools/release_gate.py, tools/artifacts.py and tools/suite_records.py (no AWS, no network).

    python3 tests/test_release_gate.py

The tampering tests need a release build and its disk image in target/; without them they are skipped by name. They work
on a copy.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import artifacts  # noqa: E402
import pe_efi  # noqa: E402
import release_gate  # noqa: E402
import suite_records  # noqa: E402

PAYLOAD = b"\x1f\x20\x03\xd5" * 64
EFI, DEV = (pe_efi.build_pe_efi(PAYLOAD, k) for k in (artifacts.RELEASE, artifacts.DEVELOPMENT))


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def clone(src: Path, dst: Path) -> None:
    """Copy-on-write where the file system has it: the disk image is large."""
    flags = ["-c"] if sys.platform == "darwin" else ["--reflink=auto"]
    subprocess.run(["cp", *flags, str(src), str(dst)], check=True, timeout=120)


class Marks(unittest.TestCase):
    def test_the_mark_is_in_the_bytes(self):
        self.assertEqual(artifacts.kind_of(EFI), "release")
        self.assertEqual(artifacts.kind_of(DEV), "development")
        artifacts.require_release(EFI)
        with self.assertRaisesRegex(artifacts.ArtifactError, "cannot be released"):
            artifacts.require_release(DEV)
        for bad in (b"", b"MZ", b"ELF" + EFI[3:], EFI[:0x28] + b"\1" + EFI[0x29:]):
            with self.assertRaises(artifacts.ArtifactError):
                artifacts.kind_of(bad)

    def test_the_container_check_leaves_no_room(self):
        pe_efi.verify_pe_efi(EFI, PAYLOAD)
        pe_efi.verify_pe_efi(DEV, PAYLOAD, artifacts.DEVELOPMENT)
        entry = 0x40 + 24 + 16
        for bad in (DEV, EFI + b"\0", EFI[:-1], EFI[:entry] + struct.pack("<I", 0x1004) + EFI[entry + 4 :], EFI[:0x1000] + b"\0" + EFI[0x1001:]):
            with self.assertRaises(ValueError):
                pe_efi.verify_pe_efi(bad, PAYLOAD)

    def test_a_directory_holds_one_image_under_its_own_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            with self.assertRaisesRegex(artifacts.ArtifactError, "no image"):
                artifacts.efi_path(out)
            (out / "BOOTAA64.EFI").write_bytes(DEV)  # renamed
            with self.assertRaisesRegex(artifacts.ArtifactError, "is not a release build"):
                artifacts.efi_path(out)
            (out / "BOOTAA64.EFI").write_bytes(EFI)
            self.assertEqual(artifacts.efi_path(out)[1], "release")
            (out / "BOOTAA64.DEV.EFI").write_bytes(DEV)
            with self.assertRaisesRegex(artifacts.ArtifactError, "both"):
                artifacts.efi_path(out)

    def test_an_interrupted_write_leaves_the_old_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "x"
            path.write_bytes(b"old")
            with mock.patch("os.replace", side_effect=OSError("no space")), self.assertRaises(OSError):
                artifacts.write_atomic(path, b"new")
            self.assertEqual([p.name for p in Path(tmp).iterdir()], ["x"])
            self.assertEqual(path.read_bytes(), b"old")


class PinnedDownload(unittest.TestCase):
    """What the gate asks of a manifest when the digest in the repository is the authority for the image."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.out = Path(self._tmp.name)
        self.manifest = {
            "total_proven": True,
            "baifai_functions": 121,
            "test_suites_passed": 8,
            "lean4_proof": {"lean": "leanprover/lean4:v4.37.1", "sha256": "ab" * 32, "theorems": 136, "functions": 121},
            "purity": {"c_bytes": 0, "rust_bytes": 0, "go_bytes": 0},
            "pe_efi": {"efi_sha256": sha(EFI)},
        }

    def tearDown(self):
        self._tmp.cleanup()

    def gate(self, efi: bytes = EFI, local_build: bool = False, **changes) -> dict:
        (self.out / "BOOTAA64.EFI").write_bytes(efi)
        (self.out / "build_manifest.json").write_text(json.dumps({**self.manifest, **changes}))
        return release_gate.require_verified_build(self.out, local_build=local_build)

    def refused(self, why: str, **kwargs) -> None:
        with self.assertRaisesRegex(release_gate.UnverifiedBuild, why):
            self.gate(**kwargs)

    def test_the_released_manifest_is_accepted(self):
        self.assertTrue(self.gate())

    def test_a_manifest_alone_never_passes_for_a_local_build(self):
        """The gate used to believe these statements of a manifest."""
        self.refused("host tools: .*security suite", local_build=True)

    def test_statements(self):
        proof = self.manifest["lean4_proof"]
        for why, changes in (
            ("proof was skipped", {"lean4_proof": {"skipped": True}}),
            ("proof was skipped", {"lean4_proof": None}),
            ("does not cover every BAIFAI function", {"lean4_proof": dict(proof, functions=117)}),
            ("does not cover every BAIFAI function", {"lean4_proof": dict(proof, theorems=121)}),
            ("strict totality was not proven", {"total_proven": False}),
            ("strict totality was not proven", {"total_proven": "true"}),
            ("strict totality was not proven", {"total_proven": 1}),
            ("no BAIFAI test ran", {"test_suites_passed": 0}),
            ("no BAIFAI test ran", {"test_suites_passed": True}),
            ("not pure", {"purity": {"c_bytes": 0, "rust_bytes": 12, "go_bytes": 0}}),
            ("not pure", {"purity": {"c_bytes": 0, "rust_bytes": 0}}),
            ("not pure", {"purity": {"c_bytes": False, "rust_bytes": 0, "go_bytes": 0}}),
            ("not the image", {"pe_efi": {"efi_sha256": "0" * 64}}),
            ("development build", {"build": "development"}),
        ):
            for local in (False, True):
                with self.subTest(why=why, local=local):
                    self.refused(why, local_build=local, **changes)

    def test_a_development_image_is_refused_under_any_name(self):
        self.refused("this is a development build", efi=DEV, pe_efi={"efi_sha256": sha(DEV)})
        (self.out / "BOOTAA64.DEV.EFI").write_bytes(DEV)
        self.refused("holds a development build")

    def test_missing_files(self):
        with self.assertRaisesRegex(release_gate.UnverifiedBuild, "is missing"):
            release_gate.require_verified_build(self.out, local_build=False)


class SuiteRecords(unittest.TestCase):
    """The security suite cannot shrink, be skipped or be about something else without the gate noticing."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        (self.root / "tests/security").mkdir(parents=True)
        (self.root / "tools").mkdir()
        self.suite("def test_a(): pass\ndef test_b(): pass\n")
        self.require(["test_x::test_a", "test_x::test_b"])
        self.report = self.make(test_a="passed", test_b="passed")

    def tearDown(self):
        self._tmp.cleanup()

    def suite(self, text: str) -> None:
        (self.root / "tests/security/test_x.py").write_text(text)

    def require(self, names: list, skip: dict | None = None) -> None:
        (self.root / suite_records.REQUIRED).write_text(json.dumps({"baifai": ["t"], "security": names, "security_may_skip": {"unicorn": skip} if skip else {}}))

    def make(self, backend: str = "unicorn", **results) -> dict:
        return suite_records.make(self.root, EFI, b"for tests", "d" * 64, backend, {f"test_x::{n}": (r, "why" if r == "skipped" else "") for n, r in results.items()}, ["test_x::test_b"])

    def problems(self, report: object = None, efi: bytes = EFI, disk: str = "d" * 64, backend: str = "unicorn", for_tests: bytes | None = b"for tests") -> str:
        return "; ".join(suite_records.problems(self.root, self.report if report is None else report, backend=backend, efi_sha256=sha(efi), disk_sha256=disk,
                                                test_image_sha256=sha(for_tests) if for_tests is not None else None))

    def test_a_complete_run_passes(self):
        self.assertEqual(self.problems(), "")

    def test_no_result_is_not_a_pass(self):
        for nothing in ({}, [], "passed", {"schema": 1, "verified": True}, {"schema": 2, "verified": True}, {"verified": True, "efi_sha256": sha(EFI)}):
            self.assertIn("no readable report", self.problems(nothing))
        self.assertFalse(self.make()["verified"])
        self.assertIn("covers 0 tests, the suite has 2", self.problems({**self.make(), "verified": True}))

    def test_another_image_or_disk(self):
        self.assertIn("another image", self.problems(efi=DEV))
        self.assertIn("another disk image", self.problems(disk="e" * 64))
        self.assertIn("another image for tests", self.problems(for_tests=b"another"))
        self.assertIn("another image for tests", self.problems(for_tests=None))

    def test_the_report_says_which_tests_looked_into_the_program(self):
        self.assertEqual({n: t.get("image") for n, t in self.report["tests"].items()}, {"test_x::test_a": None, "test_x::test_b": "tests"})

    def test_a_failure_is_found_whatever_the_summary_says(self):
        report = self.make(test_a="passed", test_b="failed")
        self.assertFalse(report["verified"])
        self.assertIn("failed: test_x::test_b", self.problems({**report, "verified": True, "counts": {"passed": 2}}))
        report["tests"]["test_x::test_b"] = {"result": "ok"}
        self.assertIn("failed: test_x::test_b", self.problems({**report, "verified": True}))

    def test_a_partial_run(self):
        report = self.make(test_a="passed")
        self.assertFalse(report["verified"])
        self.assertIn("covers 1 tests", self.problems({**report, "verified": True}))

    def test_deleted_tests(self):
        self.suite("def test_a(): pass\n")
        self.assertIn("no longer exist: test_x::test_b", self.problems(self.make(test_a="passed")))

    def test_an_empty_record(self):
        self.require([])
        self.assertIn("not empty", self.problems())

    def test_a_new_test_must_be_recorded(self):
        self.suite("def test_a(): pass\ndef test_b(): pass\ndef test_c(): pass\n")
        report = self.make(test_a="passed", test_b="passed", test_c="passed")
        self.assertIn("not on record", self.problems(report))
        self.assertEqual(suite_records.record(self.root, {n: (t["result"], "") for n, t in report["tests"].items()}, "unicorn"), ["test_x::test_c"])
        self.assertEqual(self.problems(report), "")

    def test_recording_never_removes(self):
        suite_records.record(self.root, {"test_x::test_a": ("passed", "")}, "hvf")
        self.assertEqual(suite_records.load_required(self.root)["security"], ["test_x::test_a", "test_x::test_b"])
        for results in ({}, {"test_x::test_a": ("failed", "")}):
            with self.assertRaises(suite_records.SuiteError):
                suite_records.record(self.root, results, "hvf")

    def test_a_skip_needs_permission_and_is_named(self):
        report = self.make(test_a="passed", test_b="skipped")
        self.assertIn("skipped without permission", self.problems(report))
        self.require(["test_x::test_a", "test_x::test_b"], {"test_x::test_b": "needs HVF"})
        self.assertEqual(self.problems(report), "")
        self.assertEqual(suite_records.skipped(report), {"test_x::test_b": "why"})
        # The permission is for one backend only.
        self.assertIn("skipped without permission", self.problems(self.make("hvf", test_a="passed", test_b="skipped"), backend="hvf"))

    def test_a_skip_is_not_a_pass(self):
        unicorn, hvf = self.make(test_a="passed", test_b="skipped"), self.make("hvf", test_a="passed", test_b="passed")
        self.assertEqual(unicorn["counts"], {"passed": 1, "failed": 0, "skipped": 1})
        self.assertEqual(suite_records.passed_nowhere({"unicorn": unicorn}), ["test_x::test_b"])
        self.assertEqual(suite_records.passed_nowhere({"unicorn": unicorn, "hvf": hvf}), [])
        self.assertEqual(suite_records.passed_nowhere({"unicorn": unicorn, "hvf": self.make("hvf", test_a="failed", test_b="skipped")}), ["test_x::test_b"])

    def test_one_backend_does_not_stand_in_for_the_other(self):
        self.assertIn("not of the hvf backend", self.problems(backend="hvf"))
        self.assertEqual(suite_records.wanted_backends()[0], "unicorn")
        with mock.patch.object(suite_records.platform, "system", return_value="Linux"):
            self.assertEqual(suite_records.wanted_backends(), ["unicorn"])

    def test_changed_test_sources(self):
        self.suite("def test_a(): return\ndef test_b(): pass\n")
        self.assertIn("changed after the report", self.problems())

    def test_a_test_hidden_by_its_own_name(self):
        self.suite("def test_a(): assert False\ndef test_a(): pass\n")
        with self.assertRaisesRegex(suite_records.SuiteError, "defined twice"):
            suite_records.discover(self.root)


class SuiteFailures(unittest.TestCase):
    """A failed suite is hours of work on GitHub, and what the gate says about it is all that is left there."""

    def gate(self, suite: str, backends: list[str]) -> tuple[str, list[str]]:
        """(why the gate stops, or nothing; the arguments of the security suite), with `suite` in the place of that suite"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools").mkdir()
            (root / "tests/security").mkdir(parents=True)
            (root / "tools/check_emulation.py").write_text("")
            (root / "tests/security/run.py").write_text(f"import sys; from pathlib import Path\nPath({str(root / 'arguments')!r}).write_text(' '.join(sys.argv[1:]))\n{suite}")
            why = ""
            with mock.patch.object(suite_records, "wanted_backends", lambda: backends):
                try:
                    release_gate.run_suites(root, True)
                except release_gate.UnverifiedBuild as exc:
                    why = str(exc)
            return why, (root / "arguments").read_text().split()

    def test_every_test_that_failed_is_named_with_its_reason(self):
        passed = "for i in range(300): print(f'ok     35.3s  test_storage::test_{i}_with_a_name_of_some_length')\n"
        suite = (f"{passed}print('FAIL   1.0s  test_a::test_first\\n      Traceback\\n      AssertionError: the first reason')\n{passed}"
                 f"print('FAIL   2.0s  test_b::test_second\\n      the second reason')\n{passed}print('unicorn: 900 passed, 2 failed, 0 skipped')\nsys.exit(1)")
        why, _ = self.gate(suite, ["unicorn"])
        first, second, count = "FAIL   1.0s  test_a::test_first", "FAIL   2.0s  test_b::test_second", "unicorn: 900 passed, 2 failed, 0 skipped"
        self.assertEqual(why.splitlines()[1:], [first, second, count, first, "      Traceback", "      AssertionError: the first reason", second, "      the second reason"])

    def test_reasons_without_end_hide_no_name(self):
        suite = "for i in range(400): print(f'FAIL   1.0s  test_a::test_{i}_\\n' + '      why ' * 100)\nprint('the count')\nsys.exit(1)"
        why, _ = self.gate(suite, ["unicorn"])
        self.assertEqual([i for i in range(400) if f"test_a::test_{i}_" not in why], [])
        self.assertLess(len(why), 90_000)

    def test_a_suite_that_names_no_test_shows_its_end(self):
        why, _ = self.gate("print('x' * 9000 + 'the image changed while the tests ran')\nsys.exit(1)", ["unicorn"])
        self.assertTrue(why.endswith("the image changed while the tests ran\n") and len(why) < 3200, why[-200:])

    def test_unicorn_alone_uses_the_processors_that_are_there(self):
        for count, want in ((1, "2"), (4, "4"), (64, "4")):
            with mock.patch.object(release_gate.os, "cpu_count", lambda count=count: count):
                self.assertEqual(self.gate("", ["unicorn"]), ("", ["-j", want]))
        self.assertEqual(self.gate("", ["unicorn", "hvf"]), ("", []))


class TamperedBuild(unittest.TestCase):
    """Each edit of a real build is refused. The manifest is adjusted to the edit where an attacker would do so."""

    @classmethod
    def setUpClass(cls):
        out = ROOT / "target/adamant"
        try:
            manifest = json.loads((out / "build_manifest.json").read_text())
            usable = manifest["build"] == "release" and artifacts.disk_path()[1] == "release" and manifest["inputs"] == release_gate.build.input_digests()
        except (OSError, KeyError, ValueError, artifacts.ArtifactError):
            usable = False
        if not usable:
            raise unittest.SkipTest("target/ has no release build and disk image of these sources (tools/build.py, tools/disk.py)")
        cls._tmp = tempfile.TemporaryDirectory(dir=ROOT / "target")
        cls.root = Path(cls._tmp.name)
        for name in ("kernel", "fs", "db", "crypto", "net", "services", "hal", "tests", "tools", "proof", "AdamantProof", "toolchain", "docs", "paper", "cloud", "wasm", "bare", "box", "forge", "metal"):
            shutil.copytree(ROOT / name, cls.root / name, ignore=shutil.ignore_patterns("__pycache__"))
        for name in ("LICENSE", "README.md", "TLDR.md", "llms-install.md", "server.json", "glama.json"):
            shutil.copy(ROOT / name, cls.root)
        cls.out = cls.root / "target/adamant"
        cls.out.mkdir(parents=True)
        for p in out.iterdir():
            if p.is_file() and p.name != "esp_fat32.img" and not p.name.startswith("."):
                shutil.copy(p, cls.out)
        shutil.copytree(out / artifacts.TESTS, cls.out / artifacts.TESTS)
        cls.raw = cls.root / "target" / artifacts.DISK_NAME[artifacts.RELEASE]
        clone(artifacts.disk_path()[0], cls.raw)
        # The image comparison is slow; only the disk test needs the real one.
        cls.want_disk = cls.raw.read_bytes()
        cls.want_program = ((cls.out / "program.img").read_bytes(), (cls.out / artifacts.TESTS / "program.img").read_bytes(), manifest["program"])
        cls.want_tools = {n: (cls.out / n).read_bytes() for n in ("forge.img", "box.img", "tools.img", "sources.img", "metal.img", "metal.S")}
        # Reports as the suites write them, so that this file does not depend on when the suites last ran.
        required = suite_records.load_required(cls.root)
        efi = (cls.out / "BOOTAA64.EFI").read_bytes()
        for backend in suite_records.wanted_backends():
            may = required["security_may_skip"].get(backend, {})
            results = {n: ("skipped", may[n]) if n in may else ("passed", "") for n in suite_records.discover(cls.root)}
            report = suite_records.make(cls.root, efi, (cls.out / artifacts.TESTS / artifacts.EFI_NAME[artifacts.DEVELOPMENT]).read_bytes(), sha(cls.want_disk), backend, results, [])
            (cls.out / suite_records.report_name("security", backend)).write_text(json.dumps(report, indent=2))
            emulation = {"verified": True, "efi_sha256": sha(efi), "backend": backend}
            (cls.out / suite_records.report_name("emulation", backend)).write_text(json.dumps(emulation, indent=2))
        cls.manifest = manifest

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def gate(self, real_lean: bool = False, real_disk: bool = False, real_program: bool = False, real_tools: bool = False) -> dict:
        proof = {k: v for k, v in self.manifest["lean4_proof"].items() if not k.startswith("committed")}
        with mock.patch.object(release_gate, "check_lean", release_gate.check_lean if real_lean else lambda *a: (proof, self.manifest["os_invariants"])), \
             mock.patch.object(release_gate, "check_program", release_gate.check_program if real_program else lambda *a: self.want_program), \
             mock.patch.object(release_gate, "check_tools", release_gate.check_tools if real_tools else lambda *a: self.want_tools), \
             mock.patch.object(release_gate, "made_again", release_gate.made_again if real_tools else lambda *a: {"efi": self.manifest["pe_efi"]["efi_sha256"]}), \
             mock.patch.object(release_gate.disk, "disk_bytes", release_gate.disk.disk_bytes if real_disk else lambda *a: self.want_disk), \
             mock.patch.object(release_gate.disk, "esp_bytes", release_gate.disk.esp_bytes if real_disk else lambda efi: b""):
            return release_gate.require_verified_build(self.out, local_build=True, root=self.root)

    def edited(self, rel: str, edit, why: str, *, manifest=None, **kwargs) -> None:
        path, m = self.root / rel, self.out / "build_manifest.json"
        before, m_before = path.read_bytes(), m.read_bytes()
        try:
            if edit is None:
                path.unlink()
            else:
                path.write_bytes(edit(before))
            if manifest:
                changed = json.loads(m.read_bytes())
                manifest(changed)
                m.write_text(json.dumps(changed))
            with self.assertRaisesRegex(release_gate.UnverifiedBuild, why):
                self.gate(**kwargs)
        finally:
            path.write_bytes(before)
            m.write_bytes(m_before)

    def manifest_vma(self) -> int:
        return int(self.manifest["translation_validation"]["kernel_vma"], 16)

    def manifest_edit(self, change, why: str) -> None:
        self.edited("target/adamant/build_manifest.json", lambda b: b, why, manifest=change)

    def test_the_untouched_build_passes_with_lean_and_disk(self):
        try:
            suite = self.gate(real_lean=True, real_disk=True, real_program=True, real_tools=True)["gate"]["security_suite"]
            self.assertEqual(suite["backends"], sorted(suite_records.wanted_backends()))
        except release_gate.UnverifiedBuild as exc:
            if "no lean with a digest" in str(exc):
                self.skipTest(str(exc)[:200])
            raise

    def test_evidence(self):
        flip = lambda at: lambda b: b[:at] + bytes([b[at] ^ 1]) + b[at + 1 :]  # noqa: E731
        self.edited("target/adamant/adamant.total.bf", flip(-40), "module:")
        self.edited("target/adamant/adamant.total.bf", lambda b: b[:-1], "module:")
        self.edited("target/adamant/adamant.total.bf", None, "module:")
        self.edited("target/adamant/proof.json", lambda b: b'{"success": true, "total_proven": true}', "module:")

        def edit(change):
            def run(raw: bytes) -> bytes:
                report = json.loads(raw)
                change(report)
                return json.dumps(report).encode()
            return run

        self.edited("target/adamant/proof.json", edit(lambda r: r["verification"].pop()), "one certificate per function")
        # Also from a host that keeps no cache (toolchain/lock.json): a cache that a report states has to be empty.
        self.edited("target/adamant/proof.json", edit(lambda r: r.update(cache={"hits": 1, "invalidated": 0, "misses": r["nodes"] - 1})), "came from a cache")
        self.edited("target/adamant/proof.json", edit(lambda r: r["guest"].update(compiler_sha256="0" * 64)), "another guest compiler")

        def swap(r):
            a, b = r["verification"][:2]
            a["node_id"], b["node_id"] = b["node_id"], a["node_id"]
        self.edited("target/adamant/proof.json", edit(swap), "belongs to another function")

    def test_a_source_change_after_the_build(self):
        self.edited("kernel/capabilities.bfc", lambda b: b + b"\n; x\n", "sources: changed since the build: kernel/capabilities.bfc")
        self.edited("hal/arm64/tls13.S", lambda b: b + b"\n", "changed since the build: hal/arm64/tls13.S")
        self.edited("wasm/tools.bfc", lambda b: b + b"\n", "changed since the build: wasm/tools.bfc")
        self.edited("toolchain/rebuilt.bf", lambda b: b + b"\0", "is not the file toolchain/lock.json lists")

    def test_machine_code(self):
        """One changed instruction, in the image, the raw binary and the ELF file, with the manifest following."""
        elf, image = (self.out / "adamant.elf").read_bytes(), (self.out / "adamant.bin").read_bytes()
        for where, why in ((self.manifest_vma() - 0x1000 + 400, "code:"), (0x300, "coverage: coverage in build_manifest")):
            old = image[where : where + 4]
            new = struct.pack("<I", struct.unpack("<I", old)[0] ^ (1 << 5))
            at = elf.index(image[where - 64 : where + 64]) + 64
            bad = image[:where] + new + image[where + 4 :]
            efi = pe_efi.build_pe_efi(bad)
            saved = {n: (self.out / n).read_bytes() for n in ("adamant.elf", "adamant.bin", "BOOTAA64.EFI")}
            try:
                (self.out / "adamant.elf").write_bytes(elf[:at] + new + elf[at + 4 :])
                (self.out / "adamant.bin").write_bytes(bad)
                (self.out / "BOOTAA64.EFI").write_bytes(efi)
                self.manifest_edit(lambda m: m.update(pe_efi=pe_efi.verify_pe_efi(efi, bad)), why)
            finally:
                for n, data in saved.items():
                    (self.out / n).write_bytes(data)

    def test_the_program(self):
        flip = lambda b: b[:-9] + bytes([b[-9] ^ 1]) + b[-8:]  # noqa: E731
        self.edited("target/adamant/program.img", flip, "program: program.img is not what the sources")
        self.edited("target/adamant/tests/program.img", flip, "program: the program for the tests is not")
        self.edited("target/adamant/tests/BOOTAA64.DEV.EFI", flip, "security suite: the image for the tests is not the one of this build")
        self.manifest_edit(lambda m: m["program"].update(proven=True), "program: program in build_manifest.json")
        self.manifest_edit(lambda m: m["test_image"].update(efi_sha256="0" * 64), "the image for the tests is not the one of this build")

    def test_the_tools_and_sources_in_the_image(self):
        flip = lambda b: b[:-9] + bytes([b[-9] ^ 1]) + b[-8:]  # noqa: E731
        for name in ("forge.img", "box.img", "tools.img", "sources.img", "metal.img", "metal.S"):
            self.edited(f"target/adamant/{name}", flip, f"tools in the image: {name} is not what the sources give")
        self.manifest_edit(lambda m: m["workbench"].update(makes_the_image_again=False), "tools in the image: workbench in build_manifest.json")
        self.manifest_edit(lambda m: m["supervisor"].update(image_sha256="0" * 64), "tools in the image: supervisor in build_manifest.json")
        self.manifest_edit(lambda m: m["forge"].update(image_sha256="0" * 64), "tools in the image: forge in build_manifest.json")
        with mock.patch.object(release_gate, "made_again", lambda *a: {"efi": "0" * 64}):
            with self.assertRaisesRegex(release_gate.UnverifiedBuild, "make another image of the sources"), \
                 mock.patch.object(release_gate, "check_tools", lambda *a: self.want_tools), \
                 mock.patch.object(release_gate, "check_program", lambda *a: self.want_program), \
                 mock.patch.object(release_gate, "check_lean", lambda *a: ({k: v for k, v in self.manifest["lean4_proof"].items() if not k.startswith("committed")}, self.manifest["os_invariants"])):
                release_gate.require_verified_build(self.out, local_build=True, root=self.root)

    def test_the_lean_file_is_the_one_for_these_bytes(self):
        self.edited("AdamantProof/Arm64Verified.lean", lambda b: b + b"\n", "is not the Lean proof of this image")
        self.edited("AdamantProof/offsets.json", lambda b: json.dumps({k: v + 4 for k, v in json.loads(b).items()}).encode(), "is not of this image")
        self.manifest_edit(lambda m: m["lean4_proof"].update(theorems=m["lean4_proof"]["theorems"] - 1), "lean: lean4_proof")
        self.manifest_edit(lambda m: m["os_invariants"].update(bridge_theorems=m["os_invariants"]["bridge_theorems"] - 1), "lean: os_invariants")

    def test_claims_above_the_coverage(self):
        self.manifest_edit(lambda m: m["coverage"]["executable"].update(proven_bytes=m["coverage"]["executable"]["bytes"], trusted_bytes=0), "coverage:")
        self.edited("proof/build_record.json", lambda b: b.replace(b'"executable_bytes_trusted": ', b'"executable_bytes_trusted": 1'), "build record: .*describes another build")
        self.manifest_edit(lambda m: m["coverage"]["functions"][0].update(status="proven"), "coverage:")
        self.edited("README.md", lambda b: b + b"\nAdamant is a formally verified operating system.\n", "public claims: README.md: claims more")

    def test_tools(self):
        self.manifest_edit(lambda m: m["host_toolchain"]["clang"].update(sha256="0" * 64), "not listed in toolchain/lock.json: clang")
        self.manifest_edit(lambda m: m["host_toolchain"]["lean"].update(libraries_sha256="0" * 64), "not listed in toolchain/lock.json: lean")
        self.manifest_edit(lambda m: m["host_toolchain"].pop("baifai"), "does not name every host tool")
        self.manifest_edit(lambda m: m.pop("host_toolchain"), "does not name every host tool")
        self.manifest_edit(lambda m: m.update(development_reasons=["x"]), "reasons for a development build")

    def test_tests_and_reports(self):
        self.manifest_edit(lambda m: m.update(baifai_tests=[]), "BAIFAI tests:")
        self.manifest_edit(lambda m: m.update(test_suites_passed=1), "BAIFAI tests:")
        self.edited("tests/required_tests.json", lambda b: b.replace(b'"baifai": [', b'"baifai": ["one_more",'), "no longer exist: one_more")
        for backend in suite_records.wanted_backends():
            security, emulation = (f"target/adamant/{n}_report.{backend}.json" for n in ("security", "emulation"))
            self.edited(security, None, f"the security suite did not run on {backend}")
            missing = f"no passing emulation report for this BOOTAA64.EFI on {backend}"
            self.edited(emulation, None, missing)
            self.edited(emulation, lambda b: b'{"verified": true}', missing)
            self.edited(emulation, lambda b: b.replace(b'"verified": true', b'"verified": 1'), missing)
            self.edited(emulation, lambda b, w=backend: b.replace(f'"backend": "{w}"'.encode(), b'"backend": "other"'), missing)
        self.edited("tests/security/harness.py", lambda b: b + b"\n", "changed after the report was written")

    def test_a_site_report_does_not_stand_in_for_the_default_suite(self):
        report = self.out / "emulation_report.unicorn.json"
        site = self.out / "site_emulation_report.unicorn.json"
        shutil.copy(report, site)
        try:
            self.edited("target/adamant/emulation_report.unicorn.json", None, "tools/check_emulation.py")
        finally:
            site.unlink()

    def test_pages(self):
        self.manifest_edit(lambda m: m["factory_merkle_cow"].update(merkle_root_sha256="0" * 64), "content:")

    def test_disk(self):
        name = f"target/{artifacts.DISK_NAME[artifacts.RELEASE]}"
        self.edited(name, None, "disk image:", real_disk=True)
        for at in (512 * 0x22000 + 7, 512 * 2048 + 600):  # the second ring, the boot partition
            self.edited(name, lambda b, at=at: b[:at] + bytes([b[at] ^ 1]) + b[at + 1 :], "disk image is not the one", real_disk=True)

    def test_every_report_the_gate_reads_is_written_by_the_suite_it_names(self):
        for name, suite in release_gate.EMULATION_REPORTS.items():
            self.assertIn(f'(OUT / f"{name}_report.{{sim.backend}}.json").write_text(', (ROOT / suite).read_text())


if __name__ == "__main__":
    unittest.main(verbosity=2)
