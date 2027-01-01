#!/usr/bin/env python3
"""Offline tests for tools/toolchain.py and the choices tools/build.py makes (nothing is built).

    python3 tests/test_build_toolchain.py
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import artifacts  # noqa: E402
import build  # noqa: E402
import toolchain  # noqa: E402
import workbench  # noqa: E402


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class Tools(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self._tmp.name)
        self.good = self.program("good", "1.0")
        self.lock = {"host_tools": {toolchain.host(): {n: {"version": "v 1.0", "sha256": [sha(self.good.read_bytes())]} for n in toolchain.TOOLS}}}

    def tearDown(self):
        self._tmp.cleanup()

    def program(self, name: str, version: str) -> Path:
        path = self.dir / name
        path.write_text(f"#!/bin/sh\necho 'v {version}'\necho \"InstalledDir: $0\"\n")
        path.chmod(0o755)
        return path

    def find(self, name: str, *paths: Path, **kwargs) -> toolchain.Tool:
        with mock.patch.object(toolchain, "candidates", return_value=[str(p) for p in paths]):
            return toolchain.find(name, lock=kwargs.pop("lock", self.lock), **kwargs)

    def test_the_listed_bytes_win_wherever_they_lie(self):
        """The old search took the first path that existed: an old host that cannot prove three functions."""
        old = self.program("old", "0.9")
        tool = self.find("baifai", old, self.good)
        self.assertEqual((tool.path, tool.pinned, tool.version), (str(self.good), True, "v 1.0"))

    def test_an_unlisted_tool_is_refused(self):
        liar = self.program("liar", "1.0")
        liar.write_text(liar.read_text() + "# other bytes, same version text\n")
        for name in ("baifai", "clang", "rust-lld", "rust-objcopy"):
            with self.assertRaisesRegex(toolchain.ToolchainError, f"no {name} with a digest from toolchain/lock.json.*--unpinned-tools"):
                self.find(name, liar)
        with self.assertRaisesRegex(toolchain.ToolchainError, "found nothing"):
            self.find("clang", unpinned=True)
        with self.assertRaisesRegex(toolchain.ToolchainError, "none is listed for this platform"):
            self.find("clang", self.good, lock={"host_tools": {"plan9-mips": {}}})

    def test_a_prefix_or_other_text_is_no_pin(self):
        for digest in (sha(self.good.read_bytes())[:16], "", "*", sha(self.good.read_bytes()).upper()):
            lock = {"host_tools": {toolchain.host(): {"clang": {"version": "v 1.0", "sha256": [digest]}}}}
            with self.assertRaises(toolchain.ToolchainError):
                self.find("clang", self.good, lock=lock)

    def test_a_platform_that_lists_only_lean_builds_nothing(self) -> None:
        lock = toolchain.load_lock()
        lock["host_tools"]["linux-x86_64"] = {"lean": lock["host_tools"]["linux-x86_64"]["lean"]}
        with mock.patch.object(toolchain, "host", return_value="linux-x86_64"):
            for name in set(toolchain.TOOLS) - {"lean"}:
                with self.subTest(name=name), self.assertRaisesRegex(toolchain.ToolchainError, "none is listed for this platform"):
                    toolchain.find(name, lock=lock)

    def test_the_flag_marks_the_tool(self):
        other = self.program("other", "2.0")
        tool = self.find("clang", other, unpinned=True)
        self.assertEqual((tool.pinned, tool.version, tool.sha256), (False, "v 2.0", sha(other.read_bytes())))
        self.assertTrue(self.find("clang", other, self.good, unpinned=True).pinned)

    def test_baifai_bin_is_the_only_candidate(self):
        with mock.patch.dict(os.environ, {"BAIFAI_BIN": str(self.good)}):
            self.assertEqual(toolchain.candidates("baifai"), [str(self.good)])
        with mock.patch.dict(os.environ, {"BAIFAI_BIN": str(self.dir / "missing")}), self.assertRaises(toolchain.ToolchainError):
            toolchain.find("baifai", lock=self.lock)

    def test_a_tool_replaced_during_the_build(self):
        tool = self.find("clang", self.good)
        toolchain.recheck([tool])
        self.good.write_text("#!/bin/sh\necho changed\n")
        with self.assertRaisesRegex(toolchain.ToolchainError, "clang changed while it was in use"):
            toolchain.recheck([tool])

    def test_lean_is_its_libraries_too(self):
        lib = self.dir / "lean/lib/lean"
        (lib / "Init").mkdir(parents=True)
        (self.dir / "lean/bin").mkdir()
        lean = self.dir / "lean/bin/lean"
        lean.write_bytes(self.good.read_bytes())
        (lib / "libleanshared.dylib").write_bytes(b"kernel")
        (lib / "Init/Prelude.olean").write_bytes(b"axioms")
        self.lock["host_tools"][toolchain.host()]["lean"]["libraries_sha256"] = toolchain.lean_libraries_sha256(lean)
        self.assertTrue(self.find("lean", lean).pinned)
        for rel in ("libleanshared.dylib", "Init/Prelude.olean"):
            before = (lib / rel).read_bytes()
            (lib / rel).write_bytes(b"changed")
            with self.assertRaisesRegex(toolchain.ToolchainError, "libraries differ"):
                self.find("lean", lean)
            (lib / rel).write_bytes(before)
        (lib / "Init/Extra.olean").write_bytes(b"added")
        with self.assertRaisesRegex(toolchain.ToolchainError, "libraries differ"):
            self.find("lean", lean)

    def test_the_record_has_no_paths_and_is_judged_by_the_lock_file(self):
        entry = toolchain.identity([self.find("clang", self.good)])["clang"]
        self.assertNotIn(str(self.dir), json.dumps(entry))
        self.assertTrue(toolchain.is_pinned("clang", entry, self.lock))
        self.assertFalse(toolchain.is_pinned("clang", {**entry, "sha256": "0" * 64, "pinned": True}, self.lock))
        self.assertFalse(toolchain.is_pinned("clang", {**entry, "version": "v 9"}, self.lock))
        for junk in (None, True, {}, [], "pinned"):
            self.assertFalse(toolchain.is_pinned("clang", junk, self.lock))

    def test_only_a_listed_baifai_that_says_so_keeps_no_proof_cache(self):
        lock = toolchain.load_lock()
        linux, mac = (lock["host_tools"][h]["baifai"] for h in ("linux-x86_64", "darwin-arm64"))
        self.assertTrue(toolchain.keeps_no_proof_cache({"version": linux["version"], "sha256": linux["sha256"][0]}, lock))
        self.assertTrue(toolchain.keeps_no_proof_cache({"version": mac["version"], "sha256": mac["sha256"][0]}, lock))
        del mac["proof_cache"]                      # listed, but nothing is said about a cache
        self.assertFalse(toolchain.keeps_no_proof_cache({"version": mac["version"], "sha256": mac["sha256"][0]}, lock))
        for junk in (None, {}, {"version": linux["version"], "sha256": "0" * 64}, {"version": "baifai 9", "sha256": linux["sha256"][0]}):
            self.assertFalse(toolchain.keeps_no_proof_cache(junk, lock))

    def test_the_committed_lock_lists_every_tool_with_a_full_digest(self):
        for host, tools in toolchain.load_lock()["host_tools"].items():
            if host == "note":
                continue
            # Every platform lists every tool, so that no half of one builds an image.
            self.assertEqual(set(tools), set(toolchain.TOOLS), host)
            for name, pin in tools.items():
                self.assertTrue(pin["version"] and pin["sha256"], name)
                for digest in [*pin["sha256"], *([pin["libraries_sha256"]] if name == "lean" else [])]:
                    self.assertRegex(digest, r"\A[0-9a-f]{64}\Z")


class BuildChoices(unittest.TestCase):
    def test_update_proof_is_for_release_builds(self):
        for kwargs in ({"skip_lean": True}, {"unpinned_tools": True}):
            with self.assertRaisesRegex(ValueError, "needs a release build"):
                build.build_all(update_proof=True, **kwargs)

    def test_a_build_that_stops_early_leaves_no_old_image(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "adamant"
            out.mkdir()
            stale = [out / n for n in build.RESULTS] + [out.parent / n for n in artifacts.DISK_NAME.values()]
            for p in stale:
                p.parent.mkdir(exist_ok=True)
                p.write_bytes(b"old")
            with mock.patch.object(artifacts, "OUT", out), mock.patch.object(toolchain, "find", side_effect=toolchain.ToolchainError("no tool")):
                with self.assertRaisesRegex(toolchain.ToolchainError, "no tool"):
                    build.build_all()
            self.assertEqual([p.name for p in stale if p.exists()], [])

    def test_the_tools_see_none_of_our_environment(self):
        with mock.patch.dict(os.environ, {"CPATH": "/evil", "CCC_OVERRIDE_OPTIONS": "+-Devil", "ADAMANT_TOKEN": "secret", "AWS_SECRET_ACCESS_KEY": "secret"}):
            env = build.run_checked(["/usr/bin/env"])
        for name in ("CPATH", "CCC_OVERRIDE", "ADAMANT_TOKEN", "AWS_"):
            self.assertNotIn(name, env)

    def test_a_failing_tool_is_named_without_its_arguments(self):
        with self.assertRaisesRegex(RuntimeError, r"\Ash failed with status 3") as caught:
            build.run_checked(["/bin/sh", "-c", "exit 3", "secret-argument"])
        self.assertNotIn("secret-argument", str(caught.exception))

    def test_every_input_of_the_image_is_listed(self):
        listed = set(build.input_digests())
        for path in [*build.MODULES, *build.el0_program.SOURCES, *build.el0_program.TOOLCHAIN, *build.el0_program.OVERLAYS, *[p.relative_to(ROOT).as_posix() for p in sorted((ROOT / "metal").glob("*.bfc"))], "hal/arm64/boot.S", "hal/arm64/layout.ld", "hal/arm64/state.inc", "tools/default_fs.py", "toolchain/lock.json", "AdamantProof/OSInvariants.lean"]:
            self.assertIn(path, listed)
        for path in sorted((ROOT / "hal/arm64").iterdir()):
            self.assertIn(path.relative_to(ROOT).as_posix(), listed)
            # Taken in whole are the program, the site, the workbench and its sources, which each build makes from listed files (tools/build.py).
            taken = [line.strip() for line in path.read_bytes().splitlines() if b".incbin" in line]
            made = {"boot.S": ["program.img", "tools.img", "sources.img"], "default_site.S": ["site.img"]}.get(path.name, [])
            self.assertEqual(taken, [f'.incbin "{n}"'.encode() for n in made], "a file the list would not know")


SOURCE = "test a:\n  (assert (== 1 1))\ntest b:\n  (assert (== 1 1))\n"


class BaifaiTests(unittest.TestCase):
    def run_of(self, *names: str, success: object = True) -> dict:
        return {"success": success, "tests": [{"name": n, "status": "passed"} for n in names]}

    def test_all_declared_tests_and_all_tests_on_record(self):
        self.assertEqual(build.require_all_tests_ran(SOURCE, self.run_of("b", "a"), ["a"]), ["a", "b"])
        for run, required, why in (
            (self.run_of("a"), ["a"], "ran 1 of 2"),
            (self.run_of(), ["a"], "ran 0 of 2"),
            (self.run_of("a", "a"), ["a"], "ran 2 of 2"),
            (self.run_of("a", "b", success=1), ["a"], "failed"),
            ({"success": True, "tests": [{"name": "a", "status": "passed"}, {"name": "b", "status": "ignored"}]}, ["a"], "failed"),
            (self.run_of("a", "b"), ["a", "c"], r"no longer exist: \['c'\]"),
            (self.run_of("a", "b"), [], "the list is empty"),
        ):
            with self.subTest(why=why), self.assertRaisesRegex(RuntimeError, why):
                build.require_all_tests_ran(SOURCE, run, required)
        with self.assertRaisesRegex(RuntimeError, "declares no tests"):
            build.require_all_tests_ran("; none\n", self.run_of(), ["a"])

    def test_the_record_matches_the_suite(self):
        required = json.loads((ROOT / build.REQUIRED_TESTS).read_text())["baifai"]
        names = [t["name"] for t in [{"name": n} for n in build.re.findall(r"^test ([^\s:]+)", build.test_source(), build.re.M)]]
        self.assertEqual(sorted(names), sorted(required), "add new BAIFAI tests to tests/required_tests.json")


class SelfBuilds(unittest.TestCase):
    """Only the very same question may be answered from ADAMANT_SELF_BUILDS, and never on the Mac that releases are made on."""

    def answers(self, place: str | None, machine: tuple[str, str], *questions: tuple) -> list[bytes]:
        count = iter(range(99))
        env = {k: v for k, v in os.environ.items() if k != "ADAMANT_SELF_BUILDS"} | ({"ADAMANT_SELF_BUILDS": place} if place else {})
        with mock.patch.dict(os.environ, env, clear=True), mock.patch.object(workbench.platform, "system", return_value=machine[0]), \
             mock.patch.object(workbench.platform, "machine", return_value=machine[1]), \
             mock.patch.object(workbench.el0, "ask", lambda *_: workbench.forge.pack({"digests": b"%d" % next(count)})):
            return [workbench.again(*q)["digests"] for q in questions]

    def test_only_the_same_question_is_answered_from_before(self):
        pack = workbench.forge.pack
        first = (b"box", pack({"a": b"1"}), "release", b"site")
        others = [(b"bo", pack({"a": b"1"}), "release", b"site"), (b"box", pack({"a": b"2"}), "release", b"site"), (b"box", pack({"b": b"1"}), "release", b"site"),
                  (b"box", pack({"a": b"1"}), "development", b"site"), (b"box", pack({"a": b"1"}), "release", b"other"), (b"box", pack({"a": b"1"}), "release", b"site", ("efi",))]
        with tempfile.TemporaryDirectory() as tmp:
            place = str(Path(tmp) / "new")
            self.assertEqual(self.answers(place, ("Linux", "x86_64"), first, *others, first, *others), [b"%d" % i for i in range(7)] * 2)

    def test_a_mac_and_a_run_without_the_directory_always_ask(self):
        question = (b"box", workbench.forge.pack({"a": b"1"}), "release")
        with tempfile.TemporaryDirectory() as tmp:
            for place, machine in ((tmp, ("Darwin", "arm64")), (None, ("Linux", "x86_64"))):
                self.assertEqual(self.answers(place, machine, question, question), [b"0", b"1"])
            self.assertEqual(os.listdir(tmp), [])

    def test_a_run_that_fails_leaves_no_answer(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(os.environ, {"ADAMANT_SELF_BUILDS": tmp}), mock.patch.object(workbench.platform, "system", return_value="Linux"), \
             mock.patch.object(workbench.el0, "ask", side_effect=workbench.el0.ProgramError("no")):
            with self.assertRaises(workbench.el0.ProgramError):
                workbench.again(b"box", b"", "release")
            self.assertEqual(os.listdir(tmp), [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
