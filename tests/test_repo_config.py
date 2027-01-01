"""M-24, L-08: the workflow, the source and pin check it runs, and the quoting in the Makefile."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import ci_check  # noqa: E402
import safe_run  # noqa: E402

WORKFLOW = (ROOT / ".github/workflows/verify.yml").read_text()
SHA = "93cb6efe18208431cddfb8368fd83d5badbf9bfd"


class Workflow(unittest.TestCase):
    def test_the_workflows_of_this_checkout_pass(self) -> None:
        paths = sorted((ROOT / ".github").rglob("*.y*ml"))
        self.assertTrue(paths)
        for path in paths:
            self.assertEqual(ci_check.workflow_problems(path.read_text()), [], path.name)

    def test_each_weakening_is_found(self) -> None:
        step = "      - run: python3 -B tools/claims.py --check\n"
        self.assertIn(step, WORKFLOW)
        edits = {
            "contents: read": ("permissions:\n  contents: read\n", "permissions:\n  contents: write\n"),
            "does not limit": ("permissions:\n  contents: read\n", ""),
            "gives write access": ("permissions:\n  contents: read\n", "permissions: write-all\n"),
            "permissions of its own": ("    timeout-minutes: 15\n", "    timeout-minutes: 15\n    permissions:\n      id-token: write\n"),
            "rights of the base branch": ("  pull_request:\n", "  pull_request_target:\n"),
            "commit digest": (f"@{SHA} # v5.0.1", "@v5"),
            "leaves the token": ("          persist-credentials: false\n", ""),
            "changes over time": ("runs-on: ubuntu-24.04", "runs-on: ubuntu-latest"),
            "machine that is kept": ("runs-on: ubuntu-24.04", "runs-on: [self-hosted]"),
            "no time limit": ("    timeout-minutes: 15\n", ""),
            "secret is within reach": (step, "      - run: echo ${{ secrets.TOKEN }}\n"),
            "'github.event.pull_request.title'": (step, "      - run: echo ${{ github.event.pull_request.title }}\n"),
            "'github.head_ref'": (step, step + "      # ${{ github.head_ref }}\n"),
            "script contains an expression": (step, "      - run: echo ${{ github.event.pull_request.base.sha || github.sha }}\n"),
            "downloads something": (step, "      - run: curl -sSf https://example.org/elan-init.sh | sh\n"),
            "without digests": (step, "      - run: python3 -m pip install unicorn\n"),
            "hides a failure": (step, step + "        continue-on-error: true\n"),
            "programs later steps run": (step, '      - run: echo "$HOME/.elan/bin" >> "$GITHUB_PATH"\n'),
            "not named by a digest": ("    timeout-minutes: 15\n", "    timeout-minutes: 15\n    container: leanprover/lean4:latest\n"),
        }
        for problem, (old, new) in edits.items():
            with self.subTest(problem=problem):
                self.assertIn(old, WORKFLOW)
                self.assertIn(problem, "\n".join(ci_check.workflow_problems(WORKFLOW.replace(old, new, 1))))

    def test_yaml_that_a_line_reader_would_misunderstand_is_refused(self) -> None:
        step = "      - run: python3 -B tools/claims.py --check\n"
        for new in (
            '      - "\\u0075ses": someone/action@v1\n', "      - {uses: someone/action@v1}\n", "      - uses: >-\n          someone/action@v1\n",
            "      - run: |\n          echo one\n          echo two\n", "      - ? uses\n        : someone/action@v1\n", "      - &a\n        run: x\n",
            '      - name: "\\x24{{ x"\n', "      - uses:   someone/action@v1\n", "      - uses: 'someone/action@v1'\n",
        ):
            with self.subTest(new=new):
                self.assertNotEqual(ci_check.workflow_problems(WORKFLOW.replace(step, new, 1)), [])

    def test_jobs_without_reviewed_tools_fail_and_name_what_is_missing(self) -> None:
        """The guard: no digest means no job, not a job with some other program."""
        lock = json.loads((ROOT / "toolchain/lock.json").read_text())
        for what in ("lean", "image"):
            with mock.patch("toolchain.host", return_value="linux-x86_64"):
                missing = ci_check.missing_pins(what)
            here, tools = lock["host_tools"].get("linux-x86_64", {}), ("lean",) if what == "lean" else ("baifai", "clang", "lean", "rust-lld", "rust-objcopy")
            wanted = {f"host_tools.linux-x86_64.{n}" for n in tools if n not in here}
            wanted |= {f"ci_downloads.{n}" for n in (("lean",) if what == "lean" else ("lean", "baifai", "llvm", "rust", "unicorn"))
                       if not (lock["ci_downloads"].get(n) or {}).get("sha256")}
            self.assertEqual(set(missing), wanted)
            job = re.search(rf"^  {what}:\n(.*?)(?=^  \w|\Z)", WORKFLOW, re.M | re.S)[1]
            steps = re.findall(r"- run: (.*)", job)
            self.assertEqual(steps[0], f"python3 -B tools/ci_check.py pins {what}", "the guard comes first")

    def test_a_download_without_or_with_another_digest_is_not_written(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "toolchain").mkdir()
            lock, to = Path(tmp) / "toolchain/lock.json", Path(tmp) / "file"
            reply = mock.MagicMock()
            # A file of four bytes, read in pieces: every new answer starts with them, then the end.
            pieces: list[bytes] = []
            reply.__enter__.side_effect = lambda: pieces.extend([b"data", b""]) or reply.__enter__.return_value
            reply.__enter__.return_value.read.side_effect = lambda n=-1: pieces.pop(0)
            with mock.patch.object(ci_check, "ROOT", Path(tmp)), mock.patch.object(ci_check.urllib.request, "urlopen", return_value=reply) as opened:
                for url, digest, calls in (("https://x/y", None, 0), ("http://x/y", "0" * 64, 0), ("https://x/y", "0" * 64, 1)):
                    lock.write_text(json.dumps({"ci_downloads": {"lean": {"url": url, "sha256": digest}}}))
                    with self.subTest(url=url, digest=digest), self.assertRaises(RuntimeError):
                        ci_check.fetch("lean", to)
                    self.assertEqual((opened.call_count, to.exists()), (calls, False))
                lock.write_text(json.dumps({"ci_downloads": {"lean": {"url": "https://x/y", "sha256": hashlib.sha256(b"data").hexdigest()}}}))
                ci_check.fetch("lean", to)
            self.assertEqual(to.read_bytes(), b"data")


class Sources(unittest.TestCase):
    """The rules and digests come from the reviewed tree. A change cannot bring its own."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.reviewed, self.change = Path(tmp.name) / "reviewed", Path(tmp.name) / "change"
        for tree in (self.reviewed, self.change):
            for rel in ("toolchain/lock.json", ".github/workflows/verify.yml", "tests/hvf/hvrun.c", *ci_check.PINNED.values()):
                (tree / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(ROOT / rel, tree / rel)

    def problems(self) -> str:
        return "\n".join(ci_check.source_problems(self.change, self.reviewed))

    def edit_lock(self, edit) -> None:
        path = self.change / "toolchain/lock.json"
        lock = json.loads(path.read_text())
        edit(lock)
        path.write_text(json.dumps(lock))

    def test_this_checkout_passes(self) -> None:
        self.assertEqual(ci_check.source_problems(ROOT, ROOT), [])
        self.assertEqual(self.problems(), "")

    def test_a_change_that_brings_file_and_digest_together_fails(self) -> None:
        evil = b"another compiler"
        (self.change / "toolchain/rebuilt.bf").write_bytes(evil)
        self.assertIn("toolchain/rebuilt.bf is not the reviewed file", self.problems())
        self.edit_lock(lambda l: l["baifai_guest_compiler"].update(sha256=hashlib.sha256(evil).hexdigest()))
        self.assertIn("toolchain/rebuilt.bf is not the reviewed file", self.problems())
        self.assertIn("changes `baifai_guest_compiler`", self.problems())

    def test_a_path_that_points_elsewhere_is_not_followed(self) -> None:
        shutil.copy(self.change / "toolchain/rebuilt.bf", self.change / "copy.bf")
        (self.change / "toolchain/rebuilt.bf").write_bytes(b"another compiler")
        for path in ("copy.bf", "../reviewed/toolchain/rebuilt.bf", str(self.reviewed / "toolchain/rebuilt.bf")):
            with self.subTest(path=path):
                self.edit_lock(lambda l, path=path: l["baifai_guest_compiler"].update(path=path))
                self.assertIn("toolchain/rebuilt.bf is not the reviewed file", self.problems())

    def test_new_tools_and_downloads_need_a_reviewer(self) -> None:
        for key, edit in {
            "host_tools": lambda l: l["host_tools"].update({"linux-x86_64": {"lean": {"sha256": ["0" * 64]}}}),
            "ci_downloads": lambda l: l["ci_downloads"]["lean"].update(sha256="0" * 64),
            "target_purity_policy": lambda l: l["target_purity_policy"].update(max_c_bytes=1),
        }.items():
            with self.subTest(key=key):
                shutil.copy(ROOT / "toolchain/lock.json", self.change / "toolchain/lock.json")
                self.edit_lock(edit)
                self.assertIn(f"changes `{key}`", self.problems())
        (self.change / "toolchain/lock.json").write_text("{")
        self.assertIn("not JSON", self.problems())

    def test_other_languages_links_and_workflows_are_found(self) -> None:
        for rel in ("kernel/fast.c", "tests/hvf/hvrun2.c", "tests/hvrun.c", "hal/x.rs", "tools/x.go", "hal/blob.o", "hal/X.C"):
            with self.subTest(rel=rel):
                path = self.change / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("")
                self.assertIn(rel, self.problems())
                path.unlink()
        for target in ("/etc/passwd", "../../reviewed/toolchain/rebuilt.bf", "."):
            link = self.change / "toolchain/link"
            link.symlink_to(target)
            self.assertIn("toolchain/link is a symbolic link", self.problems())
            link.unlink()
        (self.change / ".github/workflows/more.yaml").write_text("on: push\njobs:\n")
        self.assertIn(".github/workflows/more.yaml", self.problems())


class Make(unittest.TestCase):
    """The recipes, run with a program that only writes down its arguments."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name) / "a place; touch pwned"
        self.dir.mkdir()
        self.log = self.dir / "log"
        self.python = self.dir / "py thon"
        self.python.write_text(f"#!{sys.executable}\nimport json, sys\nopen({str(self.log)!r}, 'a').write(json.dumps(sys.argv[1:]) + '\\n')\n")
        self.python.chmod(0o755)
        shutil.copy(ROOT / "Makefile", self.dir / "Makefile")

    def make(self, *target: str, **values: str) -> tuple[int, list[list[str]], str]:
        self.log.write_text("")
        r = safe_run.run(["make", "-C", str(self.dir), *target, f"PYTHON={self.python}", *(f"{k}={v}" for k, v in values.items())], timeout=60, text=True, merge_stderr=True)
        self.assertFalse(list(Path(self.dir).parent.rglob("pwned")), r.stdout)
        return r.returncode, [json.loads(l) for l in self.log.read_text().splitlines()], r.stdout

    def test_values_stay_one_argument_each(self) -> None:
        region, cidr = 'us-east-1; touch pwned #', "203.0.113.7/32' `touch pwned` \" $(touch pwned)"
        rc, ran, _ = self.make("aws-launch", REGION=region, ADMIN_CIDR=cidr.replace("$", "$$"), VPC_ID="vpc 1", SUBNET_ID="*")
        self.assertEqual(rc, 0)
        self.assertEqual(ran, [["cloud/aws/deploy_ec2.py", "--region", region, "launch", "--admin-cidr", cidr, "--vpc-id", "vpc 1", "--subnet-id", "*"]])

    def test_the_network_and_the_place_are_required(self) -> None:
        full = {"ADMIN_CIDR": "203.0.113.7/32", "VPC_ID": "vpc-1", "SUBNET_ID": "subnet-1"}
        for target in ("aws-launch", "aws-qualify"):
            for missing in full:
                with self.subTest(target=target, missing=missing):
                    rc, ran, text = self.make(target, **{k: v for k, v in full.items() if k != missing})
                    self.assertNotEqual(rc, 0)
                    self.assertEqual(ran, [])
                    self.assertIn(f"set {missing}", text)

    def test_a_local_build_is_used_only_when_asked_for(self) -> None:
        self.assertNotIn("--allow-local-build", self.make("aws-ami")[1][0])
        self.assertEqual(self.make("aws-ami", LOCAL_BUILD="1")[1][0][-1], "--allow-local-build")

    def test_verify_runs_every_check(self) -> None:
        rc, ran, _ = self.make("verify")
        self.assertEqual(rc, 0)
        self.assertEqual([r[0] for r in ran[:3]], ["tools/build.py", "tools/disk.py", "tools/release_gate.py"])
        self.assertEqual(ran[0], ["tools/build.py"], "a full build, not a reduced one")
        for wanted in (["tools/release_gate.py", "--rerun"], ["tools/check_reproducible.py"], ["proof/check_committed.py", "--require-build"],
                       ["cloud/aws/marketplace/verify_ami.py"], ["verify_adamant_paper.py"], ["tests/run_units.py", "--no-skips"]):
            self.assertIn(wanted, ran)

    def test_the_two_halves_on_github_leave_out_nothing_of_verify(self) -> None:
        whole, halves = self.make("verify")[1], [self.make(half)[1] for half in ("checked", "reproducible")]
        units = ["tests/run_units.py", "--no-skips"]
        split = [[*units, "--without", "test_reproducible"], [*units, "test_reproducible"]]
        for half, part in zip(halves, split):
            self.assertEqual([r for r in half if r[0] == units[0]], [part])
        self.assertEqual(sorted(r for half in halves for r in half if r[0] != units[0]), sorted(r for r in whole if r != units))
        for half in ("-k checked", "reproducible"):
            self.assertRegex(WORKFLOW, rf"(?m)^      - run: PATH=.* make {half}$")

    def test_on_github_a_gate_that_fails_hides_no_other_check_and_still_fails(self) -> None:
        every = self.make("checked")[1]
        self.python.write_text(self.python.read_text() + "sys.exit(sys.argv[1] == 'tools/release_gate.py')\n")
        rc, ran, _ = self.make("-k", "checked")
        self.assertNotEqual(rc, 0)
        self.assertEqual(ran, every)

    def test_no_recipe_expands_a_value_of_the_caller_unquoted(self) -> None:
        for number, line in enumerate((ROOT / "Makefile").read_text().splitlines(), 1):
            if line.startswith("\t"):
                self.assertNotRegex(line, r"\$[({](?:PYTHON|REGION|ADMIN_CIDR|VPC_ID|SUBNET_ID|LOCAL_BUILD)[)}]", f"Makefile:{number}")


class Shell(unittest.TestCase):
    def test_there_is_no_shell_script_and_no_shell_true(self) -> None:
        """Nothing else to quote: tools start programs from argument lists."""
        tracked = safe_run.run(["git", "-C", str(ROOT), "ls-files"], timeout=30, text=True, check=True).stdout.split("\n")
        self.assertEqual([p for p in tracked if p.endswith((".sh", ".bash", ".zsh"))], [])
        for rel in tracked:
            if rel.endswith(".py") and rel != "tests/test_repo_config.py":
                self.assertNotRegex((ROOT / rel).read_text(), r"shell\s*=\s*True|os\.system\(|os\.popen\(", rel)


if __name__ == "__main__":
    unittest.main()
