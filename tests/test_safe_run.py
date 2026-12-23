#!/usr/bin/env python3
"""Tests for tools/safe_run.py, and a check that no tool starts a child any other way (standard library only).

    python3 tests/test_safe_run.py
"""
from __future__ import annotations

import ast
import os
from pathlib import Path
import signal
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import safe_run  # noqa: E402

PY = [sys.executable, "-c"]


class Limits(unittest.TestCase):
    def test_result_like_subprocess_run(self):
        r = safe_run.run([*PY, "import sys; sys.stdout.write(sys.stdin.read().upper()); sys.stderr.write('e'); sys.exit(3)"], input="abc", timeout=20, text=True)
        self.assertEqual((r.returncode, r.stdout, r.stderr), (3, "ABC", "e"))

    def test_deadline_stops_the_child(self):
        t = time.monotonic()
        with self.assertRaisesRegex(safe_run.ChildTimeout, "did not finish within 1 s"):
            safe_run.run(["/bin/sleep", "30"], timeout=1)
        self.assertLess(time.monotonic() - t, 10)

    def test_a_grandchild_that_keeps_the_pipe_open_is_stopped(self):
        with tempfile.TemporaryDirectory() as td:
            pid_file = Path(td) / "pid"
            t = time.monotonic()
            with self.assertRaises(safe_run.ChildTimeout):
                safe_run.run(["/bin/sh", "-c", f"sleep 60 & echo $! > '{pid_file}'; exit 0"], timeout=2)
            self.assertLess(time.monotonic() - t, 10)
            pid = int(pid_file.read_text())
            for _ in range(50):
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    return
                time.sleep(0.1)
            os.kill(pid, signal.SIGKILL)
            self.fail("the grandchild outlived the call")

    def test_output_cap_stops_an_endless_writer(self):
        for merge in (False, True):
            t = time.monotonic()
            with self.assertRaisesRegex(safe_run.ChildOutputLimit, "more than 1000000 bytes"):
                safe_run.run(["/usr/bin/yes"], timeout=60, max_output=1_000_000, merge_stderr=merge)
            self.assertLess(time.monotonic() - t, 20)

    def test_a_child_writes_no_core_and_no_file_that_fills_the_disk(self):
        with tempfile.TemporaryDirectory() as td:
            big = Path(td) / "big"
            # Sparse: the last byte lies beyond the limit, and nothing but it would be stored.
            code = "import os, resource, sys; print(resource.getrlimit(resource.RLIMIT_CORE)[0], flush=True); os.pwrite(os.open(sys.argv[1], os.O_CREAT | os.O_WRONLY), b'x', int(sys.argv[2]))"
            r = safe_run.run([*PY, code, str(big), str(safe_run.MAX_FILE - 1)], timeout=20, text=True)
            self.assertEqual((r.returncode, r.stdout.strip()), (0, "0"), r.stderr)
            big.unlink()
            self.assertNotEqual(safe_run.run([*PY, code, str(big), str(safe_run.MAX_FILE)], timeout=20).returncode, 0)
            self.assertEqual(big.stat().st_size, 0)

    def test_a_timeout_is_required(self):
        for bad in (0, -1, None):
            with self.assertRaises(ValueError):
                safe_run.run(["/usr/bin/true"], timeout=bad)

    def test_large_input_to_a_child_that_ignores_it(self):
        self.assertEqual(safe_run.run(["/usr/bin/true"], input=b"x" * 5_000_000, timeout=20).returncode, 0)

    def test_check_reports_status_and_stderr_and_no_arguments(self):
        with self.assertRaises(safe_run.ChildError) as caught:
            safe_run.run([*PY, "import sys; sys.exit('why')", "argument-that-is-secret"], timeout=20, check=True)
        self.assertIn("status 1: why", str(caught.exception))
        self.assertNotIn("argument-that-is-secret", str(caught.exception))


class NoOtherWay(unittest.TestCase):
    """L-07: a tool that calls subprocess directly has no output cap, and often no deadline."""

    # The simulator's vCPU helper is a long-lived coprocess, and its compile and probe calls carry their own timeouts.
    EXEMPT = {"tools/safe_run.py", "tools/hvf_cpu.py"}

    def test_tools_start_children_through_safe_run(self):
        for path in sorted([*ROOT.glob("tools/*.py"), *ROOT.glob("proof/*.py"), *ROOT.glob("cloud/**/*.py"), *ROOT.glob("*.py")]):
            rel = path.relative_to(ROOT).as_posix()
            compile(path.read_text(encoding="utf-8"), rel, "exec")  # ast.parse alone accepts a repeated keyword argument
            if rel in self.EXEMPT:
                continue
            for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                    name = f"{node.func.value.id}.{node.func.attr}"
                    started = name in {"subprocess.run", "subprocess.Popen", "subprocess.check_output", "subprocess.check_call", "subprocess.call", "os.system", "os.popen"}
                    bounded = any(k.arg == "timeout" for k in node.keywords)
                    self.assertFalse(started and not (bounded and rel in self.OTHERS), f"{rel}:{node.lineno}: {name}")
                if isinstance(node, ast.Call) and any(k.arg == "shell" and getattr(k.value, "value", None) is not False for k in node.keywords):
                    self.fail(f"{rel}:{node.lineno}: shell=")

    # Files of other areas that keep subprocess.run, with a timeout.
    OTHERS = {"tools/sim.py", "tools/check_emulation.py"}


if __name__ == "__main__":
    unittest.main(verbosity=2)
