"""Run a child process with a deadline and a bound on its output.

`subprocess.run` waits for ever by default and buffers whatever the child prints. Every child of the build, proof,
deployment and client tools goes through `run` instead. The child gets its own process group, so a helper it started is
stopped with it. Error texts name the program only: an argument list can hold a path or a value that belongs in no log.
"""
from __future__ import annotations

import os
from pathlib import Path
import resource
import signal
import subprocess
import threading
import time

MAX_OUTPUT = 16 << 20
MAX_FILE = 2 << 30
TAIL = 4000

# Credentials a child has no use for. Only the AWS CLI keeps the AWS ones.
_PRIVATE_ENV = {"ADAMANT_TOKEN"}
_AWS_ENV = {"AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN"}


class ChildError(RuntimeError):
    """A child process was stopped, or failed when `check` was set."""


class ChildTimeout(ChildError):
    pass


class ChildOutputLimit(ChildError):
    pass


def _limit() -> None:
    """Limits every child inherits: no core dump, which could hold a credential, and no file that fills the disk.

    Set here and not between fork and exec, where Python code is unsafe in a program with threads. macOS enforces no limit on memory.
    """
    for what, most in ((resource.RLIMIT_CORE, 0), (resource.RLIMIT_FSIZE, MAX_FILE)):
        soft, hard = resource.getrlimit(what)
        if soft == resource.RLIM_INFINITY or soft > most:
            resource.setrlimit(what, (most, hard))


def _stop(proc: subprocess.Popen) -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        proc.kill()


def _child_env(name: str, env: dict[str, str] | None) -> dict[str, str]:
    drop = _PRIVATE_ENV | (set() if name == "aws" else _AWS_ENV)
    return {k: v for k, v in (os.environ if env is None else env).items() if k not in drop}


def run(
    argv: list[str | os.PathLike[str]],
    *,
    timeout: float,
    max_output: int = MAX_OUTPUT,
    input: bytes | str | None = None,
    cwd: str | os.PathLike[str] | None = None,
    env: dict[str, str] | None = None,
    text: bool = False,
    merge_stderr: bool = False,
    check: bool = False,
) -> subprocess.CompletedProcess:
    """Like `subprocess.run(..., capture_output=True)`. `timeout` (seconds) is required and must be positive."""
    if not timeout or timeout <= 0:
        raise ValueError("a child process needs a positive timeout")
    args = [os.fspath(a) for a in argv]
    name = Path(args[0]).name
    data = input.encode("utf-8") if isinstance(input, str) else input
    _limit()
    proc = subprocess.Popen(
        args,
        stdin=subprocess.PIPE if data is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT if merge_stderr else subprocess.PIPE,
        cwd=cwd,
        env=_child_env(name, env),
        start_new_session=True,
    )
    chunks: dict[str, list[bytes]] = {"out": [], "err": []}
    total = 0
    lock = threading.Lock()
    over = threading.Event()

    def drain(stream, key: str) -> None:
        nonlocal total
        while block := stream.read1(1 << 16):
            with lock:
                total += len(block)
                if total <= max_output:
                    chunks[key].append(block)
                    continue
            over.set()
            _stop(proc)
            return

    def feed() -> None:
        try:
            proc.stdin.write(data)
            proc.stdin.close()
        except (BrokenPipeError, ValueError, OSError):
            pass

    threads = [threading.Thread(target=drain, args=(proc.stdout, "out"), daemon=True)]
    if not merge_stderr:
        threads.append(threading.Thread(target=drain, args=(proc.stderr, "err"), daemon=True))
    if data is not None:
        threads.append(threading.Thread(target=feed, daemon=True))
    deadline = time.monotonic() + timeout
    try:
        for t in threads:
            t.start()
        # The pipes close when every holder is gone, so a grandchild that keeps them open counts against the deadline.
        for t in threads:
            t.join(max(0.0, deadline - time.monotonic()))
        try:
            proc.wait(max(0.0, deadline - time.monotonic()) if not over.is_set() else 5)
        except subprocess.TimeoutExpired:
            pass
        timed_out = not over.is_set() and (proc.poll() is None or any(t.is_alive() for t in threads))
    finally:
        _stop(proc)
        try:
            proc.wait(5)
        except subprocess.TimeoutExpired:
            pass
        for t in threads:
            t.join(1)
        for stream in (proc.stdout, proc.stderr, proc.stdin):
            if stream is not None:
                try:
                    stream.close()
                except (OSError, ValueError):
                    pass
    if over.is_set():
        raise ChildOutputLimit(f"{name} printed more than {max_output} bytes and was stopped")
    if timed_out:
        raise ChildTimeout(f"{name} did not finish within {timeout:g} s and was stopped")
    out, err = b"".join(chunks["out"]), b"".join(chunks["err"])
    if check and proc.returncode != 0:
        tail = (err or out)[-TAIL:].decode("utf-8", "replace").strip()
        raise ChildError(f"{name} failed with exit status {proc.returncode}: {tail}")
    if text:
        return subprocess.CompletedProcess(args, proc.returncode, out.decode("utf-8", "replace"), err.decode("utf-8", "replace"))
    return subprocess.CompletedProcess(args, proc.returncode, out, err)
