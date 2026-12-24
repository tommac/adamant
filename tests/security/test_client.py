"""The operator's own steps, as README.md gives them: the real tools/adamantctl.py over real sockets against the image's own TLS."""
from __future__ import annotations

import contextlib
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import threading
import time

from harness import *

CTL = ROOT / "tools/adamantctl.py"


class Wire:
    """A loopback port whose connections end in the machine's port 443, one after the other. `streams` holds what each of
    them sent."""

    def __init__(self, m: Machine):
        self.m, self.streams, self.stop = m, [], threading.Event()
        self.srv = socket.create_server(("127.0.0.1", 0))
        self.srv.settimeout(0.1)
        self.port = self.srv.getsockname()[1]
        self.broken: BaseException | None = None

    def serve(self) -> None:
        try:
            while not self.stop.is_set():
                with contextlib.suppress(TimeoutError):
                    self._one(self.srv.accept()[0])
        except BaseException as exc:  # noqa: BLE001 - told to the test, which runs in the other thread
            self.broken = exc

    def _one(self, conn: socket.socket) -> None:
        conn.settimeout(0.05)
        tcp, closed, got = self.m.tcp(443), False, bytearray()
        self.streams.append(got)            # at once: the client may be gone before this connection has ended
        tcp.connect()
        with conn:
            while not closed and not self.stop.is_set():
                try:
                    data = conn.recv(1200)
                except TimeoutError:
                    continue
                except ConnectionError:
                    break
                if not data:
                    tcp.send(0x14)      # the client is gone: free the slot
                    break
                got += data
                segs = tcp.send(0x18, data, step=150_000_000)
                tcp.seq = (tcp.seq + len(data)) & 0xFFFFFFFF
                while segs:
                    fresh = b""
                    for s in segs:
                        if s.data and s.seq == tcp.ack:
                            fresh += s.data
                            tcp.ack = (tcp.ack + len(s.data)) & 0xFFFFFFFF
                        if s.flags & 1 and (s.seq + len(s.data)) & 0xFFFFFFFF == tcp.ack:
                            tcp.ack = (tcp.ack + 1) & 0xFFFFFFFF
                            tcp.send(0x11)  # both sides are done
                            closed = True
                        closed = closed or bool(s.flags & 4)
                    if fresh:
                        with contextlib.suppress(ConnectionError):
                            conn.sendall(fresh)
                    segs = tcp.send(0x10) if fresh and not closed else []


class Operator:
    """A home directory and a command line."""

    def __init__(self, wire: Wire, home: Path):
        self.wire, self.home = wire, home
        self.env = {"PATH": "/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin", "HOME": str(home), "XDG_CONFIG_HOME": str(home / ".config")}

    def run(self, *args: str, stdin: str = "", **env) -> subprocess.CompletedProcess:
        argv = [sys.executable, "-B", str(CTL), "--endpoint", f"https://127.0.0.1:{self.wire.port}", *args]
        p = subprocess.run(argv, input=stdin, capture_output=True, text=True, env={**self.env, **env}, timeout=600)
        check(self.wire.broken is None, f"the bridge failed: {self.wire.broken!r}")
        return p

    def ok(self, *args: str, **kw) -> dict:
        p = self.run(*args, **kw)
        check(p.returncode == 0, f"adamantctl {args}: {p.returncode}\n{p.stdout[-800:]}\n{p.stderr[-800:]}")
        return json.loads(p.stdout)


@contextlib.contextmanager
def operator(m: Machine, home: Path | None = None):
    with tempfile.TemporaryDirectory() as tmp:
        wire = Wire(m)
        thread = threading.Thread(target=wire.serve, daemon=True)
        thread.start()
        try:
            yield Operator(wire, home or Path(tmp))
        finally:
            wire.stop.set()
            thread.join(30)
            wire.srv.close()


def records(stream: bytes) -> list[tuple[int, int]]:
    """(type, length) of the TLS records in what a client sent."""
    out = []
    while len(stream) >= 5:
        n = int.from_bytes(stream[3:5], "big")
        out.append((stream[0], n))
        stream = stream[5 + n:]
    return out


def console_of(m: Machine) -> str:
    return bytes(m.sim.uart_out).decode("latin-1")


def private_file(path: Path, text: str) -> Path:
    path.write_text(text)
    path.chmod(0o600)
    return path


def test_h06_the_readme_steps_work_with_the_real_client():
    m = Machine()
    console, bootstrap = console_of(m), m.bootstrap_token()
    with operator(m) as op:
        report = op.ok("claim", "--console", "-", stdin=console)
        owner_file = Path(report["owner_token_file"])
        owner = owner_file.read_text().strip()
        check(owner_file.stat().st_mode & 0o777 == 0o600 and owner not in json.dumps(report) and bootstrap not in json.dumps(report), "a token is readable")
        check(m.http("GET", "/_adamant/status", token=owner)[0] == 200 and m.http("GET", "/_adamant/status", token=bootstrap)[0] == 401, "who owns it now?")
        again = op.run("claim", "--console", "-", stdin=console)
        check(again.returncode != 0 and owner_file.read_text().strip() == owner, "a second claim replaced the stored token")
        own = ("--token-file", str(owner_file))
        check(op.ok(*own, "status")["durable"] is True, "status")

        minted = op.ok(*own, "factotum", "mint_cap", "--ns-mask", "1", "--rights", "11")
        seal = next(v for v in minted.values() if isinstance(v, str) and v.startswith("cap_"))
        seal_file = private_file(op.home / "web-seal", seal + "\n")
        site = op.home / "site"
        site.mkdir()
        (site / "index.html").write_text("<!doctype html><title>t</title>by a seal for /web")
        (site / "dot.png").write_bytes(b"\x89PNG\r\n\x1a\n" + bytes(range(256)))
        op.ok("--token-file", str(seal_file), "site-sync", str(site))
        check(m.http("GET", "/")[2] == (site / "index.html").read_bytes(), "the published page")
        st, headers, body = m.http("GET", "/dot.png")
        check((st, headers.get("content-type"), body) == (200, "image/png", (site / "dot.png").read_bytes()), f"a file that is not text: {st} {headers} {body[:20]!r}")
        refused = op.run("--token-file", str(seal_file), "kv-put", "db/inventory", "1")
        check(refused.returncode == 1 and "unnameable" in refused.stdout, f"a seal for /web and /kv: {refused}")
        check(m.http("GET", "/_adamant/kv/db/inventory", token=owner)[0] == 404, "a seal for /web wrote to /kv")
        (site / "index.html").write_text("not this one")
        (site / ("n" * 200 + ".html")).write_text("a name the machine does not take")
        half = op.run("--token-file", str(seal_file), "site-sync", str(site))
        check(half.returncode != 0 and b"by a seal for /web" in m.http("GET", "/")[2], f"half a site was published: {half}")
        check(not m.mcp("rollback", token=owner).error, "rollback")
        (site / ("n" * 200 + ".html")).unlink()
        for big in ("x" * 200_000, "x" * 1_000_000):
            (site / "z.txt").write_text(big)
            late = op.run("--token-file", str(seal_file), "site-sync", str(site))
            check(late.returncode != 0 and "Nothing was uploaded" in late.stderr and "Traceback" not in late.stderr, f"a file no request can carry: {late}")
            check(not json.loads(m.http("GET", "/_adamant/status", token=owner)[2])["staged_dirty"], "a part of the site was staged")

        op.ok(*own, "kv-put", "db/inventory", "500", "--commit")
        op.ok(*own, "service-deploy", "/api/inventory", "--op", "7", "--kv-key", "db/inventory", "--kv-read", "--kv-write", "--commit")
        st, _, body = m.http("GET", "/api/inventory?5", token=owner)
        check(st == 200, f"the deployed service: {st} {body[:200]!r}")
        check(m.http("GET", "/api/inventory?5")[0] in (401, 403, 404), "the service is public although nobody asked for it")
        op.ok(*own, "acp-state")
        op.ok(*own, "audit")
        m.reboot()
        check(op.ok(*own, "status")["durable"] is True, "the same token and the same key after a reboot")


def test_h06_the_client_says_nothing_to_another_machine():
    first, other = Machine(), Machine()
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        console = console_of(first)
        with operator(other, home) as op:
            p = op.run("claim", "--console", "-", stdin=console)
            check(p.returncode != 0 and "pin mismatch" in p.stderr + p.stdout, f"it talked to a machine with another key: {p}")
            # After the handshake there may be an alert, but no record that could carry a request with a token
            check(op.wire.streams, "it never connected")
            for stream in op.wire.streams:
                sealed = [n for kind, n in records(stream) if kind == 23]
                check(sealed[:1] == [53] and all(n <= 24 for n in sealed[1:]), f"records after the Finished: {sealed}")
            check(not list(home.rglob("tokens/*")), "an owner token was left behind")
        check(other.only_console_credential(), "the other machine changed")
        check(first.only_console_credential(), "the first machine changed")
