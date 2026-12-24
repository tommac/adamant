"""The operator's own steps, as README.md gives them: the real tools/adamantctl.py over real sockets against the image's own TLS."""
from __future__ import annotations

import base64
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
        self.m, self.streams, self.ended, self.stop = m, [], 0, threading.Event()
        self.srv = socket.create_server(("127.0.0.1", 0))
        self.srv.settimeout(0.1)
        self.port = self.srv.getsockname()[1]
        self.broken: BaseException | None = None

    def serve(self) -> None:
        try:
            while not self.stop.is_set():
                with contextlib.suppress(TimeoutError):
                    self._one(self.srv.accept()[0])
                    self.ended += 1
        except BaseException as exc:  # noqa: BLE001 - told to the test, which runs in the other thread
            self.broken = exc

    def settle(self) -> None:
        """A client that has gone may have left bytes behind, which a slow machine has not taken yet."""
        end = time.monotonic() + 300
        while self.broken is None and self.ended < len(self.streams):
            check(time.monotonic() < end, "a connection does not end")
            time.sleep(0.02)
        check(self.broken is None, f"the bridge failed: {self.broken!r}")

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
            op.wire.settle()
            check(op.wire.streams, "it never connected")
            for stream in op.wire.streams:
                sealed = [n for kind, n in records(stream) if kind == 23]
                check(sealed[:1] == [53] and all(n <= 24 for n in sealed[1:]), f"records after the Finished: {sealed}")
            check(not list(home.rglob("tokens/*")), "an owner token was left behind")
        check(other.only_console_credential(), "the other machine changed")
        check(first.only_console_credential(), "the first machine changed")


# --- M-09: a certificate is tried before it is kept
class Authority:
    """A private CA with one intermediate, which signs the request the machine made for its own key."""

    CNF = "[req]\ndistinguished_name=dn\nprompt=no\n[dn]\nCN=Adamant test CA\n[ca]\nbasicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign,cRLSign\nsubjectKeyIdentifier=hash\n"

    def __init__(self, d: Path, name: str):
        self.d, self.name = d, name
        (d / f"{name}.cnf").write_text(self.CNF.replace("test CA", name))
        for who in ("root", "inter"):
            self._run("ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", self._f(f"{who}.key"))
        self._run("req", "-x509", "-new", "-key", self._f("root.key"), "-sha256", "-days", "30", "-config", str(d / f"{name}.cnf"), "-extensions", "ca", "-out", self._f("root.pem"))
        with (d / f"{name}.cnf").open("a") as f:
            f.write("authorityKeyIdentifier=keyid\n")       # for the intermediate, which has an issuer to name
        (d / f"{name}-i.cnf").write_text(self.CNF.replace("test CA", name + " intermediate"))
        self._run("req", "-new", "-key", self._f("inter.key"), "-sha256", "-config", str(d / f"{name}-i.cnf"), "-out", self._f("inter.csr"))
        self._run("x509", "-req", "-in", self._f("inter.csr"), "-CA", self._f("root.pem"), "-CAkey", self._f("root.key"), "-set_serial", "2", "-days", "30", "-sha256",
                  "-extfile", str(d / f"{name}.cnf"), "-extensions", "ca", "-out", self._f("inter.pem"))
        self.root, self.inter = Path(self._f("root.pem")), Path(self._f("inter.pem")).read_text()

    def _f(self, what: str) -> str:
        return str(self.d / f"{self.name}-{what}")

    @staticmethod
    def _run(*args: str) -> None:
        p = subprocess.run(["openssl", *args], capture_output=True, text=True, timeout=60)
        check(p.returncode == 0, f"openssl {args[0]}: {p.stderr[-400:]}")

    def leaf(self, csr: bytes, names: list[str]) -> str:
        Path(self._f("leaf.csr")).write_text("-----BEGIN CERTIFICATE REQUEST-----\n" + base64.encodebytes(csr).decode() + "-----END CERTIFICATE REQUEST-----\n")
        Path(self._f("leaf.cnf")).write_text("[leaf]\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\nextendedKeyUsage=serverAuth\nsubjectKeyIdentifier=hash\nauthorityKeyIdentifier=keyid\nsubjectAltName="
                                             + ",".join(f"DNS:{n}" for n in names) + "\n")
        self._run("x509", "-req", "-in", self._f("leaf.csr"), "-CA", self._f("inter.pem"), "-CAkey", self._f("inter.key"), "-set_serial", "77", "-days", "5",
                  "-sha256", "-extfile", self._f("leaf.cnf"), "-extensions", "leaf", "-out", self._f("leaf.pem"))
        return Path(self._f("leaf.pem")).read_text()


def test_m09_a_certificate_is_tried_before_it_is_kept():
    import hashlib
    import ssl
    import adamantctl as ctl

    m, names = Machine(), ["adamant.example", "www.adamant.example"]
    m.claim()
    with operator(m) as op, tempfile.TemporaryDirectory() as tmp:
        first = ctl.cert_spki_sha256(served(op))
        cli = ctl.AdamantAgentClient(f"https://127.0.0.1:{op.wire.port}", token=m.token, timeout=60, pin=f"sha256:{first}")
        csr, pub = ctl.build_factotum_csr_der(cli, names[0], names[1:])
        check(hashlib.sha256(ctl._p256_spki(bytes.fromhex(pub))).hexdigest() == first, "the key in the request is not the key of the handshake")
        ours, theirs = Authority(Path(tmp), "ours"), Authority(Path(tmp), "theirs")
        ctx = ssl.create_default_context(cafile=str(ours.root))
        good = ours.leaf(csr, names) + ours.inter
        boot, gen = served(op), m.state("ST_COW_GEN64", 8)

        # nothing that can be seen in the certificate itself reaches the machine
        der = ctl.pem_certificates(good)[0]
        late = der.replace(ctl.cert_not_after(der).strftime("%y%m%d%H%M%SZ").encode(), b"200101000000Z")
        audit = m.state("ST_AUDIT_COUNT")
        for what, pem, text in (("another key", theirs.inter + ours.inter, "another key"), ("a name short", ours.leaf(csr, names[:1]) + ours.inter, "does not name www.adamant.example"),
                                ("out of date", ssl.DER_cert_to_PEM_cert(late), "does not include now")):
            check(text in refused(ctl, cli, pem, names, first, ctx), f"{what}: another reason")
            check(m.state("ST_AUDIT_COUNT") == audit and served(op) == boot, f"{what}: the machine was touched")

        # what only a visitor notices is taken back: an unknown CA, and a chain without its intermediate
        for what, pem in (("unknown CA", theirs.leaf(csr, names) + theirs.inter), ("no intermediate", ours.leaf(csr, names))):
            why = refused(ctl, cli, pem, names, first, ctx)
            check("would not trust the new certificate: unable to get local issuer" in why and "was not committed" in why and "previous certificate is in use again" in why, f"{what}: {why}")
            check(served(op) == boot and m.state("ST_COW_GEN64", 8) == gen, f"{what}: still served, or committed")
        check(cli.call_tool("adamant_commit").get("_is_error") is False, "commit")
        m.reboot()
        check(ctl.cert_spki_sha256(served(op)) == first and served(op) != ctl.pem_certificates(good)[0], "a refused certificate came back")

        # --no-commit tries it and leaves the disk alone
        gen = m.state("ST_COW_GEN64", 8)
        leaf = ctl.pem_certificates(good)[0]
        check(ctl.install_certificate(cli, good, names, first, ctx, commit=False)["committed"] is False and served(op) == leaf, "not in use")
        check(m.state("ST_COW_GEN64", 8) == gen, "committed although nobody asked for it")
        m.reboot()
        check(served(op) != leaf, "it is on the disk")

        # a client that trusts the old certificate itself goes on by the key, which stays
        old = ctl.AdamantAgentClient(cli.base, token=m.token, timeout=60, pin_sha256=hashlib.sha256(served(op)).hexdigest())
        res = ctl.install_certificate(old, good, names, first, ctx)
        check(res["committed"] is True and m.state("ST_COW_GEN64", 8) > gen, f"not committed: {res}")
        m.reboot()
        check(served(op) == leaf, "the certificate did not survive the restart")
        for name in names:
            check(cli.handshake(ctx, name) == (leaf, "TLSv1.3"), f"a visitor of {name}")
        # and a later one that fails gives way to it, with its intermediate
        check("previous certificate is in use again" in refused(ctl, cli, theirs.leaf(csr, names) + theirs.inter, names, first, ctx), "not taken back")
        check(cli.handshake(ctx, names[0]) == (leaf, "TLSv1.3"), "the chain that was put back is not complete")


def served(op: Operator) -> bytes:
    """The leaf certificate a new connection gets."""
    import ssl

    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.check_hostname, ctx.verify_mode = False, ssl.CERT_NONE
    with socket.create_connection(("127.0.0.1", op.wire.port), timeout=60) as raw, ctx.wrap_socket(raw) as tls:
        return tls.getpeercert(binary_form=True)


def refused(ctl, cli, pem: str, names: list[str], spki: str, ctx) -> str:
    try:
        res = ctl.install_certificate(cli, pem, names, spki, ctx)
    except ctl.AdamantSecurityError as e:
        return str(e)
    raise AssertionError(f"installed: {res}")


@contextlib.contextmanager
def acme_ca(tmp: Path, ours: Authority, looks_up=None):
    """A CA on loopback. It takes the names as validated, or with `looks_up(record) -> values` it asks for a proof through DNS."""
    import http.server
    import ssl
    import adamantctl as ctl
    from types import SimpleNamespace

    ca = SimpleNamespace(issuer=ours, asked=[], proofs=[], state={}, thumb="", issued=tmp / "issued.pem", trust=tmp / "trust.pem")

    class Acme(http.server.BaseHTTPRequestHandler):
        def do_GET(self):  # noqa: N802
            self.reply({k: ca.base + "/" + k for k in ("newNonce", "newAccount", "newOrder")})

        def do_HEAD(self):  # noqa: N802
            self.reply({})

        def do_POST(self):  # noqa: N802
            body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            sent = json.loads(base64.urlsafe_b64decode(body["payload"] + "==") or b"{}")
            _, what, *name = self.path.split("/")
            if what == "newAccount":
                jwk = json.loads(base64.urlsafe_b64decode(body["protected"] + "=="))["jwk"]
                ca.thumb = ctl._b64u(hashlib.sha256(json.dumps(jwk, sort_keys=True, separators=(",", ":")).encode()).digest())
                self.reply({"status": "valid"}, 201)
            elif what == "newOrder":
                ca.asked.append([i["value"] for i in sent["identifiers"]])
                ca.state = {n: "pending" if looks_up else "valid" for n in ca.asked[-1]}
                self.reply({"authorizations": [f"{ca.base}/authz/{n}" for n in ca.asked[-1]], "finalize": ca.base + "/finalize"}, 201)
            elif what == "authz":
                kinds = [{"type": k, "url": f"{ca.base}/{k}/{name[0]}", "token": "token-" + name[0].replace(".", "-")} for k in ("http-01", "dns-01")]
                self.reply({"status": ca.state[name[0]], "identifier": {"type": "dns", "value": name[0]}, "challenges": kinds})
            elif what in ("http-01", "dns-01"):
                want = ctl._b64u(hashlib.sha256(f"token-{name[0].replace('.', '-')}.{ca.thumb}".encode()).digest())
                found = looks_up("_acme-challenge." + name[0])
                ca.state[name[0]] = "valid" if what == "dns-01" and want in found else "invalid"
                ca.proofs.append((what, name[0], ca.state[name[0]]))
                self.reply({"status": "processing"})
            elif what == "finalize":
                check(set(ca.state.values()) == {"valid"}, "the client asks for a certificate without a proof")
                ca.issued.write_text(ca.issuer.leaf(base64.urlsafe_b64decode(sent["csr"] + "=="), ca.asked[-1]) + ca.issuer.inter)
                self.reply({"status": "valid", "certificate": ca.base + "/cert"})
            elif what == "cert":
                self.reply(ca.issued.read_bytes())
            else:
                self.reply({"status": "invalid"}, 404)

        def reply(self, doc, status: int = 200):
            raw = doc if isinstance(doc, bytes) else json.dumps(doc).encode()
            self.send_response(status)
            for k, v in (("Replay-Nonce", "n"), ("Location", ca.base + "/account"), ("Content-Length", str(len(raw)))):
                self.send_header(k, v)
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(raw)

        def log_message(self, *args):
            pass

    web = tmp / "web.cnf"
    web.write_text("[req]\ndistinguished_name=dn\nprompt=no\n[dn]\nCN=loopback\n[v]\nsubjectAltName=IP:127.0.0.1\nsubjectKeyIdentifier=hash\nbasicConstraints=critical,CA:TRUE\n")
    ours._run("req", "-x509", "-new", "-newkey", "rsa:2048", "-nodes", "-keyout", str(web) + ".key", "-sha256", "-days", "5", "-config", str(web), "-extensions", "v", "-out", str(web) + ".pem")
    ca.trust.write_text(ours.root.read_text() + Path(str(web) + ".pem").read_text())        # what this operator's system trusts
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Acme)
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(str(web) + ".pem", str(web) + ".key")
    srv.socket = ctx.wrap_socket(srv.socket, server_side=True)
    ca.base = f"https://127.0.0.1:{srv.server_address[1]}"
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        yield ca
    finally:
        srv.shutdown()
        srv.server_close()


ACME_NAMES = ["adamant.example", "www.adamant.example"]


def test_m09_the_acme_command_keeps_only_what_it_tried():
    """`acme-issue` from the command line, with a CA on loopback that has already validated the names."""
    import adamantctl as ctl

    m = Machine()
    with operator(m) as op, tempfile.TemporaryDirectory() as tmp:
        ours, theirs = Authority(Path(tmp), "ours"), Authority(Path(tmp), "theirs")
        own = ("--token-file", op.ok("claim", "--console", "-", stdin=console_of(m))["owner_token_file"])
        with acme_ca(Path(tmp), ours) as ca:
            issue = (*own, "acme-issue", "--domain", ACME_NAMES[0], "--san", ACME_NAMES[1], "--directory", ca.base + "/dir")
            boot, gen = served(op), m.state("ST_COW_GEN64", 8)
            ca.issuer = theirs
            p = op.run(*issue, SSL_CERT_FILE=str(ca.trust))
            check(p.returncode != 0 and "would not trust the new certificate" in p.stderr and "previous certificate is in use again" in p.stderr, f"{p.returncode} {p.stdout} {p.stderr}")
            check(served(op) == boot and m.state("ST_COW_GEN64", 8) == gen, "kept a certificate no visitor trusts")
            ca.issuer = ours
            out = op.ok(*issue, SSL_CERT_FILE=str(ca.trust))
            check(out["test_handshake"] == "passed" and out["chain_verified"] is True and out["installed"]["committed"] is True, f"{out}")
            check(ca.asked == [ACME_NAMES] * 2, f"asked for {ca.asked}")
        leaf = ctl.pem_certificates(ca.issued.read_text())[0]
        m.reboot()
        check(served(op) == leaf, "the certificate did not survive the restart")


# A zone in a directory: one file per TXT record. `lose` answers without writing, `fail` ends with an error.
DNS_HOOK = """import os, pathlib, sys
zone, mode, op, record, value = pathlib.Path(sys.argv[1]), *sys.argv[2:]
with (zone / "log").open("a") as log:
    print(op, record, "ADAMANT_TOKEN" in os.environ, file=log)
if mode == "fail" and op == "add":
    sys.exit("the zone is locked")
if op == "add" and mode != "lose":
    (zone / record).write_text(value)
elif op == "remove" and (zone / record).exists() and (zone / record).read_text() == value:
    (zone / record).unlink()
"""


def test_m09_the_acme_command_can_prove_the_names_through_dns():
    """The names do not point to this machine: nothing may ask it on port 80, and the TXT records are gone afterwards."""
    import shlex
    import sys
    import adamantctl as ctl

    m = Machine()
    with operator(m) as op, tempfile.TemporaryDirectory() as tmp:
        zone, hook = Path(tmp) / "zone", Path(tmp) / "hook.py"
        zone.mkdir()
        hook.write_text(DNS_HOOK)
        own = ("--token-file", op.ok("claim", "--console", "-", stdin=console_of(m))["owner_token_file"])
        looks_up = lambda record: [(zone / record).read_text()] if (zone / record).exists() else []  # noqa: E731
        with acme_ca(Path(tmp), Authority(Path(tmp), "ours"), looks_up) as ca:
            issue = lambda mode: (*own, "acme-issue", "--domain", ACME_NAMES[0], "--san", ACME_NAMES[1], "--directory", ca.base + "/dir",  # noqa: E731
                                  "--dns-hook", shlex.join([sys.executable, str(hook), str(zone), mode]))
            boot, gen = served(op), m.state("ST_COW_GEN64", 8)
            p = op.run(*issue("fail"), SSL_CERT_FILE=str(ca.trust))
            check(p.returncode != 0 and "the zone is locked" in p.stderr and not ca.proofs, f"the CA was asked although the hook failed: {ca.proofs} {p.stderr}")
            p = op.run(*issue("lose"), SSL_CERT_FILE=str(ca.trust))
            check(p.returncode != 0 and "dns-01 validation failed" in p.stderr and ca.proofs == [("dns-01", ACME_NAMES[0], "invalid")], f"{ca.proofs} {p.stderr}")
            check(served(op) == boot and m.state("ST_COW_GEN64", 8) == gen, "a failed proof changed the machine")
            out = op.ok(*issue("work"), SSL_CERT_FILE=str(ca.trust))
            check(out["proved_by"] == "dns-01" and out["test_handshake"] == "passed" and out["installed"]["committed"] is True, f"{out}")
            check(ca.proofs[1:] == [("dns-01", n, "valid") for n in ACME_NAMES], f"{ca.proofs}")
        log = (zone / "log").read_text().splitlines()
        check([p.name for p in zone.iterdir()] == ["log"] and log[-1] == f"remove _acme-challenge.{ACME_NAMES[1]} False", f"left behind: {log}")
        check(not any(line.endswith("True") for line in log), "the hook was given the owner token")
        leaf = ctl.pem_certificates(ca.issued.read_text())[0]
        m.reboot()
        check(served(op) == leaf, "the certificate did not survive the restart")
