#!/usr/bin/env python3
"""Offline transport-policy tests for tools/adamantctl.py (standard library + the `openssl` CLI).

Every server binds 127.0.0.1 on an ephemeral port; nothing leaves the machine. Run:
    python3 tests/test_adamantctl_tls.py
"""
from __future__ import annotations

import contextlib
import hashlib
import http.server
import io
import json
import os
from pathlib import Path
import ssl
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import adamantctl  # noqa: E402

TOKEN = "i-0testtoken00000"  # made-up value shaped like the bootstrap credential

OPENSSL_CNF = """
[req]
distinguished_name = dn
prompt = no
x509_extensions = v3_ca
[dn]
CN = Adamant Offline Test
[v3_ca]
basicConstraints = critical,CA:TRUE
keyUsage = critical,keyCertSign,cRLSign
subjectKeyIdentifier = hash
[v3_leaf]
basicConstraints = critical,CA:FALSE
keyUsage = critical,digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = IP:127.0.0.1,DNS:localhost
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid
"""


def _openssl(*args: str, stdin: bytes | None = None) -> bytes:
    return subprocess.run([adamantctl._find_openssl(), *args], input=stdin, check=True, capture_output=True).stdout


class Stub:
    """A loopback HTTP(S) server that records what it was sent."""

    def __init__(self, cert: Path | None = None, key: Path | None = None, redirect_to: str | None = None):
        self.requests: list[tuple[str, str, str]] = []  # (method, path, Authorization)
        self.redirect_once = self.redirect_always = ""  # an exact Location
        stub = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def _serve(self) -> None:
                length = int(self.headers.get("Content-Length") or 0)
                if length:
                    self.rfile.read(length)
                stub.requests.append((self.command, self.path, self.headers.get("Authorization") or ""))
                location = stub.redirect_once or stub.redirect_always or (redirect_to + self.path if redirect_to else "")
                stub.redirect_once = ""
                if location:
                    self.send_response(302)
                    self.send_header("Location", location)
                    body = b""
                else:
                    self.send_response(200)
                    self.send_header("Content-Type", "application/json")
                    body = json.dumps({"os": "stub"}).encode()
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(body)

            do_GET = do_POST = _serve

            def log_message(self, *args) -> None:
                pass

        class Server(http.server.ThreadingHTTPServer):
            def handle_error(self, request, client_address) -> None:  # aborted handshakes are expected
                pass

        self.server = Server(("127.0.0.1", 0), Handler)
        self.scheme = "http"
        if cert is not None:
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.load_cert_chain(str(cert), str(key))
            self.server.socket = ctx.wrap_socket(self.server.socket, server_side=True)
            self.scheme = "https"
        self.url = f"{self.scheme}://127.0.0.1:{self.server.server_address[1]}"
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def close(self) -> None:
        self.server.shutdown()
        self.server.server_close()

    def bearer_seen(self) -> bool:
        return any(TOKEN in auth for _, _, auth in self.requests)


@unittest.skipUnless(ssl.HAS_TLSv1_3, "this Python's TLS library has no TLS 1.3")
class TransportPolicy(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory()
        d = cls.d = Path(cls._tmp.name)
        cnf = d / "openssl.cnf"
        cnf.write_text(OPENSSL_CNF)
        for name in ("ca", "leaf", "other"):
            _openssl("ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(d / f"{name}.key"))
        # A private CA and a leaf it signed for IP 127.0.0.1 (the "boot certificate" of the instance).
        _openssl("req", "-x509", "-new", "-key", str(d / "ca.key"), "-sha256", "-days", "2", "-config", str(cnf), "-out", str(d / "ca.pem"))
        _openssl("req", "-new", "-key", str(d / "leaf.key"), "-config", str(cnf), "-out", str(d / "leaf.csr"))
        _openssl(
            "x509", "-req", "-in", str(d / "leaf.csr"), "-CA", str(d / "ca.pem"), "-CAkey", str(d / "ca.key"),
            "-CAcreateserial", "-days", "2", "-sha256", "-extfile", str(cnf), "-extensions", "v3_leaf", "-out", str(d / "leaf.pem"),
        )
        (d / "wronghost.cnf").write_text(OPENSSL_CNF.replace("IP:127.0.0.1,DNS:localhost", "IP:192.0.2.9,DNS:other.example"))
        _openssl(
            "x509", "-req", "-in", str(d / "leaf.csr"), "-CA", str(d / "ca.pem"), "-CAkey", str(d / "ca.key"), "-CAcreateserial",
            "-days", "2", "-sha256", "-extfile", str(d / "wronghost.cnf"), "-extensions", "v3_leaf", "-out", str(d / "wronghost.pem"),
        )
        # An unrelated self-signed certificate: what an on-path party would present.
        _openssl("req", "-x509", "-new", "-key", str(d / "other.key"), "-sha256", "-days", "2", "-config", str(cnf), "-out", str(d / "other.pem"))

        leaf_der = _openssl("x509", "-in", str(d / "leaf.pem"), "-outform", "DER")
        cls.leaf_der = leaf_der
        cls.cert_pin = hashlib.sha256(leaf_der).hexdigest()
        spki_pem = _openssl("x509", "-in", str(d / "leaf.pem"), "-noout", "-pubkey")
        cls.spki_pin = hashlib.sha256(_openssl("pkey", "-pubin", "-outform", "DER", stdin=spki_pem)).hexdigest()
        cls.real = Stub(d / "leaf.pem", d / "leaf.key")
        cls.onpath = Stub(d / "other.pem", d / "other.key")
        cls.plain = Stub()
        cls.redirector = Stub(d / "leaf.pem", d / "leaf.key", redirect_to=cls.plain.url)

    @classmethod
    def tearDownClass(cls) -> None:
        for stub in (cls.real, cls.onpath, cls.plain, cls.redirector):
            stub.close()
        cls._tmp.cleanup()

    def setUp(self) -> None:
        for stub in (self.real, self.onpath, self.plain, self.redirector):
            stub.requests.clear()
        env = mock.patch.dict(os.environ, {"XDG_CONFIG_HOME": str(self.d / "config")})
        env.start()
        self.addCleanup(env.stop)
        os.environ.pop("ADAMANT_TOKEN", None)

    def client(self, stub: Stub, **kwargs) -> adamantctl.AdamantAgentClient:
        return adamantctl.AdamantAgentClient(stub.url, token=TOKEN, timeout=10.0, **kwargs)

    # -- certificate verification ------------------------------------------------------------------
    def test_ip_endpoint_is_verified_by_default(self) -> None:
        with self.assertRaises(adamantctl.AdamantSecurityError) as caught:
            self.client(self.onpath).call_tool("adamant_status")
        self.assertIn("verification failed", str(caught.exception))
        self.assertEqual(self.onpath.requests, [], "a request reached an unverified server")

    def test_unknown_issuer_is_rejected_even_for_the_real_server(self) -> None:
        with self.assertRaises(adamantctl.AdamantSecurityError):
            self.client(self.real).call_tool("adamant_status")
        self.assertEqual(self.real.requests, [])

    def test_ca_file_authenticates_an_ip_endpoint(self) -> None:
        status, _, _ = self.client(self.real, ca_file=str(self.d / "ca.pem"))._request("GET", "/.well-known/adamant.json")
        self.assertEqual(status, 200)
        self.assertTrue(self.real.bearer_seen())
        with self.assertRaises(adamantctl.AdamantSecurityError):
            self.client(self.onpath, ca_file=str(self.d / "ca.pem")).discover()
        self.assertEqual(self.onpath.requests, [])

    def test_certificate_pin(self) -> None:
        self.assertEqual(self.client(self.real, pin_sha256=self.cert_pin).discover(), {"os": "stub"})
        self.assertTrue(self.real.bearer_seen())

    def test_public_key_pin_and_colon_form(self) -> None:
        colon = ":".join(self.spki_pin[i : i + 2] for i in range(0, 64, 2)).upper()
        self.assertEqual(self.client(self.real, pin_sha256=colon).discover(), {"os": "stub"})
        self.assertEqual(adamantctl.cert_spki_sha256(self.leaf_der), self.spki_pin)

    def test_pin_mismatch_sends_nothing(self) -> None:
        for pin in (self.cert_pin, self.spki_pin):
            with self.assertRaises(adamantctl.AdamantSecurityError):
                self.client(self.onpath, pin_sha256=pin).call_tool("adamant_status")
        self.assertEqual(self.onpath.requests, [], "a request reached a server that failed the pin")

    def test_pin_with_ca_file_enforces_both(self) -> None:
        other_der = _openssl("x509", "-in", str(self.d / "other.pem"), "-outform", "DER")
        with self.assertRaises(adamantctl.AdamantSecurityError):  # right pin for that server, wrong CA
            self.client(self.onpath, pin_sha256=hashlib.sha256(other_der).hexdigest(), ca_file=str(self.d / "ca.pem")).discover()
        self.assertEqual(self.onpath.requests, [])

    def test_malformed_pin_and_contradictory_flags(self) -> None:
        for bad in ("abcd", "zz" * 32, self.cert_pin + "00"):
            with self.assertRaises(adamantctl.AdamantSecurityError):
                self.client(self.real, pin_sha256=bad)
        with self.assertRaises(adamantctl.AdamantSecurityError):
            self.client(self.real, insecure=True, pin_sha256=self.cert_pin)
        with self.assertRaises(adamantctl.AdamantSecurityError):
            self.client(self.real, insecure=True, ca_file=str(self.d / "ca.pem"))

    def test_insecure_never_carries_a_credential(self) -> None:
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "no credential is sent"):
            self.client(self.onpath, insecure=True)
        anonymous = adamantctl.AdamantAgentClient(self.onpath.url, token="", timeout=10.0, insecure=True)
        self.assertEqual(anonymous.discover(), {"os": "stub"})
        self.assertEqual([auth for _, _, auth in self.onpath.requests], [""])
        anonymous.token = TOKEN
        with self.assertRaises(adamantctl.AdamantSecurityError):
            anonymous.discover()
        self.assertEqual(len(self.onpath.requests), 1)

    # -- cleartext and redirects ---------------------------------------------------------------------
    def test_bearer_is_refused_over_cleartext_to_a_remote_host(self) -> None:
        for endpoint in ("http://192.0.2.10", "http://adamant.example"):  # TEST-NET-1 / reserved name: never contacted
            with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "credentials require an HTTPS endpoint"):
                adamantctl.AdamantAgentClient(endpoint, token=TOKEN, timeout=2.0)

    def test_bearer_is_refused_over_cleartext_to_loopback_too(self) -> None:
        with self.assertRaises(adamantctl.AdamantSecurityError):
            self.client(self.plain)
        self.assertEqual(adamantctl.AdamantAgentClient(self.plain.url, token="").discover(), {"os": "stub"})
        self.assertFalse(self.plain.bearer_seen())

    def redirecting(self, target: str, key: str = "leaf") -> Stub:
        stub = Stub(self.d / f"{key}.pem", self.d / f"{key}.key", redirect_to=target)
        self.addCleanup(stub.close)
        return stub

    def test_redirect_to_cleartext_is_refused(self) -> None:
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "downgrade"):
            self.client(self.redirector, pin_sha256=self.spki_pin).discover()
        self.assertEqual(len(self.redirector.requests), 1)
        self.assertEqual(self.plain.requests, [], "the bearer was re-sent to the redirect target")

    def test_redirect_to_another_origin_is_refused(self) -> None:
        # Same host and a key the pin accepts, but another port: another origin.
        stub = self.redirecting(self.real.url)
        for call in (lambda c: c.discover(), lambda c: c.call_tool("adamant_status")):
            with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "cross-origin"):
                call(self.client(stub, pin_sha256=self.spki_pin))
        self.assertEqual(self.real.requests, [], "the bearer was re-sent to another origin")

    def test_same_origin_redirect_moves_a_get_and_never_a_post(self) -> None:
        stub = Stub(self.d / "leaf.pem", self.d / "leaf.key")
        self.addCleanup(stub.close)
        stub.redirect_once = stub.url + "/moved"
        cli = self.client(stub, pin_sha256=self.spki_pin)
        self.assertEqual(cli.discover(), {"os": "stub"})
        self.assertEqual([p for _, p, _ in stub.requests], ["/.well-known/adamant.json", "/moved"])
        stub.requests.clear()
        stub.redirect_once = stub.url + "/moved"
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "only an HTTPS GET"):
            cli.call_tool("adamant_status")
        self.assertEqual([p for _, p, _ in stub.requests], ["/mcp"])

    def test_redirect_loop_ends(self) -> None:
        stub = Stub(self.d / "leaf.pem", self.d / "leaf.key")
        self.addCleanup(stub.close)
        stub.redirect_always = stub.url + "/again"
        status, _, _ = self.client(stub, pin_sha256=self.spki_pin)._request("GET", "/x")
        self.assertEqual(status, 302)
        self.assertLessEqual(len(stub.requests), 6)

    def test_wrong_host_name_is_refused(self) -> None:
        # The CA is trusted and the certificate is genuine, but for another name.
        stub = Stub(self.d / "wronghost.pem", self.d / "leaf.key")
        self.addCleanup(stub.close)
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "verification failed"):
            self.client(stub, ca_file=str(self.d / "ca.pem")).call_tool("adamant_status")
        self.assertEqual(stub.requests, [])

    def test_system_proxies_are_ignored_and_a_named_proxy_sees_no_credential(self) -> None:
        seen: list[bytes] = []
        listener = socket.create_server(("127.0.0.1", 0))
        self.addCleanup(listener.close)

        def accept() -> None:
            with contextlib.suppress(OSError):
                while True:
                    conn, _ = listener.accept()
                    with conn:
                        seen.append(conn.recv(65536))
                        conn.sendall(b"HTTP/1.1 502 no\r\n\r\n")

        threading.Thread(target=accept, daemon=True).start()
        proxy = "http://127.0.0.1:%d" % listener.getsockname()[1]
        with mock.patch.dict(os.environ, {"https_proxy": proxy, "HTTPS_PROXY": proxy, "http_proxy": proxy, "all_proxy": proxy, "no_proxy": ""}):
            self.assertEqual(self.client(self.real, pin_sha256=self.spki_pin).discover(), {"os": "stub"})
        self.assertEqual(seen, [], "the environment's proxy was used")
        with self.assertRaises(OSError):
            self.client(self.real, pin_sha256=self.spki_pin, proxy=proxy).discover()
        self.assertEqual(len(seen), 1)
        self.assertTrue(seen[0].startswith(b"CONNECT "))
        self.assertNotIn(TOKEN.encode(), seen[0])

    def test_other_schemes_are_refused(self) -> None:
        for endpoint in ("file:///etc/hosts", "ftp://127.0.0.1/x", "https://", "https://user:pw@127.0.0.1", "https://127.0.0.1/?a=b"):
            with self.assertRaises(adamantctl.AdamantSecurityError):
                adamantctl.AdamantAgentClient(endpoint, token=TOKEN)

    # -- token sources and the CLI -----------------------------------------------------------------------
    def run_cli(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = adamantctl.main(list(argv))
        return code, out.getvalue(), err.getvalue()

    def test_token_file_and_environment(self) -> None:
        token_file = self.d / "token"
        token_file.write_text(TOKEN + "\n")
        token_file.chmod(0o600)
        code, _, err = self.run_cli("--endpoint", self.real.url, "--pin-sha256", self.spki_pin, "--token-file", str(token_file), "discover")
        self.assertEqual((code, err), (0, ""))
        self.assertTrue(self.real.bearer_seen())
        self.real.requests.clear()
        os.environ["ADAMANT_TOKEN"] = TOKEN
        code, _, err = self.run_cli("--endpoint", self.real.url, "--pin-sha256", self.spki_pin, "discover")
        self.assertEqual((code, err), (0, ""))
        self.assertTrue(self.real.bearer_seen())

    def test_argv_token_is_refused_without_repeating_it(self) -> None:
        for form in (["--token", TOKEN], [f"--token={TOKEN}"]):
            code, out, err = self.run_cli("--endpoint", self.real.url, "--pin-sha256", self.spki_pin, *form, "discover")
            self.assertEqual((code, out), (2, ""))
            self.assertIn("--token was removed", err)
            self.assertNotIn(TOKEN, err)
        self.assertEqual(self.real.requests, [])

    def test_token_file_readable_by_others_is_refused(self) -> None:
        path = self.d / "shared-token"
        path.write_text(TOKEN)
        for mode in (0o644, 0o640, 0o604):
            path.chmod(mode)
            code, _, err = self.run_cli("--endpoint", self.real.url, "--pin-sha256", self.spki_pin, "--token-file", str(path), "discover")
            self.assertEqual(code, 2)
            self.assertIn("chmod 600", err)
            self.assertNotIn(TOKEN, err)
        self.assertEqual(self.real.requests, [])

    def test_children_do_not_inherit_the_token(self) -> None:
        with mock.patch.dict(os.environ, {"ADAMANT_TOKEN": TOKEN, "AWS_SECRET_ACCESS_KEY": "k"}):
            env = adamantctl.safe_run.run(["/usr/bin/env"], timeout=10, text=True).stdout
        self.assertNotIn(TOKEN, env)
        self.assertNotIn("AWS_SECRET", env)

    def test_cli_fails_closed_without_a_trust_anchor(self) -> None:
        code, out, err = self.run_cli("--endpoint", self.onpath.url, "--token-file", str(self._token_file()), "status")
        self.assertEqual((code, out), (2, ""))
        self.assertIn("tls-info", err)
        self.assertEqual(self.onpath.requests, [])
        code, _, err = self.run_cli("--endpoint", self.onpath.url, "--pin-sha256", self.spki_pin, "--token-file", str(self._token_file()), "status")
        self.assertEqual(code, 2)
        self.assertIn("pin mismatch", err)
        self.assertNotIn(TOKEN, err)
        self.assertEqual(self.onpath.requests, [])

    def _token_file(self) -> Path:
        path = self.d / "token2"
        path.write_text(TOKEN)
        path.chmod(0o600)
        return path

    def test_tls_info_reports_pins_and_expiry_without_sending_anything(self) -> None:
        os.environ["ADAMANT_TOKEN"] = TOKEN
        code, out, _ = self.run_cli("--endpoint", self.real.url, "tls-info")
        info = json.loads(out)
        self.assertEqual(code, 0)
        self.assertEqual((info["cert_sha256"], info["spki_sha256"]), (self.cert_pin, self.spki_pin))
        self.assertEqual(info["tls_version"], "TLSv1.3")
        self.assertIs(info["authenticated"], False)
        self.assertIn(info["days_remaining"], (0, 1, 2))
        self.assertEqual(self.real.requests, [], "tls-info must not send a request")
        enddate = _openssl("x509", "-in", str(self.d / "leaf.pem"), "-noout", "-enddate").decode().strip()
        self.assertIn(str(adamantctl.cert_not_after(self.leaf_der).year), enddate)

    def test_der_reader_rejects_garbage(self) -> None:
        for blob in (b"", b"\x30", b"\x30\x82\xff\xff", self.leaf_der[:40], b"\x04\x02ab"):
            with self.assertRaises(ValueError):
                adamantctl.cert_spki_sha256(blob)
            self.assertFalse(adamantctl._pin_matches(blob, self.spki_pin))
            self.assertFalse(adamantctl._pin_matches(blob, self.spki_pin, spki_only=True))

    def test_public_key_pin_option_does_not_take_a_certificate_digest(self) -> None:
        self.assertEqual(self.client(self.real, pin=f"sha256:{self.spki_pin}").discover(), {"os": "stub"})
        self.real.requests.clear()
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "pin mismatch"):
            self.client(self.real, pin=f"sha256:{self.cert_pin}").discover()
        self.assertEqual(self.real.requests, [])
        for bad in (self.spki_pin, "sha256:abcd", "sha512:" + self.spki_pin, f"sha256:{self.spki_pin}00"):
            with self.assertRaises(adamantctl.AdamantSecurityError):
                self.client(self.real, pin=bad)


if __name__ == "__main__":
    unittest.main(verbosity=2)
