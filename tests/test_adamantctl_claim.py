#!/usr/bin/env python3
"""Offline tests for `adamantctl claim`, the pin store and token files (standard library + the `openssl` CLI).

The machine is a loopback TLS server that keeps the kernel's rules: the bootstrap token works once, for rotate_token only.

    python3 tests/test_adamantctl_claim.py
"""
from __future__ import annotations

import contextlib
import http.server
import io
import json
import os
from pathlib import Path
import re
import ssl
import stat
import sys
import tempfile
import threading
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import adamantctl  # noqa: E402

BOOTSTRAP = "Bootstrap-token_for-the-tests-0000000000001"
OWNER = "an-owner-token-from-a-password-manager-01"
BANNER = "ADAMANT-OS/1.0 ARM64 ZERO-SHELL\r\nS[BOOT] GEN1=OK\r\n"


class Machine:
    def __init__(self, cert: Path, key: Path):
        self.owner = ""
        self.bootstrap = BOOTSTRAP
        self.requests: list[tuple[str, str, bytes]] = []
        self.rotate_status = 200
        self.drop_reply = False
        machine = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def _serve(self) -> None:
                body = self.rfile.read(int(self.headers.get("Content-Length") or 0))
                auth = (self.headers.get("Authorization") or "").removeprefix("Bearer ")
                machine.requests.append((self.path, auth, body))
                status = 401
                if self.path == "/_adamant/config" and auth and auth == machine.bootstrap:
                    status = machine.rotate_status
                    new = json.loads(body)
                    # The kernel's rule: the same token twice, and not one shaped like a bootstrap token or a seal.
                    if new.get("rotate_token_confirm") != new["rotate_token"] or re.fullmatch(r"[A-Za-z0-9_-]{43}|cap_.*", new["rotate_token"]):
                        status = 422
                    if status == 200:
                        machine.owner, machine.bootstrap = new["rotate_token"], ""
                elif machine.owner and auth == machine.owner:
                    status = 200
                if machine.drop_reply and self.path == "/_adamant/config":
                    self.close_connection = True
                    return
                reply = b'{"os":"stub"}'
                self.send_response(status)
                self.send_header("Content-Length", str(len(reply)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(reply)

            do_GET = do_POST = _serve

            def log_message(self, *args) -> None:
                pass

        class Server(http.server.ThreadingHTTPServer):
            def handle_error(self, request, client_address) -> None:
                pass

        self.server = Server(("127.0.0.1", 0), Handler)
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.load_cert_chain(str(cert), str(key))
        self.server.socket = ctx.wrap_socket(self.server.socket, server_side=True)
        self.authority = "127.0.0.1:%d" % self.server.server_address[1]
        self.url = "https://" + self.authority
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def close(self) -> None:
        self.server.shutdown()
        self.server.server_close()


class ClaimBase(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory()
        cls.d = Path(cls._tmp.name)
        cls.spki = {}
        for name in ("machine", "other"):
            key, pem = cls.d / f"{name}.key", cls.d / f"{name}.pem"
            adamantctl._openssl("ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(key))
            adamantctl._openssl("req", "-x509", "-new", "-key", str(key), "-sha256", "-days", "2", "-subj", "/CN=adamant.local", "-out", str(pem))
            cls.spki[name] = adamantctl.cert_spki_sha256(adamantctl._openssl("x509", "-in", str(pem), "-outform", "DER"))

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    def setUp(self) -> None:
        self.home = Path(tempfile.mkdtemp(dir=self.d))
        env = mock.patch.dict(os.environ, {"XDG_CONFIG_HOME": str(self.home / "config")})
        env.start()
        self.addCleanup(env.stop)
        os.environ.pop("ADAMANT_TOKEN", None)
        self.machine = Machine(self.d / "machine.pem", self.d / "machine.key")
        self.addCleanup(self.machine.close)
        self.store = adamantctl.PinStore()
        self.out = self.home / "owner"

    def line(self, token: str = BOOTSTRAP, spki: str | None = None) -> str:
        return f"[BOOTSTRAP] token={token} spki-sha256={spki or self.spki['machine']}\r\n"

    def run_cli(self, *argv: str, stdin: str = "") -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err), mock.patch("sys.stdin", io.StringIO(stdin)):
            code = adamantctl.main(["--endpoint", self.machine.url, *argv])
        return code, out.getvalue(), err.getvalue()


class Claim(ClaimBase):
    def test_claim_rotates_stores_and_prints_no_secret(self) -> None:
        code, out, err = self.run_cli("claim", "--console", "-", stdin=BANNER + self.line())
        self.assertEqual((code, err), (0, ""))
        report = json.loads(out)
        path = Path(report["owner_token_file"])
        token = path.read_text().strip()
        self.assertEqual(token, self.machine.owner)
        self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o600)
        self.assertEqual(stat.S_IMODE(self.store.path.stat().st_mode), 0o600)
        self.assertEqual(stat.S_IMODE(self.store.path.parent.stat().st_mode), 0o700)
        self.assertNotIn(token, out)
        self.assertNotIn(BOOTSTRAP, out)
        self.assertGreaterEqual(len(token), 43)
        self.assertEqual(self.store.get(self.machine.authority), self.spki["machine"])
        # The stored pin and token are enough for the next call.
        code, out, err = self.run_cli("--token-file", str(path), "discover")
        self.assertEqual((code, json.loads(out)), (0, {"os": "stub"}), err)

    def test_owner_token_from_stdin_and_shown_only_when_asked(self) -> None:
        console = self.home / "console"
        console.write_text(self.line())
        code, out, _ = self.run_cli("claim", "--console", str(console), "--owner-token-file", "-", "--token-out", str(self.out), "--show-token", stdin=OWNER + "\n")
        self.assertEqual(code, 0)
        self.assertEqual((self.machine.owner, self.out.read_text()), (OWNER, OWNER + "\n"))
        self.assertEqual(json.loads(out)["owner_token"], OWNER)

    def test_another_server_gets_nothing(self) -> None:
        console = self.line(spki=self.spki["other"])
        code, out, err = self.run_cli("claim", "--console", "-", "--token-out", str(self.out), stdin=console)
        self.assertEqual((code, out), (2, ""))
        self.assertIn("pin mismatch", err)
        self.assertEqual(self.machine.requests, [], "a credential reached a server with another key")
        self.assertFalse(self.out.exists())
        self.assertNotIn(BOOTSTRAP, err)

    def test_cleartext_endpoint_is_refused(self) -> None:
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "HTTPS"):
            adamantctl.claim(self.machine.url.replace("https", "http"), self.line(), store=self.store, token_out=self.out)
        self.assertEqual(self.machine.requests, [])

    def test_a_used_bootstrap_token_is_reported_as_a_takeover(self) -> None:
        adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.out)
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "taken over"):
            adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.home / "second")
        self.assertFalse((self.home / "second").exists())

    def test_a_rejected_rotation_is_not_reported_as_a_takeover(self) -> None:
        self.machine.rotate_status = 422
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "did not accept the rotation .HTTP 422") as caught:
            adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.out)
        self.assertNotIn("taken over", str(caught.exception))
        self.assertFalse(self.out.exists())

    def test_generated_tokens_have_a_shape_the_kernel_accepts(self) -> None:
        for _ in range(200):
            token = adamantctl.new_owner_token()
            self.assertEqual(adamantctl.check_owner_token(token), token)
            self.assertNotRegex(token, r"^(cap_.*|[A-Za-z0-9_-]{43})$")
        for shaped in ("A" * 43, "-_" * 21 + "z"):
            with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "shape of a bootstrap token"):
                adamantctl.check_owner_token(shaped)

    def test_lost_reply_keeps_the_token(self) -> None:
        self.machine.drop_reply = True
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "may or may not"):
            adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.out)
        self.assertEqual(self.out.read_text().strip(), self.machine.owner)

    def test_failed_commit_keeps_the_token(self) -> None:
        self.machine.rotate_status = 507
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "could not complete"):
            adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.out)
        self.assertTrue(self.out.exists())

    def test_an_existing_token_file_is_never_overwritten(self) -> None:
        self.out.write_text("the token of another machine")
        os.symlink(self.home / "nowhere", self.home / "dangling")
        for path in (self.out, self.home / "dangling"):
            with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "already exists"):
                adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=path)
        self.assertEqual(self.machine.requests, [])
        self.assertEqual(self.out.read_text(), "the token of another machine")

    def test_other_credentials_and_double_stdin_are_refused(self) -> None:
        for extra in (["--insecure"], ["--pin", "sha256:" + self.spki["machine"]], ["--token-file", "-"]):
            code, _, _ = self.run_cli(*extra, "claim", "--console", "-", stdin=self.line())
            self.assertEqual(code, 2)
        code, _, _ = self.run_cli("claim", "--console", "-", "--owner-token-file", "-", stdin=self.line())
        self.assertEqual(code, 2)
        self.assertEqual(self.machine.requests, [])

    def test_weak_or_unusable_owner_tokens_are_refused(self) -> None:
        for bad in ("short", "x" * 96, "has a space in it and is long enough....", 'quote"quote"quote"quote"quote"quote"', "cap_" + "0" * 40, BOOTSTRAP):
            with self.assertRaises(adamantctl.AdamantSecurityError):
                adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.out, owner_token=bad)
        self.assertEqual(self.machine.requests, [])


class Console(ClaimBase):
    def test_only_the_latest_boot_counts(self) -> None:
        old = BANNER + self.line(token="A" * 43, spki="1" * 64)
        self.assertEqual(adamantctl.parse_bootstrap(old + BANNER + self.line()), (BOOTSTRAP, self.spki["machine"]))
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "latest boot"):
            adamantctl.parse_bootstrap(old + BANNER + "[NET] ipv4=192.0.2.1\r\n")

    def test_aws_json_output(self) -> None:
        doc = json.dumps({"InstanceId": "i-0", "Output": BANNER + self.line(), "Timestamp": "2026-12-23T00:00:00Z"}, indent=2)
        self.assertEqual(adamantctl.parse_bootstrap(doc)[0], BOOTSTRAP)

    def test_ambiguous_or_malformed_lines_are_refused(self) -> None:
        good = self.line()
        for text in (
            "",
            good + self.line(token="B" * 43),
            good.replace("token=", "token= "),
            good.replace(BOOTSTRAP, BOOTSTRAP[:-1]),
            good.replace(BOOTSTRAP, BOOTSTRAP + "x"),
            good.upper(),
            "GET /" + good,
            good.rstrip() + " trailing\r\n",
            good.replace(self.spki["machine"], "0" * 63),
        ):
            with self.assertRaises(adamantctl.AdamantSecurityError, msg=repr(text)):
                adamantctl.parse_bootstrap(text)


class Pins(ClaimBase):
    def test_a_changed_key_is_not_accepted_silently(self) -> None:
        self.store.set(self.machine.authority, self.spki["other"])
        with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "already pinned to a different key"):
            adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.out)
        self.assertEqual(self.machine.requests, [])
        self.assertFalse(self.out.exists())
        code, out, _ = self.run_cli("pins", "--forget")
        self.assertEqual((code, json.loads(out)["pin"]), (0, None))
        adamantctl.claim(self.machine.url, self.line(), store=self.store, token_out=self.out)

    def test_the_stored_pin_is_used_and_enforced(self) -> None:
        token = self.home / "t"
        token.write_text(OWNER)
        token.chmod(0o600)
        self.machine.owner = OWNER
        code, _, err = self.run_cli("--token-file", str(token), "discover")
        self.assertEqual(code, 2, "a self-signed server was accepted without a pin")
        self.run_cli("pins", "--set", "sha256:" + self.spki["machine"])
        code, _, err = self.run_cli("--token-file", str(token), "discover")
        self.assertEqual((code, err), (0, ""))
        self.run_cli("pins", "--forget")
        self.run_cli("pins", "--set", "sha256:" + self.spki["other"])
        self.machine.requests.clear()
        code, _, err = self.run_cli("--token-file", str(token), "discover")
        self.assertEqual(code, 2)
        self.assertIn("pin mismatch", err)
        self.assertEqual(self.machine.requests, [])

    def test_a_store_others_can_write_is_refused(self) -> None:
        self.store.set("h:443", "a" * 64)
        self.assertEqual(self.store.get("h:443"), "a" * 64)
        for mode in (0o666, 0o644, 0o620):
            self.store.path.chmod(mode)
            with self.assertRaisesRegex(adamantctl.AdamantSecurityError, "chmod 600"):
                self.store.get("h:443")
            self.assertEqual(self.run_cli("discover")[0], 2)
        self.store.path.chmod(0o600)
        for text in ("{", "[]", '{"schema":2,"pins":{}}', '{"schema":1,"pins":{"h:443":"zz"}}', '{"schema":1,"pins":{"h:443":7}}'):
            self.store.path.write_text(text)
            with self.assertRaises(adamantctl.AdamantSecurityError):
                self.store.load()


if __name__ == "__main__":
    unittest.main(verbosity=2)
