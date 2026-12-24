"""M-21, M-23, M-25, L-09: the Marketplace kit, the live check of baifai.dev, and the registry entry. No network."""
from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import socket
import ssl
import sys
import tempfile
import threading
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "cloud/aws/marketplace"), str(ROOT / "cloud/aws"), str(ROOT / "tools")]
import adamantctl  # noqa: E402
import artifacts  # noqa: E402
import publish  # noqa: E402
import safe_run  # noqa: E402
import verify_ami  # noqa: E402
import verify_live_baifai_dev as live  # noqa: E402

TEMPLATE = (ROOT / "cloud/aws/marketplace/cloudformation.yaml").read_text()


class Template(unittest.TestCase):
    def test_the_template_passes_and_each_weakening_fails(self) -> None:
        self.assertEqual([n for n, ok in verify_ami.template_checks(TEMPLATE).items() if not ok], [])
        for check, old, new in (
            ("operator_network_has_no_default", "    AllowedPattern:", "    Default: 10.0.0.0/8\n    AllowedPattern:"),
            ("operator_network_refuses_the_world", "/([89]|[12][0-9]|3[0-2])", "/([0-9]|[12][0-9]|3[0-2])"),
            ("world_access_only_on_request", "CidrIp: !Ref AgentControlCidr", "CidrIp: 0.0.0.0/0"),
            ("world_access_only_on_request", 'Default: "no"', 'Default: "yes"'),
            ("only_ports_80_and_443", "FromPort: 443\n          ToPort: 443", "FromPort: 22\n          ToPort: 443"),
            ("imdsv2_required", "HttpTokens: required", "HttpTokens: optional"),
            ("instance_id_is_no_credential", "It is not a credential.", "Use it as the first token."),
        ):
            with self.subTest(check=check, new=new):
                self.assertIn(old, TEMPLATE)
                self.assertFalse(verify_ami.template_checks(TEMPLATE.replace(old, new, 1))[check])
        with self.assertRaises(RuntimeError):  # a rule in a form the check cannot read is not skipped
            verify_ami.template_checks(TEMPLATE.replace("- IpProtocol: tcp\n", "- IpProtocol: tcp\n          CidrIpv6: ::/0\n", 1))

    def test_the_operator_network_pattern(self) -> None:
        pattern = re.search(r'AllowedPattern: "(.*)"', TEMPLATE)[1]
        for good in ("203.0.113.7/32", "10.0.0.0/8", "192.168.1.0/24"):
            self.assertTrue(re.fullmatch(pattern, good), good)
        for bad in ("0.0.0.0/0", "0.0.0.0/1", "10.0.0.0/7", "::/0", "300.1.1.1/32", "10.0.0.0", "10.0.0.0/33", "0.0.0.0/0,10.0.0.0/8", ""):
            self.assertFalse(re.fullmatch(pattern, bad), bad)


class Image(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "target/adamant"
        self.out.mkdir(parents=True)
        template = self.root / verify_ami.TEMPLATE.relative_to(ROOT)
        template.parent.mkdir(parents=True)
        template.write_text(TEMPLATE)
        self.make()

    def make(self, kind: str = artifacts.RELEASE, extra: bytes = b"", **manifest) -> None:
        for old in (*self.out.glob("*"), *self.root.glob("target/*.raw")):
            old.unlink()
        efi = b"MZ" + bytes(38) + artifacts.MARK[kind] + b"code" + extra
        raw = b"disk" + efi
        (self.out / artifacts.EFI_NAME[kind]).write_bytes(efi)
        (self.root / "target" / artifacts.DISK_NAME[kind]).write_bytes(raw)
        sha = hashlib.sha256(efi).hexdigest()
        body = {
            "build": kind, "pe_efi": {"efi_sha256": sha}, "total_proven": True, "baifai_functions": 2, "lean4_proof": {"functions": 2, "theorems": 5},
            "test_suites_passed": 3, "purity": {"c_bytes": 0, "rust_bytes": 0, "go_bytes": 0}, **manifest,
        }
        (self.out / "build_manifest.json").write_text(json.dumps(body))
        disk = {"efi_sha256": sha, "disk_sha256": hashlib.sha256(raw).hexdigest(), "fsck_msdos_verified": True}
        (self.out / "disk_manifest.json").write_text(json.dumps(disk))

    def verify(self, **kw) -> dict:
        return verify_ami.verify_marketplace_compliance(root=self.root, **kw)

    def test_a_release_passes_and_says_that_the_gate_did_not_run(self) -> None:
        self.assertEqual(self.verify()["release_gate"], "not run")

    def test_a_development_image_is_refused(self) -> None:
        self.make(artifacts.DEVELOPMENT)
        with self.assertRaisesRegex(RuntimeError, "development build"):
            self.verify()
        renamed = (self.out / "BOOTAA64.DEV.EFI").rename(self.out / "BOOTAA64.EFI")
        with self.assertRaises(RuntimeError):
            self.verify()
        self.assertTrue(renamed.exists())

    def test_unproven_untested_or_swapped_images_are_refused(self) -> None:
        for change in ({"total_proven": False}, {"lean4_proof": {"skipped": True}}, {"test_suites_passed": 0}, {"pe_efi": {"efi_sha256": "0" * 64}},
                       {"purity": {"c_bytes": 1, "rust_bytes": 0, "go_bytes": 0}}):
            with self.subTest(change=change):
                self.make(**change)
                with self.assertRaisesRegex(RuntimeError, "manifest_describes"):
                    self.verify()
        self.make()
        raw = self.root / "target" / artifacts.DISK_NAME[artifacts.RELEASE]
        raw.write_bytes(raw.read_bytes() + b"more")
        with self.assertRaisesRegex(RuntimeError, "disk_was_made_from_this_image"):
            self.verify()

    def test_a_credential_in_the_disk_is_found(self) -> None:
        # Put together here, so that no scanner takes this file for a leak.
        for name, value in {
            "private key": b"-----BEGIN EC PRIVATE " + b"KEY-----", "AWS access key": b"AKIA" + b"Q" * 16, "SSH public key": b"ssh-ed25519 " + b"AAAA" + b"C" * 44,
            "password hash": b"$6$" + b"s" * 24, "bootstrap token": b"[BOOTSTRAP] token=" + b"B" * 43, "GitHub token": b"ghp_" + b"a" * 36,
        }.items():
            with self.subTest(name=name):
                self.make(extra=b"\0" + value)
                with self.assertRaisesRegex(RuntimeError, name):
                    self.verify()

    def test_release_runs_the_gate(self) -> None:
        with mock.patch.object(verify_ami.release_gate, "require_verified_build", side_effect=RuntimeError("gate says no")) as gate:
            with self.assertRaisesRegex(RuntimeError, "gate says no"):
                self.verify(release=True)
        gate.assert_called_once_with(self.out, local_build=True, root=self.root)


class Publish(unittest.TestCase):
    ROLE = "arn:aws:iam::123456789012:role/AWSMarketplaceAmiIngestion"

    def test_the_payload_describes_the_claim_and_opens_nothing_to_the_world(self) -> None:
        text = json.dumps(publish.build_changeset("ami-0123456789", self.ROLE))
        self.assertIn("claim --console -", text)
        self.assertNotIn("0.0.0.0/0", text)
        self.assertNotRegex(text, r"Bearer <?Instance")

    def test_submission_needs_the_gate_and_the_lineage(self) -> None:
        sent = mock.Mock(return_value={"ChangeSetId": "x"})
        with mock.patch.object(publish.deploy_ec2, "aws_json", sent), mock.patch.object(publish.verify_ami, "verify_marketplace_compliance") as checks, \
                mock.patch.object(publish.deploy_ec2, "require_lineage") as lineage, contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            argv = ["--submit", "--ami-id", "ami-0123456789", "--access-role-arn", self.ROLE]
            checks.return_value = {"efi_sha256": "e" * 64}
            checks.side_effect = RuntimeError("development build")
            self.assertEqual(publish.main(argv), 1)
            checks.side_effect = None
            lineage.side_effect = RuntimeError("another image")
            self.assertEqual(publish.main(argv), 1)
            lineage.side_effect = None
            self.assertEqual(publish.main(argv[:-2]), 1)  # the placeholder account
            sent.assert_not_called()
            self.assertEqual(publish.main(argv), 0)
        checks.assert_called_with(release=True)
        lineage.assert_called_with("us-east-1", "ami-0123456789", "e" * 64)
        sent.assert_called_once()


class LiveSite(unittest.TestCase):
    """verify_live_baifai_dev against a loopback server with a key of its own."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cert, key = Path(tmp.name) / "cert.pem", Path(tmp.name) / "key.pem"
        safe_run.run(
            [adamantctl._find_openssl(), "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-keyout", str(key), "-out", str(cert),
             "-days", "2", "-subj", "/CN=baifai.dev", "-addext", "subjectAltName=DNS:baifai.dev"], timeout=60, check=True,
        )
        cls.pin = adamantctl.cert_spki_sha256(ssl.PEM_cert_to_DER_cert(cert.read_text()))
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.load_cert_chain(cert, key)
        cls.received: list[bytes] = []
        cls.listener = socket.create_server(("127.0.0.1", 0))
        cls.addClassCleanup(cls.listener.close)

        def serve() -> None:
            while True:
                try:
                    raw, _ = cls.listener.accept()
                except OSError:
                    return
                with contextlib.suppress(OSError), raw, ctx.wrap_socket(raw, server_side=True) as tls:
                    tls.settimeout(5)
                    data = tls.recv(4096)
                    cls.received.append(data)
                    if data:
                        tls.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")

        threading.Thread(target=serve, daemon=True).start()

    def get(self, pin: str | None):
        self.received.clear()
        return live.raw_http_request("127.0.0.1", self.listener.getsockname()[1], True, pin, "baifai.dev", "GET", "/", {}, timeout=5)

    def test_the_pinned_server_is_accepted(self) -> None:
        self.assertEqual(self.get(self.pin)[0:3:2], (200, b"ok"))

    def test_another_key_or_an_unknown_ca_gets_no_request(self) -> None:
        with self.assertRaisesRegex(live.LiveCheckFailed, "Nothing was sent"):
            self.get("0" * 64)
        self.assertEqual(b"".join(self.received), b"")
        with self.assertRaises(ssl.SSLCertVerificationError):
            self.get(None)
        self.assertEqual(b"".join(self.received), b"")

    def test_an_address_without_a_pin_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict("os.environ", {"XDG_CONFIG_HOME": tmp}), \
                mock.patch.object(sys, "argv", ["x", "--connect-ip", "127.0.0.1"]), contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(live.main(), 1)
        self.assertIn("claim the machine first", err.getvalue())


class Statements(unittest.TestCase):
    def test_no_report_states_a_result_nobody_computed(self) -> None:
        """A literal True under a name that sounds like a finding is an attestation without a check."""
        allowed = {
            ("cloud/aws/deploy_ec2.py", "ok"), ("cloud/aws/deploy_ec2.py", "DeleteOnTermination"), ("cloud/aws/deploy_ec2.py", "commit"),
            ("cloud/aws/deploy_ec2.py", "full"),  # an argument of adamant_status
            ("tools/verify_live_baifai_dev.py", "verified"),  # reached only if no requirement raised
        }
        found = set()
        for rel in ("cloud/aws/deploy_ec2.py", "cloud/aws/measure.py", "cloud/aws/marketplace/verify_ami.py", "cloud/aws/marketplace/publish.py", "tools/verify_live_baifai_dev.py"):
            for node in ast.walk(ast.parse((ROOT / rel).read_text())):
                if isinstance(node, ast.Dict):
                    found |= {(rel, k.value) for k, v in zip(node.keys, node.values) if isinstance(k, ast.Constant) and isinstance(v, ast.Constant) and isinstance(v.value, bool)}
                self.assertNotIsInstance(node, ast.Assert, f"{rel}:{getattr(node, 'lineno', 0)}: python -O removes an assert")
        self.assertEqual(found, allowed)

    def test_no_script_or_text_treats_the_instance_id_as_a_credential(self) -> None:
        bad = re.compile(r"Bearer\s*[\"']?\s*[<{$+]+\s*(?:instance|iid)|(?:token|TOKEN)\s*=\s*[\"'<{$]*\s*(?:instance_?id|iid)\b|cap_token_or_instance_id|bootstrap (?:admin )?token = |bootstrap_admin_token", re.I)
        for path in (*ROOT.glob("*.md"), *ROOT.glob("docs/*.md"), *ROOT.glob("cloud/**/*"), *ROOT.glob("tools/verify_live*"), ROOT / "tools/adamantctl.py", ROOT / "server.json"):
            if path.is_file() and path.suffix in (".md", ".py", ".yaml", ".json"):
                for number, line in enumerate(path.read_text().splitlines(), 1):
                    self.assertNotRegex(line, bad, f"{path.relative_to(ROOT)}:{number}")

    def test_the_registry_icon_is_a_fixed_file(self) -> None:
        entry = json.loads((ROOT / "server.json").read_text())
        for icon in entry["icons"]:
            m = re.fullmatch(r"https://raw\.githubusercontent\.com/tommac/adamant/([0-9a-f]{40})/(docs/[\w.-]+)", icon["src"])
            self.assertTrue(m, f"{icon['src']} can change without a change here")
            here = (ROOT / m[2]).read_bytes()
            self.assertEqual(here[:8], b"\x89PNG\r\n\x1a\n")
            size = "x".join(str(int.from_bytes(here[at : at + 4], "big")) for at in (16, 20))
            self.assertEqual((icon["mimeType"], icon["sizes"]), ("image/png", [size]))
            r = safe_run.run(["git", "-C", str(ROOT), "rev-parse", "--verify", "--quiet", f"{m[1]}:{m[2]}"], timeout=30, text=True)
            if r.returncode == 0:  # a shallow clone does not have the commit
                want = hashlib.sha1(b"blob %d\0" % len(here) + here).hexdigest()
                self.assertEqual(r.stdout.strip(), want, "the icon at that commit is another picture")


if __name__ == "__main__":
    unittest.main()
