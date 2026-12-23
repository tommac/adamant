#!/usr/bin/env python3
"""Adamant OS 1.0 — Zero-Shell AI Agent SDK & Binary ACP / 21-Tool MCP Client (`adamantctl`).

Designed for autonomous AI agents operating bare-metal Adamant OS instances over Native TLS 1.3 (:443):
  - Binary Machine-to-Machine ACP Frames (`POST /_acp`, 64-byte `ADMNTACP` state-vector & Merkle protocol)
  - 21-Tool Plan 9 / 9front Synthetic Namespace MCP Portal (`POST /mcp`)
  - Factotum zero-key-exposure Ed25519 attestation & attenuated per-agent `rfork` capability minting
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import ipaddress
import json
import os
from pathlib import Path
import re
import shutil
import ssl
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

ACP_MAGIC = 0x504341544E4D4441  # b"ADMNTACP"
LE_PROD_DIRECTORY = "https://acme-v02.api.letsencrypt.org/directory"
LE_STAGING_DIRECTORY = "https://acme-staging-v02.api.letsencrypt.org/directory"


def _is_ip_host(endpoint: str) -> bool:
    host = urllib.parse.urlparse(endpoint).hostname or ""
    try:
        ipaddress.ip_address(host)
        return True
    except ValueError:
        return False


class AdamantAgentClient:
    """Zero-dependency TLS 1.3 Agent SDK for Adamant OS (`/mcp` + binary `/_acp`)."""

    def __init__(self, endpoint: str, token: str | None = None, timeout: float = 20.0, insecure: bool = False):
        if "://" not in endpoint:
            endpoint = f"https://{endpoint}"
        self.base = endpoint.rstrip("/")
        self.token = token or os.environ.get("ADAMANT_TOKEN")
        self.timeout = timeout
        self._rpc_id = 0
        self.ssl_ctx = ssl.create_default_context()
        # Use strict system CA verification on DNS domain names unless --insecure or bare IP bootstrap
        if insecure or _is_ip_host(self.base):
            self.ssl_ctx.check_hostname = False
            self.ssl_ctx.verify_mode = ssl.CERT_NONE
        if hasattr(ssl, "TLSVersion"):
            self.ssl_ctx.minimum_version = ssl.TLSVersion.TLSv1_3

    def _request(
        self,
        method: str,
        path: str,
        body: bytes | None = None,
        content_type: str = "application/json",
    ) -> tuple[int, dict[str, str], bytes]:
        headers = {"User-Agent": "AdamantAgentSDK/1.0"}
        if body is not None:
            headers["Content-Type"] = content_type
        if self.token:
            headers["Authorization"] = f"Bearer {self.token}"
        req = urllib.request.Request(f"{self.base}{path}", data=body, headers=headers, method=method)
        ctx = self.ssl_ctx if self.base.startswith("https://") else None
        try:
            with urllib.request.urlopen(req, timeout=self.timeout, context=ctx) as resp:
                return resp.status, {k.lower(): v for k, v in resp.headers.items()}, resp.read()
        except urllib.error.HTTPError as e:
            return e.code, {k.lower(): v for k, v in e.headers.items()}, e.read()

    def discover(self) -> dict:
        _, _, raw = self._request("GET", "/.well-known/adamant.json")
        return json.loads(raw.decode("utf-8"))

    def metrics(self) -> str:
        _, _, raw = self._request("GET", "/metrics")
        return raw.decode("utf-8")

    def mcp_rpc(self, method: str, params: dict | None = None) -> dict:
        self._rpc_id += 1
        payload = json.dumps(
            {"jsonrpc": "2.0", "id": self._rpc_id, "method": method, "params": params or {}}
        ).encode("utf-8")
        status, _, raw = self._request("POST", "/mcp", payload)
        parsed = json.loads(raw.decode("utf-8")) if raw else {"http_status": status}
        return parsed

    def call_tool(self, name: str, arguments: dict | None = None) -> dict:
        resp = self.mcp_rpc("tools/call", {"name": name, "arguments": arguments or {}})
        if "error" in resp:
            return {"ok": False, "rpc_error": resp["error"]}
        res = resp.get("result", {})
        content = res.get("content", [])
        if content and "text" in content[0]:
            try:
                data = json.loads(content[0]["text"])
                data["_is_error"] = res.get("isError", False)
                return data
            except json.JSONDecodeError:
                return {"ok": not res.get("isError", False), "text": content[0]["text"]}
        return res

    def acp_frame(
        self,
        opcode: int,
        flags: int = 0,
        arg0: int = 0,
        arg1: int = 0,
        payload: bytes = b"",
        cap_meta: int = 0,
        cap_mac: int = 0,
    ) -> dict:
        """Send a raw 64-byte binary machine-to-machine `ADMNTACP` frame to `POST /_acp`."""
        hdr = struct.pack(
            "<QIIQQQQQ",
            ACP_MAGIC,
            opcode,
            flags,
            cap_meta,
            cap_mac,
            arg0,
            arg1,
            len(payload),
        )
        # Note: offset +0x30 is reserved0, +0x38 is payload_len -> 8 fields: Q(8) I(4) I(4) Q(8) Q(8) Q(8) Q(8) Q(8) = 56B!
        # Let's pack exact 64B header: <QIIQQQQQQ (8 + 4 + 4 + 8*6 = 64 bytes)!
        hdr = struct.pack(
            "<QIIQQQQQQ",
            ACP_MAGIC,
            opcode,
            flags,
            cap_meta,
            cap_mac,
            arg0,
            arg1,
            0,
            len(payload),
        )
        assert len(hdr) == 64
        http_status, _, raw = self._request("POST", "/_acp", hdr + payload, "application/octet-stream")
        if len(raw) < 64:
            return {"ok": False, "http_status": http_status, "raw_len": len(raw)}
        magic, status, rlen, exec_state, result_u64 = struct.unpack_from("<QIIQQ", raw, 0)
        merkle_root = raw[32:64].hex()
        body = raw[64 : 64 + rlen]
        return {
            "ok": magic == ACP_MAGIC and status in (200, 201),
            "status": status,
            "exec_state_hex": f"0x{exec_state:016x}",
            "result_u64": result_u64,
            "merkle_root_sha256": merkle_root,
            "payload_hex": body.hex(),
            "payload_utf8": body.decode("utf-8", errors="replace") if rlen and opcode == 2 else None,
        }


def _b64u(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def _der_len(n: int) -> bytes:
    if n < 0x80:
        return bytes([n])
    if n <= 0xFF:
        return bytes([0x81, n])
    return bytes([0x82, (n >> 8) & 0xFF, n & 0xFF])


def _der_tlv(tag: int, body: bytes) -> bytes:
    return bytes([tag]) + _der_len(len(body)) + body


def _find_openssl() -> str:
    for cand in ("/opt/homebrew/bin/openssl", shutil.which("openssl") or "", "/usr/bin/openssl"):
        if cand and Path(cand).exists():
            return cand
    raise FileNotFoundError("openssl CLI required for local ACME account JWS signing")


def _der_ecdsa_to_p1363(der: bytes) -> bytes:
    if len(der) < 8 or der[0] != 0x30:
        raise ValueError("Invalid DER ECDSA signature")
    idx = 2 if der[1] < 0x80 else 2 + (der[1] & 0x7F)
    parts: list[bytes] = []
    for _ in range(2):
        if der[idx] != 0x02:
            raise ValueError("Expected ASN.1 INTEGER in ECDSA signature")
        ln = der[idx + 1]
        raw = der[idx + 2 : idx + 2 + ln].lstrip(b"\x00")
        if len(raw) > 32:
            raise ValueError("P-256 coordinate > 32 bytes")
        parts.append(raw.rjust(32, b"\x00"))
        idx += 2 + ln
    return parts[0] + parts[1]


def build_factotum_csr_der(
    cli: AdamantAgentClient,
    domain: str,
    sans: list[str] | None = None,
) -> tuple[bytes, str]:
    """Build a PKCS#10 DER CSR signed in-enclave by Adamant OS Factotum (`sign_p256` — private key never exported!)."""
    fac = cli.call_tool("adamant_factotum", {"op": "pubkeys"})
    if not fac.get("ok") or "p256_pub" not in fac:
        raise RuntimeError(f"Failed to read Factotum P-256 public key: {fac}")
    pub65 = bytes.fromhex(fac["p256_pub"])
    if len(pub65) != 65 or pub65[0] != 0x04:
        raise ValueError(f"Unexpected uncompressed P-256 public key length: {len(pub65)}")

    all_dns = [domain] + [s for s in (sans or []) if s and s != domain]
    dom_b = domain.encode("ascii")
    version = bytes([0x02, 0x01, 0x00])
    cn_atv = _der_tlv(0x30, bytes.fromhex("0603550403") + _der_tlv(0x0C, dom_b))
    subject = _der_tlv(0x30, _der_tlv(0x31, cn_atv))

    alg_id = _der_tlv(0x30, bytes.fromhex("06072a8648ce3d020106082a8648ce3d030107"))
    spki = _der_tlv(0x30, alg_id + _der_tlv(0x03, b"\x00" + pub65))

    san_entries = b"".join(_der_tlv(0x82, d.encode("ascii")) for d in all_dns)
    san_value = _der_tlv(0x30, san_entries)
    san_ext = _der_tlv(0x30, bytes.fromhex("0603551d11") + _der_tlv(0x04, san_value))
    ext_req = _der_tlv(
        0x30,
        bytes.fromhex("06092a864886f70d01090e") + _der_tlv(0x31, _der_tlv(0x30, san_ext)),
    )
    attrs = _der_tlv(0xA0, ext_req)
    csr_info = _der_tlv(0x30, version + subject + spki + attrs)

    sig_res = cli.call_tool("adamant_factotum", {"op": "sign_p256", "data_hex": csr_info.hex()})
    if not sig_res.get("ok") or "signature_der" not in sig_res:
        raise RuntimeError(f"Factotum in-enclave P-256 CSR signing failed: {sig_res}")
    sig_der = bytes.fromhex(sig_res["signature_der"])
    sig_alg = bytes.fromhex("300a06082a8648ce3d040302")
    csr_der = _der_tlv(0x30, csr_info + sig_alg + _der_tlv(0x03, b"\x00" + sig_der))

    openssl_bin = _find_openssl()
    chk = subprocess.run(
        [openssl_bin, "req", "-inform", "DER", "-noout", "-verify"],
        input=csr_der,
        capture_output=True,
    )
    if chk.returncode != 0:
        raise RuntimeError(f"Local OpenSSL PKCS#10 CSR signature verification failed: {chk.stderr.decode()}")
    return csr_der, fac["p256_pub"]


def pem_chain_to_tls13_cert_list(pem_text: str) -> tuple[bytes, int]:
    """Convert a PEM certificate chain (`Leaf + Intermediate(s)`) into RFC 8446 TLS 1.3 `certificate_list` bytes."""
    blocks = re.findall(
        r"-----BEGIN CERTIFICATE-----\s*(.*?)\s*-----END CERTIFICATE-----",
        pem_text,
        flags=re.DOTALL,
    )
    if not blocks:
        raise ValueError("No PEM certificates found in ACME response")
    out = bytearray()
    for b64_body in blocks:
        der = base64.b64decode("".join(b64_body.split()))
        out.extend(len(der).to_bytes(3, "big"))
        out.extend(der)
        out.extend(b"\x00\x00")
    return bytes(out), len(blocks)


def acme_issue_certificate(
    cli: AdamantAgentClient,
    domain: str,
    sans: list[str] | None = None,
    directory_url: str = LE_PROD_DIRECTORY,
    commit: bool = True,
) -> dict:
    """Provision and hot-load a public Let's Encrypt X.509v3 certificate chain with zero private-key export."""
    openssl_bin = _find_openssl()
    all_dns = [domain] + [s for s in (sans or []) if s and s != domain]
    csr_der, factotum_p256_pub = build_factotum_csr_der(cli, domain, sans=all_dns[1:])

    with tempfile.TemporaryDirectory() as td:
        acct_key = Path(td) / "acme_account.pem"
        subprocess.run(
            [openssl_bin, "ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(acct_key)],
            check=True,
            capture_output=True,
        )
        pub_der = subprocess.check_output(
            [openssl_bin, "pkey", "-in", str(acct_key), "-pubout", "-outform", "DER"]
        )
        acct_pub65 = pub_der[-65:]
        assert acct_pub65[0] == 0x04
        jwk = {
            "crv": "P-256",
            "kty": "EC",
            "x": _b64u(acct_pub65[1:33]),
            "y": _b64u(acct_pub65[33:65]),
        }
        jwk_canon = json.dumps(jwk, sort_keys=True, separators=(",", ":")).encode("ascii")
        thumbprint = _b64u(hashlib.sha256(jwk_canon).digest())

        acme_ssl = ssl.create_default_context()

        def http_raw(url: str, method: str = "GET", data: bytes | None = None, headers: dict | None = None):
            req = urllib.request.Request(url, data=data, headers=headers or {}, method=method)
            try:
                with urllib.request.urlopen(req, timeout=30, context=acme_ssl) as r:
                    return r.status, dict(r.headers), r.read()
            except urllib.error.HTTPError as e:
                return e.code, dict(e.headers), e.read()

        _, _, dir_raw = http_raw(directory_url)
        directory = json.loads(dir_raw.decode("utf-8"))
        nonce_pool: list[str] = []

        def get_nonce() -> str:
            if nonce_pool:
                return nonce_pool.pop()
            _, hdrs, _ = http_raw(directory["newNonce"], method="HEAD")
            for k, v in hdrs.items():
                if k.lower() == "replay-nonce":
                    return v
            raise RuntimeError("ACME server did not return Replay-Nonce")

        def sign_es256(signing_input: bytes) -> bytes:
            der_sig = subprocess.check_output(
                [openssl_bin, "dgst", "-sha256", "-sign", str(acct_key)],
                input=signing_input,
            )
            return _der_ecdsa_to_p1363(der_sig)

        def acme_post(url: str, payload: dict | str | None, kid: str | None = None, accept: str = "application/json"):
            for attempt in range(3):
                protected: dict[str, object] = {"alg": "ES256", "nonce": get_nonce(), "url": url}
                if kid:
                    protected["kid"] = kid
                else:
                    protected["jwk"] = jwk
                prot_b64 = _b64u(json.dumps(protected, separators=(",", ":")).encode("utf-8"))
                if payload is None:
                    pay_b64 = ""
                else:
                    pay_bytes = json.dumps(payload, separators=(",", ":")).encode("utf-8")
                    pay_b64 = _b64u(pay_bytes)
                sig_b64 = _b64u(sign_es256(f"{prot_b64}.{pay_b64}".encode("ascii")))
                jws_body = json.dumps(
                    {"protected": prot_b64, "payload": pay_b64, "signature": sig_b64}
                ).encode("utf-8")
                st, hdrs, raw = http_raw(
                    url,
                    method="POST",
                    data=jws_body,
                    headers={"Content-Type": "application/jose+json", "Accept": accept},
                )
                for k, v in hdrs.items():
                    if k.lower() == "replay-nonce":
                        nonce_pool.append(v)
                if st == 400 and b"badNonce" in raw and attempt < 2:
                    continue
                return st, hdrs, raw
            raise RuntimeError("ACME badNonce retries exhausted")

        # 1. Register ephemeral ACME account
        st, hdrs, raw = acme_post(directory["newAccount"], {"termsOfServiceAgreed": True})
        if st not in (200, 201):
            raise RuntimeError(f"ACME newAccount failed ({st}): {raw.decode(errors='replace')}")
        kid = next((v for k, v in hdrs.items() if k.lower() == "location"), None)
        if not kid:
            raise RuntimeError("ACME newAccount missing Location header")

        # 2. Create order for domain + optional SANs
        st, hdrs, raw = acme_post(
            directory["newOrder"],
            {"identifiers": [{"type": "dns", "value": d} for d in all_dns]},
            kid=kid,
        )
        if st not in (200, 201):
            raise RuntimeError(f"ACME newOrder failed ({st}): {raw.decode(errors='replace')}")
        order_url = next((v for k, v in hdrs.items() if k.lower() == "location"), "")
        order = json.loads(raw.decode("utf-8"))

        # 3. Complete HTTP-01 challenge(s) via Adamant OS Beacon's native /.well-known/acme-challenge/* responder
        for authz_url in order["authorizations"]:
            st, _, raw = acme_post(authz_url, None, kid=kid)
            authz = json.loads(raw.decode("utf-8"))
            if authz.get("status") == "valid":
                continue
            chal = next((c for c in authz.get("challenges", []) if c.get("type") == "http-01"), None)
            if not chal:
                raise RuntimeError(f"No http-01 challenge offered: {authz}")
            token = chal["token"]
            key_auth = f"{token}.{thumbprint}"
            authz_domain = authz.get("identifier", {}).get("value", domain)

            cfg = cli.call_tool("adamant_configure", {"acme_token": token, "acme_key_auth": key_auth})
            if not cfg.get("os"):
                raise RuntimeError(f"Failed to configure ACME HTTP-01 challenge on Adamant OS: {cfg}")

            # Verify HTTP-01 reachability before triggering CA validation
            ep_host = urllib.parse.urlparse(cli.base).hostname or authz_domain
            probe_host = ep_host if _is_ip_host(cli.base) else authz_domain
            probe_url = f"http://{probe_host}/.well-known/acme-challenge/{token}"
            for _ in range(15):
                try:
                    pre_req = urllib.request.Request(probe_url, headers={"Host": authz_domain})
                    with urllib.request.urlopen(pre_req, timeout=8) as r:
                        body = r.read().decode("utf-8", errors="replace")
                        if r.status == 200 and body == key_auth:
                            break
                except Exception:
                    pass
                time.sleep(2.0)
            else:
                raise RuntimeError(f"Local HTTP-01 preflight check failed for {probe_url} (Host: {authz_domain})")

            st, _, raw = acme_post(chal["url"], {}, kid=kid)
            if st not in (200, 202):
                raise RuntimeError(f"ACME challenge trigger failed ({st}): {raw.decode(errors='replace')}")

            for _ in range(30):
                time.sleep(2.0)
                _, _, raw = acme_post(authz_url, None, kid=kid)
                st_authz = json.loads(raw.decode("utf-8"))
                if st_authz.get("status") == "valid":
                    break
                if st_authz.get("status") == "invalid":
                    raise RuntimeError(f"ACME HTTP-01 validation failed: {st_authz}")
            else:
                raise RuntimeError("Timed out waiting for ACME HTTP-01 authorization")

        # 4. Finalize order with Factotum-signed PKCS#10 CSR
        st, _, raw = acme_post(order["finalize"], {"csr": _b64u(csr_der)}, kid=kid)
        if st not in (200, 202):
            raise RuntimeError(f"ACME finalize failed ({st}): {raw.decode(errors='replace')}")
        fin_order = json.loads(raw.decode("utf-8"))

        cert_url = fin_order.get("certificate")
        if not cert_url and order_url:
            for _ in range(30):
                time.sleep(2.0)
                _, _, raw = acme_post(order_url, None, kid=kid)
                fin_order = json.loads(raw.decode("utf-8"))
                if fin_order.get("certificate"):
                    cert_url = fin_order["certificate"]
                    break
                if fin_order.get("status") == "invalid":
                    raise RuntimeError(f"ACME order became invalid: {fin_order}")
        if not cert_url:
            raise RuntimeError(f"ACME certificate URL missing: {fin_order}")

        # 5. Download signed PEM chain and hot-load into Adamant OS TLS 1.3 + Merkle CoW NVMe!
        st, _, pem_bytes = acme_post(cert_url, None, kid=kid, accept="application/pem-certificate-chain")
        if st != 200:
            raise RuntimeError(f"ACME certificate download failed ({st}): {pem_bytes.decode(errors='replace')}")
        pem_text = pem_bytes.decode("utf-8")
        cert_list, cert_count = pem_chain_to_tls13_cert_list(pem_text)

        cli.call_tool("adamant_configure", {"acme_token": "", "acme_key_auth": ""})
        install_res = cli.call_tool(
            "adamant_tls_cert",
            {
                "cert_list_hex": cert_list.hex(),
                "cert_count": cert_count,
                "cert_alg": 0,
                "commit": commit,
            },
        )
        if not install_res.get("ok"):
            raise RuntimeError(f"Failed to install TLS 1.3 certificate chain on Adamant OS: {install_res}")

        return {
            "ok": True,
            "domain": domain,
            "domains": all_dns,
            "ca_directory": directory_url,
            "private_key_exported": False,
            "factotum_p256_pub": factotum_p256_pub,
            "cert_count": cert_count,
            "cert_list_bytes": len(cert_list),
            "installed": install_res,
        }


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Adamant OS 1.0 Zero-Shell AI Agent SDK & Control Client")
    p.add_argument("--endpoint", required=True, help="Target Adamant host or URL (defaults to https://<host>)")
    p.add_argument("--token", default=None, help="Factotum capability seal cap_<meta>_<mac> or bootstrap token")
    p.add_argument("--insecure", action="store_true", help="Allow self-signed boot certificate before ACME issuance")
    sub = p.add_subparsers(dest="cmd", required=True)

    sub.add_parser("discover")
    sub.add_parser("status")
    sub.add_parser("metrics")
    sub.add_parser("tools")
    sub.add_parser("audit")
    sub.add_parser("commit")
    sub.add_parser("rollback")
    ab = sub.add_parser("about", help="Query open public Adamant OS documentation (no token required)")
    ab.add_argument("--topic", default="overview", choices=["overview", "aws", "architecture", "security", "protocols"])

    w = sub.add_parser("ns-walk")
    w.add_argument("path")
    w.add_argument("--op", default="read")

    f = sub.add_parser("factotum")
    f.add_argument("op", choices=["pubkeys", "sign", "sign_p256", "mint_cap", "revoke_all", "export_private_key"])
    f.add_argument("--challenge", default="adamant-attestation")
    f.add_argument("--data-hex", default="")
    f.add_argument("--ns-mask", type=int, default=1)
    f.add_argument("--rights", type=int, default=11)

    ai = sub.add_parser("acme-issue")
    ai.add_argument("--domain", required=True, help="Primary public DNS FQDN pointing to this Adamant OS instance")
    ai.add_argument("--san", action="append", default=[], help="Additional DNS Subject Alternative Name(s), e.g. --san www.baifai.dev")
    ai.add_argument("--staging", action="store_true", help="Use Let's Encrypt staging CA instead of production")
    ai.add_argument("--directory", default="", help="Custom ACME v2 directory URL")
    ai.add_argument("--no-commit", action="store_true", help="Install in RAM without committing to NVMe")

    rc = sub.add_parser("rcpu")
    rc.add_argument("--op", type=int, default=1)
    rc.add_argument("--param", type=int, default=1)
    rc.add_argument("--kv-key", default="")
    rc.add_argument("--ns-mask", type=int, default=255)
    rc.add_argument("--unproven", action="store_true")

    pl = sub.add_parser("plumb")
    pl.add_argument("port", type=int)
    pl.add_argument("--param", type=int, default=1)

    kg = sub.add_parser("kv-get")
    kg.add_argument("key")

    kp = sub.add_parser("kv-put")
    kp.add_argument("key")
    kp.add_argument("value")
    kp.add_argument("--cas-mode", type=int, default=0)
    kp.add_argument("--expected-version", type=int, default=0)
    kp.add_argument("--commit", action="store_true")

    ks = sub.add_parser("kv-scan")
    ks.add_argument("--prefix", default="")

    sd = sub.add_parser("site-sync")
    sd.add_argument("directory", type=Path)

    sv = sub.add_parser("service-deploy")
    sv.add_argument("route")
    sv.add_argument("--op", type=int, default=2)
    sv.add_argument("--kv-key", default="")
    sv.add_argument("--unproven", action="store_true")
    sv.add_argument("--commit", action="store_true")

    sc = sub.add_parser("snapshot-create")
    sr = sub.add_parser("snapshot-restore")
    sr.add_argument("slot", type=int)

    pw = sub.add_parser("power")
    pw.add_argument("action", choices=["reboot", "shutdown", "ab_upgrade"])
    pw.add_argument("--version", type=int, default=2)
    pw.add_argument("--sig-valid", action="store_true")

    ac = sub.add_parser("acp-state")

    args = p.parse_args(argv)
    cli = AdamantAgentClient(args.endpoint, args.token, insecure=args.insecure)

    if args.cmd == "discover":
        out = cli.discover()
    elif args.cmd == "metrics":
        print(cli.metrics())
        return 0
    elif args.cmd == "tools":
        out = cli.mcp_rpc("tools/list")
    elif args.cmd == "about":
        out = cli.call_tool("adamant_about", {"topic": args.topic})
    elif args.cmd == "status":
        out = cli.call_tool("adamant_status")
    elif args.cmd == "audit":
        out = cli.call_tool("adamant_audit_logs")
    elif args.cmd == "commit":
        out = cli.call_tool("adamant_commit")
    elif args.cmd == "rollback":
        out = cli.call_tool("adamant_rollback")
    elif args.cmd == "ns-walk":
        out = cli.call_tool("adamant_ns_walk", {"path": args.path, "op": args.op})
    elif args.cmd == "factotum":
        out = cli.call_tool(
            "adamant_factotum",
            {
                "op": args.op,
                "challenge": args.challenge,
                "data_hex": args.data_hex,
                "ns_mask": args.ns_mask,
                "rights": args.rights,
            },
        )
    elif args.cmd == "acme-issue":
        dir_url = args.directory or (LE_STAGING_DIRECTORY if args.staging else LE_PROD_DIRECTORY)
        out = acme_issue_certificate(cli, args.domain, sans=args.san, directory_url=dir_url, commit=not args.no_commit)
    elif args.cmd == "rcpu":
        out = cli.call_tool(
            "adamant_rcpu_eval",
            {
                "handler_op": args.op,
                "param": args.param,
                "kv_key": args.kv_key,
                "ns_mask": args.ns_mask,
                "proven_total": not args.unproven,
            },
        )
    elif args.cmd == "plumb":
        out = cli.call_tool("adamant_plumb", {"dst_port": args.port, "param": args.param})
    elif args.cmd == "kv-get":
        out = cli.call_tool("adamant_kv_get", {"key": args.key})
    elif args.cmd == "kv-put":
        out = cli.call_tool(
            "adamant_kv_put",
            {
                "key": args.key,
                "value": args.value,
                "cas_mode": args.cas_mode,
                "expected_version": args.expected_version,
                "commit": args.commit,
            },
        )
    elif args.cmd == "kv-scan":
        out = cli.call_tool("adamant_kv_scan", {"prefix": args.prefix})
    elif args.cmd == "site-sync":
        uploaded = []
        root_dir = args.directory.resolve()
        for fp in sorted(root_dir.rglob("*")):
            if fp.is_file():
                rel = "/" + fp.relative_to(root_dir).as_posix()
                r = cli.call_tool("adamant_put_file", {"path": rel, "content": fp.read_text(), "commit": False})
                uploaded.append({"path": rel, "result": r})
        cmt = cli.call_tool("adamant_commit")
        out = {"uploaded": uploaded, "commit": cmt}
    elif args.cmd == "service-deploy":
        out = cli.call_tool(
            "adamant_service_deploy",
            {
                "route": args.route,
                "handler_op": args.op,
                "kv_key": args.kv_key,
                "proven_total": not args.unproven,
                "commit": args.commit,
            },
        )
    elif args.cmd == "snapshot-create":
        out = cli.call_tool("adamant_snapshot_create")
    elif args.cmd == "snapshot-restore":
        out = cli.call_tool("adamant_snapshot_restore", {"slot": args.slot})
    elif args.cmd == "power":
        out = cli.call_tool(
            "adamant_system_power",
            {"action": args.action, "version": args.version, "sig_valid": args.sig_valid},
        )
    elif args.cmd == "acp-state":
        out = cli.acp_frame(opcode=1)
    else:
        raise ValueError(args.cmd)

    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
