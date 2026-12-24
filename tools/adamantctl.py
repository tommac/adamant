#!/usr/bin/env python3
"""Adamant OS 1.1 — Zero-Shell AI Agent SDK & Binary ACP / 23-Tool MCP Client (`adamantctl`).

Designed for autonomous AI agents operating bare-metal Adamant OS instances over Native TLS 1.3 (:443):
  - Binary Machine-to-Machine ACP Frames (`POST /_acp`, 64-byte `ADMNTACP` state-vector & Merkle protocol)
  - 23-Tool Synthetic Namespace MCP Portal (`POST /mcp`)
  - Factotum zero-key-exposure Ed25519 attestation & attenuated per-agent `rfork` capability minting

Transport policy (the bearer token is the root credential):
  - A credential is sent over HTTPS only, to a server whose certificate was verified first: by the system
    CA store, by `--ca-file`, or by an exact public-key pin (`--pin sha256:<hex>`, or the pin `claim` stored).
    `--insecure` turns verification off and is therefore refused together with a credential.
  - Only a same-origin HTTPS redirect of a GET is followed. System proxies are ignored; `--proxy` names one.
  - The token is read from `--token-file` (mode 0600, or `-` for stdin) or `ADAMANT_TOKEN`, never from argv.

First use: `adamantctl --endpoint <host> claim --console <file>` reads the one-time bootstrap line of the serial
console, pins the server key it names, and rotates to an owner token that is written to a 0600 file.
"""
from __future__ import annotations

import argparse
import base64
import contextlib
from datetime import datetime, timezone
import fcntl
import hashlib
import hmac
import http.client
import ipaddress
import json
import os
from pathlib import Path
import re
import secrets
import shlex
import shutil
import socket
import ssl
import stat
import struct
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

sys.path.insert(0, str(Path(__file__).resolve().parent))

import safe_run  # noqa: E402
import site_files  # noqa: E402

ACP_MAGIC = 0x504341544E4D4441  # b"ADMNTACP"
LE_PROD_DIRECTORY = "https://acme-v02.api.letsencrypt.org/directory"
LE_STAGING_DIRECTORY = "https://acme-staging-v02.api.letsencrypt.org/directory"
DNS_HOOK_TIMEOUT = 300.0
MAX_RESPONSE = 64 << 20
MAX_BODY = 0x20000 - 16 - 2048  # the machine takes requests of 131,056 bytes; 2 KiB of them are left for the head
OPENSSL_TIMEOUT = 30.0


def _is_ip_host(endpoint: str) -> bool:
    host = urllib.parse.urlparse(endpoint).hostname or ""
    try:
        ipaddress.ip_address(host)
        return True
    except ValueError:
        return False


class AdamantSecurityError(RuntimeError, ValueError):
    """The transport cannot be trusted with a credential. Raised before the credential is written anywhere."""


class AdamantRedirectError(AdamantSecurityError, urllib.error.URLError):
    """The server pointed somewhere the request must not follow."""

    def __init__(self, reason: str):
        super().__init__(reason)
        self.reason = reason

    def __str__(self) -> str:
        return self.reason


def parse_spki_pin(pin: str) -> str:
    """`sha256:<64 hex>`, the SHA-256 of the server's DER SubjectPublicKeyInfo."""
    m = re.fullmatch(r"sha256:([0-9a-fA-F]{64})", pin.strip())
    if not m:
        raise AdamantSecurityError("--pin expects sha256:<64 hex digits>, the SHA-256 of the server's SubjectPublicKeyInfo")
    return m[1].lower()


def _normalize_pin(pin: str) -> str:
    hexpin = pin.strip().replace(":", "").lower()
    if len(hexpin) != 64 or any(c not in "0123456789abcdef" for c in hexpin):
        raise AdamantSecurityError(
            "--pin-sha256 expects the 64-hex-digit SHA-256 of the server's leaf certificate (DER) "
            "or of its SubjectPublicKeyInfo"
        )
    return hexpin


def _der_item(buf: bytes, pos: int, end: int) -> tuple[int, int, int]:
    """Return (tag, value_start, value_end) of the definite-length DER TLV at `pos`, bounded by `end`."""
    if pos + 2 > end:
        raise ValueError("truncated DER")
    tag, first = buf[pos], buf[pos + 1]
    if first < 0x80:
        start, length = pos + 2, first
    else:
        n = first & 0x7F
        if not 1 <= n <= 4 or pos + 2 + n > end:
            raise ValueError("unsupported DER length")
        start, length = pos + 2 + n, int.from_bytes(buf[pos + 2 : pos + 2 + n], "big")
    if start + length > end:
        raise ValueError("truncated DER")
    return tag, start, start + length


def _tbs_fields(cert_der: bytes) -> list[tuple[int, int, int, int]]:
    """Top-level fields of an X.509 TBSCertificate as (tag, tlv_start, value_start, value_end), version skipped."""
    tag, c_start, c_end = _der_item(cert_der, 0, len(cert_der))
    if tag != 0x30 or c_end != len(cert_der):
        raise ValueError("not a DER certificate")
    tag, pos, t_end = _der_item(cert_der, c_start, c_end)
    if tag != 0x30:
        raise ValueError("not a DER TBSCertificate")
    fields = []
    while pos < t_end:
        tag, start, end = _der_item(cert_der, pos, t_end)
        fields.append((tag, pos, start, end))
        pos = end
    if fields and fields[0][0] == 0xA0:  # [0] EXPLICIT version
        fields = fields[1:]
    if len(fields) < 6:  # serial, signature, issuer, validity, subject, subjectPublicKeyInfo
        raise ValueError("short TBSCertificate")
    return fields


def cert_spki_sha256(cert_der: bytes) -> str:
    """SHA-256 (hex) of the certificate's DER SubjectPublicKeyInfo: stable while the server key is."""
    tag, tlv_start, _, end = _tbs_fields(cert_der)[5]
    if tag != 0x30:
        raise ValueError("unexpected SubjectPublicKeyInfo tag")
    return hashlib.sha256(cert_der[tlv_start:end]).hexdigest()


def cert_validity(cert_der: bytes) -> tuple[datetime, datetime]:
    """notBefore and notAfter of the certificate (UTC), read from the DER without trusting the peer."""
    tag, _, pos, v_end = _tbs_fields(cert_der)[3]
    if tag != 0x30:
        raise ValueError("unexpected Validity tag")
    out = []
    for _ in range(2):
        tag, start, pos = _der_item(cert_der, pos, v_end)
        fmt = {0x17: "%y%m%d%H%M%SZ", 0x18: "%Y%m%d%H%M%SZ"}.get(tag)
        if fmt is None:
            raise ValueError("unexpected Time tag")
        out.append(datetime.strptime(cert_der[start:pos].decode("ascii"), fmt).replace(tzinfo=timezone.utc))
    return out[0], out[1]


def cert_not_after(cert_der: bytes) -> datetime:
    return cert_validity(cert_der)[1]


def cert_dns_names(cert_der: bytes) -> list[str]:
    """The DNS names in the subjectAltName extension, in lower case."""
    names = []
    for tag, _, start, end in _tbs_fields(cert_der)[6:]:
        if tag != 0xA3:  # [3] EXPLICIT extensions
            continue
        _, pos, end = _der_item(cert_der, start, end)
        while pos < end:
            _, item, pos = _der_item(cert_der, pos, end)
            _, oid, oid_end = _der_item(cert_der, item, pos)
            tag, value, value_end = _der_item(cert_der, oid_end, pos)
            if tag == 0x01:  # critical
                tag, value, value_end = _der_item(cert_der, value_end, pos)
            if cert_der[oid:oid_end] != b"\x55\x1d\x11" or tag != 0x04:
                continue
            _, name, value_end = _der_item(cert_der, value, value_end)
            while name < value_end:
                tag, text, name = _der_item(cert_der, name, value_end)
                if tag == 0x82:
                    names.append(cert_der[text:name].decode("ascii").lower())
    return names


def _pin_matches(cert_der: bytes, pin_hex: str, spki_only: bool = False) -> bool:
    candidates = [] if spki_only else [hashlib.sha256(cert_der).hexdigest()]
    try:
        candidates.append(cert_spki_sha256(cert_der))
    except ValueError:
        pass
    # Evaluate every candidate so the comparison time does not depend on which form matched.
    return sum(hmac.compare_digest(c, pin_hex) for c in candidates) > 0


class _PinnedHTTPSConnection(http.client.HTTPSConnection):
    """Compares the server's leaf certificate with the pin before any request byte is written."""

    def __init__(self, host: str, pin_sha256: str, spki_only: bool, **kwargs):
        super().__init__(host, **kwargs)
        self._pin_sha256 = pin_sha256
        self._spki_only = spki_only

    def connect(self) -> None:
        super().connect()
        der = self.sock.getpeercert(binary_form=True) or b""
        if not der or not _pin_matches(der, self._pin_sha256, self._spki_only):
            seen = hashlib.sha256(der).hexdigest() if der else "none"
            self.close()
            raise AdamantSecurityError(
                f"TLS certificate pin mismatch for {self.host}: the server presented leaf sha256={seen}. "
                "Nothing was sent."
            )


class _PinnedHTTPSHandler(urllib.request.HTTPSHandler):
    def __init__(self, context: ssl.SSLContext, pin_sha256: str, spki_only: bool):
        super().__init__(context=context)
        self._adamant_context = context
        self._adamant_pin = pin_sha256
        self._adamant_spki_only = spki_only

    def https_open(self, req):
        def connection(host, **kwargs):
            return _PinnedHTTPSConnection(host, self._adamant_pin, self._adamant_spki_only, **kwargs)

        return self.do_open(connection, req, context=self._adamant_context)


def _origin(url: str) -> tuple[str, str, int]:
    u = urllib.parse.urlsplit(url)
    scheme = u.scheme.lower()
    return scheme, (u.hostname or "").lower(), u.port or {"https": 443, "http": 80}.get(scheme, 0)


class _SameOriginRedirect(urllib.request.HTTPRedirectHandler):
    """A redirect may move a GET within the same HTTPS origin. Anything else would hand the server the choice of who
    receives the request and its Authorization header."""

    max_redirections = 5

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        old, new = _origin(req.full_url), _origin(newurl)
        if old[0] == "https" and new[0] != "https":
            raise AdamantRedirectError(f"refusing the HTTPS-to-HTTP downgrade redirect of {old[1]} to {newurl!r}")
        if old != new:
            raise AdamantRedirectError(f"refusing the cross-origin HTTPS redirect of {old[1]} to {newurl!r}; use that endpoint explicitly if you trust it")
        if old[0] != "https" or req.get_method() not in ("GET", "HEAD") or req.data is not None:
            raise AdamantRedirectError(f"{old[1]} answered {req.get_method()} with a redirect to {newurl!r}; only an HTTPS GET is followed")
        return urllib.request.Request(newurl, headers=dict(req.header_items()), method=req.get_method())


class AdamantAgentClient:
    """Zero-dependency TLS 1.3 Agent SDK for Adamant OS (`/mcp` + binary `/_acp`).

    `token=None` reads ADAMANT_TOKEN; `token=""` means no credential. `pin` is `sha256:<hex>` of the public key;
    `pin_sha256` is the older form, which also accepts the digest of the leaf certificate.
    """

    def __init__(
        self,
        endpoint: str,
        token: str | None = None,
        timeout: float = 20.0,
        insecure: bool = False,
        pin_sha256: str | None = None,
        ca_file: str | None = None,
        pin: str | None = None,
        proxy: str | None = None,
    ):
        if "://" not in endpoint:
            endpoint = f"https://{endpoint}"
        self.base = endpoint.rstrip("/")
        parsed = urllib.parse.urlsplit(self.base)
        self.scheme = (parsed.scheme or "").lower()
        self.host = parsed.hostname or ""
        if self.scheme not in ("http", "https") or not self.host or parsed.username is not None or parsed.query or parsed.fragment:
            raise AdamantSecurityError("unsupported endpoint: use https://<host>[:port], without credentials in the URL")
        self.port = parsed.port or (443 if self.scheme == "https" else 80)
        self.token = os.environ.get("ADAMANT_TOKEN") if token is None else token
        self.timeout = timeout
        self.proxy = proxy
        self._rpc_id = 0
        if pin and pin_sha256:
            raise AdamantSecurityError("use only one of --pin and --pin-sha256")
        self.pin_sha256 = parse_spki_pin(pin) if pin else _normalize_pin(pin_sha256) if pin_sha256 else None
        self.insecure = bool(insecure)
        if self.insecure and (self.pin_sha256 or ca_file):
            raise AdamantSecurityError("--insecure cannot be combined with a pin or --ca-file")
        self._authorization()  # refuse an unsuitable transport before anything is set up for it
        # The server is trusted through the system CA store, a CA bundle, or an exact public-key pin.
        self.ssl_ctx = ssl.create_default_context(cafile=ca_file) if ca_file else ssl.create_default_context()
        if self.insecure or (self.pin_sha256 and not ca_file):
            # With a pin and no CA bundle the pinned key is the trust anchor; _PinnedHTTPSConnection checks it.
            self.ssl_ctx.check_hostname = False
            self.ssl_ctx.verify_mode = ssl.CERT_NONE
        self.ssl_ctx.minimum_version = ssl.TLSVersion.TLSv1_3
        if proxy and (urllib.parse.urlsplit(proxy).scheme not in ("http", "https") or not urllib.parse.urlsplit(proxy).hostname):
            raise AdamantSecurityError("--proxy expects http://<host>:<port>")
        self._opener = urllib.request.build_opener(
            _SameOriginRedirect(),
            urllib.request.ProxyHandler({"https": proxy} if proxy else {}),  # {} also switches the environment's proxies off
            _PinnedHTTPSHandler(self.ssl_ctx, self.pin_sha256, spki_only=bool(pin))
            if self.pin_sha256
            else urllib.request.HTTPSHandler(context=self.ssl_ctx),
        )

    def with_key(self, spki_sha256: str) -> AdamantAgentClient:
        """The same endpoint and credential, trusted by this public key alone: the key outlives a change of certificate."""
        return AdamantAgentClient(self.base, token=self.token or "", timeout=self.timeout, pin=f"sha256:{spki_sha256}", proxy=self.proxy)

    def handshake(self, ctx: ssl.SSLContext, server_name: str) -> tuple[bytes, str | None]:
        """Complete one TLS handshake without sending a request: (leaf certificate, protocol version)."""
        if self.proxy:
            via = urllib.parse.urlsplit(self.proxy)
            conn = http.client.HTTPConnection(via.hostname, via.port or 80, timeout=self.timeout)
            conn.set_tunnel(self.host, self.port)
            conn.connect()
            raw = conn.sock
        else:
            raw = socket.create_connection((self.host, self.port), timeout=self.timeout)
        with raw, ctx.wrap_socket(raw, server_hostname=server_name) as tls:
            return tls.getpeercert(binary_form=True) or b"", tls.version()

    @property
    def authority(self) -> str:
        return f"{self.host.lower()}:{self.port}"

    def _authorization(self) -> str | None:
        """The bearer header value, or None. Refuses a transport that would expose the credential."""
        if not self.token:
            return None
        if any(not 33 <= ord(c) <= 126 for c in self.token):
            raise AdamantSecurityError("the token contains a character that no Adamant token has")
        if self.scheme != "https":
            raise AdamantSecurityError(f"credentials require an HTTPS endpoint: {self.host} would receive the token in the clear")
        if self.insecure:
            raise AdamantSecurityError(
                "--insecure does not authenticate the server, so no credential is sent with it; use --pin or --ca-file"
            )
        return f"Bearer {self.token}"

    def _request(
        self,
        method: str,
        path: str,
        body: bytes | None = None,
        content_type: str = "application/json",
    ) -> tuple[int, dict[str, str], bytes]:
        headers = {"User-Agent": "AdamantAgentSDK/1.0"}
        if body is not None and len(body) > MAX_BODY:
            # The machine answers 413 while the rest is still being sent, and that answer can get lost.
            raise AdamantSecurityError(f"the request has {len(body)} bytes, but the machine takes {MAX_BODY} at once. It was not sent.")
        if body is not None:
            headers["Content-Type"] = content_type
        authorization = self._authorization()
        if authorization:
            headers["Authorization"] = authorization
        req = urllib.request.Request(f"{self.base}{path}", data=body, headers=headers, method=method)
        try:
            with self._opener.open(req, timeout=self.timeout) as resp:
                return resp.status, {k.lower(): v for k, v in resp.headers.items()}, _bounded_read(resp)
        except AdamantSecurityError:
            raise
        except urllib.error.HTTPError as e:
            with e:
                return e.code, {k.lower(): v for k, v in e.headers.items()}, _bounded_read(e)
        except urllib.error.URLError as e:
            if isinstance(e.reason, ssl.SSLCertVerificationError):
                raise AdamantSecurityError(
                    f"TLS certificate verification failed for {self.host}: {e.reason.verify_message}. Nothing was sent. "
                    "Before a public certificate is installed, use `claim`, or read the server's pin with `tls-info`, "
                    "confirm it out of band and pass --pin (or --ca-file)."
                ) from None
            raise

    def tls_info(self) -> dict:
        """Observe the server's leaf certificate. Sends no request and no token; the result is NOT authenticated."""
        if self.scheme != "https":
            raise AdamantSecurityError("tls-info needs an https:// endpoint")
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        ctx.minimum_version = ssl.TLSVersion.TLSv1_3
        der, version = self.handshake(ctx, self.host)
        if not der:
            raise AdamantSecurityError(f"{self.host} presented no certificate")
        not_after = cert_not_after(der)
        return {
            "endpoint": self.base,
            "tls_version": version,
            "cert_sha256": hashlib.sha256(der).hexdigest(),
            "spki_sha256": cert_spki_sha256(der),
            "not_after_utc": not_after.isoformat(),
            "days_remaining": (not_after - datetime.now(timezone.utc)).days,
            "authenticated": False,
            "note": "Compare spki_sha256 with a value obtained out of band, then pass it as --pin sha256:<spki_sha256>.",
        }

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

    def put_site_file(self, path: str, data: bytes) -> dict:
        """Stage one file of the site. REST takes any bytes; the MCP tool, being JSON, only text."""
        status, _, raw = self._request("PUT", f"/_adamant/site{path}", data, "application/octet-stream")
        try:
            reply = json.loads(raw)
        except ValueError:
            reply = {"error": raw[:200].decode("utf-8", errors="replace")}
        return {**reply, "status": status, "_is_error": status not in (200, 201)}

    def acp_frame(
        self,
        opcode: int,
        flags: int = 0,
        arg0: int = 0,
        arg1: int = 0,
        payload: bytes = b"",
    ) -> dict:
        """Send a raw 64-byte binary machine-to-machine `ADMNTACP` frame to `POST /_acp`. The credential is in the
        Authorization header; the two words for a seal inside the frame stay 0."""
        hdr = struct.pack(
            "<QIIQQQQQQ",
            ACP_MAGIC,
            opcode,
            flags,
            0,
            0,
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


def was_refused(reply) -> bool:
    """Did the machine refuse or fail? The command line then ends with status 1, so that a script does not go on."""
    if not isinstance(reply, dict):
        return False
    status = reply.get("status")
    return bool(reply.get("_is_error")) or reply.get("ok") is False or (type(status) is int and status >= 400)


def deploy_service(cli: AdamantAgentClient, route: str, handler_op: int, *, module_sha256: str | None = None, **options) -> dict:
    """Bind a built-in handler to a route, naming its code by digest. The machine compares the digest at every call."""
    if module_sha256 is None:
        listed = cli.call_tool("adamant_status").get("service_handlers") or []
        if not 1 <= handler_op <= len(listed):
            raise AdamantSecurityError(f"the machine lists no code digest for handler {handler_op}; give --module-sha256")
        module_sha256 = listed[handler_op - 1]
    return cli.call_tool("adamant_service_deploy", {"route": route, "handler_op": handler_op, "module_sha256": module_sha256, **options})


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


def _bounded_read(resp) -> bytes:
    data = resp.read(MAX_RESPONSE + 1)
    if len(data) > MAX_RESPONSE:
        raise AdamantSecurityError(f"the response is larger than {MAX_RESPONSE} bytes")
    return data


def site_sync_files(directory: Path) -> tuple[list[tuple[str, bytes]], list[str]]:
    """What `site-sync` publishes, and the hidden entries (.env, .git, .DS_Store ...) it leaves out.

    The bytes come with the names, read without following links: nothing is opened again at upload time."""
    site = site_files.read_site(directory)
    return list(site.files.items()), site.hidden


# --- credentials at rest -------------------------------------------------------------------------------


def config_dir() -> Path:
    base = os.environ.get("XDG_CONFIG_HOME")
    return (Path(base) if base else Path.home() / ".config") / "adamant"


def _private_dir(path: Path) -> None:
    path.mkdir(mode=0o700, parents=True, exist_ok=True)


def _write_private(path: Path, data: str, *, replace: bool = False) -> None:
    """Create `path` with mode 0600. An existing file is left alone unless `replace`, which swaps it atomically."""
    _private_dir(path.parent)
    target = path.with_name(f".{path.name}.{secrets.token_hex(6)}.tmp") if replace else path
    fd = os.open(target, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            os.fchmod(f.fileno(), 0o600)  # whatever the umask says
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        if replace:
            os.replace(target, path)
    except BaseException:
        with contextlib.suppress(FileNotFoundError):
            os.unlink(target)
        raise


def _read_private(path: Path, what: str, limit: int = 1 << 20) -> str:
    """Read a file that holds, or decides, a credential. It must belong to this user and to nobody else."""
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK)
    try:
        info = os.fstat(fd)
        # A pipe (process substitution) has no mode worth checking.
        if stat.S_ISREG(info.st_mode) and (info.st_mode & 0o077 or info.st_uid not in (os.getuid(), 0)):
            raise AdamantSecurityError(f"{what} {path} is accessible to other users; run: chmod 600 {path}")
        if not (stat.S_ISREG(info.st_mode) or stat.S_ISFIFO(info.st_mode)):
            raise AdamantSecurityError(f"{what} {path} is not a regular file")
        os.set_blocking(fd, True)
        data = bytearray()
        while block := os.read(fd, 65536):
            data += block
            if len(data) > limit:
                raise AdamantSecurityError(f"{what} {path} is larger than {limit} bytes")
        return data.decode("utf-8")
    finally:
        os.close(fd)


class PinStore:
    """The public-key pin of each host, in one 0600 file that decides which servers receive credentials."""

    def __init__(self, path: Path | None = None):
        self.path = path or config_dir() / "pins.json"

    def load(self) -> dict[str, str]:
        try:
            raw = json.loads(_read_private(self.path, "the pin store"))
        except FileNotFoundError:
            return {}
        except json.JSONDecodeError:
            raise AdamantSecurityError(f"the pin store {self.path} is not valid JSON") from None
        pins = raw.get("pins") if isinstance(raw, dict) and raw.get("schema") == 1 else None
        if not isinstance(pins, dict) or any(not isinstance(k, str) or not isinstance(v, str) for k, v in pins.items()):
            raise AdamantSecurityError(f"the pin store {self.path} has an unexpected format")
        return {host: parse_spki_pin(pin) for host, pin in pins.items()}

    def get(self, authority: str) -> str | None:
        return self.load().get(authority)

    def set(self, authority: str, pin_hex: str | None) -> None:
        """Store or (None) forget a pin. A different pin is never replaced silently."""
        _private_dir(self.path.parent)
        lock = os.open(self.path.with_name(self.path.name + ".lock"), os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX)
            pins = self.load()
            if pin_hex is None:
                pins.pop(authority, None)
            elif pins.get(authority, pin_hex) != pin_hex:
                raise AdamantSecurityError(
                    f"{authority} is already pinned to a different key. If that machine was replaced, run "
                    f"`pins --forget` for it first; otherwise someone may be answering in its place."
                )
            else:
                pins[authority] = pin_hex
            body = {"schema": 1, "pins": {h: f"sha256:{p}" for h, p in sorted(pins.items())}}
            _write_private(self.path, json.dumps(body, indent=2) + "\n", replace=True)
        finally:
            os.close(lock)


# --- first use -------------------------------------------------------------------------------------------

_BANNER = "ADAMANT-OS/"
_BOOTSTRAP_SHAPE = re.compile(r"[A-Za-z0-9_-]{43}")
_BOOTSTRAP = re.compile(r"^\[BOOTSTRAP\] token=([A-Za-z0-9_-]{43}) spki-sha256=([0-9a-f]{64})\r?$", re.M)


def parse_bootstrap(console: str) -> tuple[str, str]:
    """(one-time token, SPKI SHA-256) from the serial console of the latest boot.

    Accepts the console text itself or what `aws ec2 get-console-output` prints. An unclaimed machine makes a new token
    at every boot, so only the part after the last banner counts, and it must hold exactly one such line."""
    text = console
    if console.lstrip().startswith("{"):
        with contextlib.suppress(json.JSONDecodeError):
            parsed = json.loads(console)
            if isinstance(parsed.get("Output"), str):
                text = parsed["Output"]
    boot = text[text.rfind(_BANNER) :] if _BANNER in text else text
    found = set(_BOOTSTRAP.findall(boot))
    if not found:
        raise AdamantSecurityError(
            "the console output has no [BOOTSTRAP] line for the latest boot. It is printed only while the machine has "
            "no owner, and EC2 can take some minutes to show it."
        )
    if len(found) != 1:
        raise AdamantSecurityError("the console output has more than one [BOOTSTRAP] line for one boot; nothing was used")
    return found.pop()


def check_owner_token(token: str) -> str:
    """The kernel's rule for rotate_token, with a floor on length that makes guessing pointless."""
    if not 32 <= len(token) <= 95 or any(not 33 <= ord(c) <= 126 or c in '"\\' for c in token) or token.startswith("cap_"):
        raise AdamantSecurityError(
            "an owner token has 32 to 95 printable ASCII characters without spaces, quotes or backslashes, "
            "and does not start with cap_"
        )
    if _BOOTSTRAP_SHAPE.fullmatch(token):
        raise AdamantSecurityError("43 letters, digits, - and _ are the shape of a bootstrap token, which the machine refuses as owner token; use another length")
    return token


def new_owner_token() -> str:
    """256 random bits. The prefix keeps the token apart from capability seals and from bootstrap tokens."""
    return "own_" + secrets.token_urlsafe(32)


def claim(
    endpoint: str,
    console: str,
    *,
    store: PinStore,
    token_out: Path | None = None,
    owner_token: str | None = None,
    timeout: float = 20.0,
    proxy: str | None = None,
) -> tuple[dict, str]:
    """Turn the one-time bootstrap credential into an owner token. Returns (report without secrets, owner token)."""
    bootstrap, spki = parse_bootstrap(console)
    pin = f"sha256:{spki}"
    cli = AdamantAgentClient(endpoint, token=bootstrap, timeout=timeout, pin=pin, proxy=proxy)
    owner = check_owner_token(owner_token) if owner_token is not None else new_owner_token()
    if owner == bootstrap:
        raise AdamantSecurityError("the owner token must differ from the bootstrap token, which has been on the console")
    path = token_out or config_dir() / "tokens" / re.sub(r"[^A-Za-z0-9.-]", "_", cli.authority)
    if path.exists() or path.is_symlink():
        raise AdamantSecurityError(f"{path} already exists; a stored owner token is never overwritten")
    store.set(cli.authority, spki)
    # The token is on disk before the machine learns it, so a lost reply cannot lock the owner out.
    _write_private(path, owner + "\n")
    try:
        status, _, body = cli._request("POST", "/_adamant/config", json.dumps({"rotate_token": owner, "rotate_token_confirm": owner}).encode())
    except AdamantSecurityError:
        path.unlink()  # the server was not the pinned one: nothing was sent
        raise
    except OSError as exc:
        raise AdamantSecurityError(
            f"no answer to the rotation ({exc}). It may or may not have happened. The owner token is in {path}: try "
            f"`status --token-file {path}`; if that is refused, delete the file and claim again."
        ) from None
    if status >= 500:
        raise AdamantSecurityError(
            f"{cli.authority} could not complete the rotation (HTTP {status}). The owner token is in {path}: try it, "
            "and if it is refused, delete the file and claim again."
        )
    if status not in (200, 401, 403):
        path.unlink()
        raise AdamantSecurityError(f"{cli.authority} did not accept the rotation (HTTP {status}): {body[:400].decode('utf-8', 'replace')!r}. No owner token was stored.")
    if status != 200:
        path.unlink()
        raise AdamantSecurityError(
            f"{cli.authority} refused the bootstrap token (HTTP {status}). It works once: if nobody you know has "
            "claimed this machine, treat it as taken over."
        )
    check = AdamantAgentClient(endpoint, token=owner, timeout=timeout, pin=pin, proxy=proxy)
    status, _, _ = check._request("GET", "/_adamant/status")
    if status != 200:
        raise AdamantSecurityError(f"the rotation was acknowledged but the owner token in {path} was answered with HTTP {status}")
    report = {
        "ok": True,
        "endpoint": cli.base,
        "pin": pin,
        "pin_store": str(store.path),
        "owner_token_file": str(path),
        "bootstrap_token": "used; it is valid once",
    }
    return report, owner


def _find_openssl() -> str:
    for cand in ("/opt/homebrew/bin/openssl", shutil.which("openssl") or "", "/usr/bin/openssl"):
        if cand and Path(cand).exists():
            return cand
    raise FileNotFoundError("openssl CLI required for local ACME account JWS signing")


def _openssl(*args: str, stdin: bytes | None = None) -> bytes:
    return safe_run.run([_find_openssl(), *args], input=stdin, timeout=OPENSSL_TIMEOUT, max_output=1 << 20, check=True).stdout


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


def _p256_spki(pub65: bytes) -> bytes:
    """SubjectPublicKeyInfo of an uncompressed P-256 point."""
    alg_id = _der_tlv(0x30, bytes.fromhex("06072a8648ce3d020106082a8648ce3d030107"))
    return _der_tlv(0x30, alg_id + _der_tlv(0x03, b"\x00" + pub65))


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

    spki = _p256_spki(pub65)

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

    try:
        _openssl("req", "-inform", "DER", "-noout", "-verify", stdin=csr_der)
    except safe_run.ChildError as exc:
        raise RuntimeError(f"Local OpenSSL PKCS#10 CSR signature verification failed: {exc}") from None
    return csr_der, fac["p256_pub"]


def pem_certificates(pem_text: str) -> list[bytes]:
    """The certificates of a PEM text as DER, in their order."""
    blocks = re.findall(
        r"-----BEGIN CERTIFICATE-----\s*(.*?)\s*-----END CERTIFICATE-----",
        pem_text,
        flags=re.DOTALL,
    )
    if not blocks:
        raise ValueError("No PEM certificates found")
    return [base64.b64decode("".join(b64_body.split())) for b64_body in blocks]


def pem_chain_to_tls13_cert_list(pem_text: str) -> tuple[bytes, int]:
    """Convert a PEM certificate chain (`Leaf + Intermediate(s)`) into RFC 8446 TLS 1.3 `certificate_list` bytes."""
    chain = pem_certificates(pem_text)
    return b"".join(len(der).to_bytes(3, "big") + der + b"\x00\x00" for der in chain), len(chain)


def _served_chain(cli: AdamantAgentClient, spki_sha256: str) -> str | None:
    """The chain the machine serves now, as PEM, or None. Only a chain for its own key is taken."""
    host = f"[{cli.host}]" if ":" in cli.host else cli.host
    via = ["-proxy", urllib.parse.urlsplit(cli.proxy).netloc.rpartition("@")[2]] if cli.proxy else []
    try:
        pem = _openssl("s_client", "-connect", f"{host}:{cli.port}", "-tls1_3", "-showcerts", *via, stdin=b"").decode("ascii", errors="replace")
        return pem if cert_spki_sha256(pem_certificates(pem)[0]) == spki_sha256 else None
    except (safe_run.ChildError, OSError, ValueError):
        return None


def _install_chain(cli: AdamantAgentClient, pem_text: str, commit: bool) -> dict:
    cert_list, cert_count = pem_chain_to_tls13_cert_list(pem_text)
    res = cli.call_tool("adamant_tls_cert", {"cert_list_hex": cert_list.hex(), "cert_count": cert_count, "cert_alg": 0, "commit": commit})
    if not res.get("ok"):
        raise RuntimeError(f"Failed to install TLS 1.3 certificate chain on Adamant OS: {res}")
    return res


def _check_leaf(leaf: bytes, spki_sha256: str, names: list[str]) -> None:
    """What can be said about an issued certificate before the machine is touched."""
    if cert_spki_sha256(leaf) != spki_sha256:
        raise AdamantSecurityError("the issued certificate is for another key than the machine's")
    start, end = cert_validity(leaf)
    if not start <= datetime.now(timezone.utc) < end:
        raise AdamantSecurityError(f"the issued certificate is valid from {start.isoformat()} to {end.isoformat()}, which does not include now")
    missing = sorted({n.lower() for n in names} - set(cert_dns_names(leaf)))
    if missing:
        raise AdamantSecurityError(f"the issued certificate does not name {', '.join(missing)}")


def _check_served(cli: AdamantAgentClient, leaf: bytes, names: list[str], ctx: ssl.SSLContext) -> None:
    """Connect as a new visitor would, once for every name, and compare what is served with what was issued."""
    for name in names:
        for left in (2, 1, 0):
            try:
                served, _ = cli.handshake(ctx, name)
                break
            except ssl.SSLCertVerificationError as e:
                raise AdamantSecurityError(f"a visitor of {name} would not trust the new certificate: {e.verify_message}") from None
            except OSError as e:
                if not left:
                    raise AdamantSecurityError(f"no TLS connection to {name} with the new certificate: {e}") from None
                time.sleep(1.0)
        if served != leaf:
            raise AdamantSecurityError(f"the machine serves another certificate for {name} than the one that was issued")


def install_certificate(cli: AdamantAgentClient, pem_text: str, names: list[str], spki_sha256: str, ctx: ssl.SSLContext, commit: bool = True) -> dict:
    """Install a chain, try it with real handshakes, and only then make it permanent (M-09).

    A chain that fails is taken back. The disk never held it, unless somebody else committed in between.
    """
    leaf = pem_certificates(pem_text)[0]
    _check_leaf(leaf, spki_sha256, names)
    before = _served_chain(cli, spki_sha256)
    res = _install_chain(cli, pem_text, commit=False)
    # The pin or CA file that this client started with may stand for the certificate that has just been replaced.
    cli = cli.with_key(spki_sha256)
    try:
        _check_served(cli, leaf, names, ctx)
    except AdamantSecurityError as e:
        state = "It is still in use until the machine restarts, and the next commit would make it permanent"
        with contextlib.suppress(Exception):
            if before:
                _install_chain(cli, before, commit=False)
                state = "The previous certificate is in use again"
        raise AdamantSecurityError(f"{e}. The new certificate was not committed. {state}.") from None
    return _install_chain(cli, pem_text, commit=True) if commit else res


@contextlib.contextmanager
def _challenge_answer_removed(cli: AdamantAgentClient, spki_sha256: str):
    """However the block ends, the machine no longer answers the challenge. Machines before 1.1 take no empty strings: a pair no CA asks for replaces the answer there."""
    try:
        yield
    finally:
        left = True
        with contextlib.suppress(Exception):
            by_key = cli.with_key(spki_sha256)
            left = not any(by_key.call_tool("adamant_configure", {"acme_token": t, "acme_key_auth": t}).get("os") for t in ("", "none"))
        if left:
            print("adamantctl: the machine may go on answering the ACME challenge until it restarts", file=sys.stderr)


def _run_dns_hook(hook: list[str], op: str, record: str, value: str) -> None:
    try:
        done = safe_run.run([*hook, op, record, value], timeout=DNS_HOOK_TIMEOUT, max_output=1 << 20, text=True)
    except OSError as e:
        raise AdamantSecurityError(f"the DNS hook did not start: {e.strerror}") from None
    if done.returncode:
        raise AdamantSecurityError(f"the DNS hook could not {op} the TXT record {record}: {done.stderr.strip()[-600:] or f'status {done.returncode}'}")


@contextlib.contextmanager
def _dns_answer(hook: list[str], name: str, key_auth: str):
    """The TXT record that proves control of `name` (RFC 8555, section 8.4), for as long as the block runs.

    The hook is a program of the operator: `HOOK add|remove RECORD VALUE`. `add` returns once the zone's own servers answer
    with the value. It gets no credential of the machine. After a failed `add` the record may exist, so it is removed as well.
    """
    record, value = f"_acme-challenge.{name}", _b64u(hashlib.sha256(key_auth.encode("ascii")).digest())
    try:
        _run_dns_hook(hook, "add", record, value)
        yield
    finally:
        try:
            _run_dns_hook(hook, "remove", record, value)
        except (AdamantSecurityError, safe_run.ChildError) as e:
            print(f"adamantctl: remove the TXT record {record} yourself: {e}", file=sys.stderr)


def acme_issue_certificate(
    cli: AdamantAgentClient,
    domain: str,
    sans: list[str] | None = None,
    directory_url: str = LE_PROD_DIRECTORY,
    commit: bool = True,
    issuer_ca_file: str | None = None,
    dns_hook: list[str] | None = None,
) -> dict:
    """Provision and hot-load a public Let's Encrypt X.509v3 certificate chain with zero private-key export.

    The CA asks the machine on port 80, or with `dns_hook` the DNS. Then the names need not point to the machine yet.
    """
    if urllib.parse.urlsplit(directory_url).scheme != "https":
        raise AdamantSecurityError("the ACME directory must be an https:// URL")
    all_dns = [domain] + [s for s in (sans or []) if s and s != domain]
    # A visitor's view of the new certificate. The staging CA is in nobody's trust store, so there only the certificate is compared.
    visitor = ssl.create_default_context(cafile=issuer_ca_file)
    visitor.minimum_version = ssl.TLSVersion.TLSv1_3
    chain_verified = bool(issuer_ca_file) or directory_url != LE_STAGING_DIRECTORY
    if not chain_verified:
        visitor.check_hostname = False
        visitor.verify_mode = ssl.CERT_NONE
    csr_der, factotum_p256_pub = build_factotum_csr_der(cli, domain, sans=all_dns[1:])
    spki_sha256 = hashlib.sha256(_p256_spki(bytes.fromhex(factotum_p256_pub))).hexdigest()

    with tempfile.TemporaryDirectory() as td, contextlib.nullcontext() if dns_hook else _challenge_answer_removed(cli, spki_sha256):
        acct_key = Path(td) / "acme_account.pem"
        _openssl("ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(acct_key))
        acct_pub65 = _openssl("pkey", "-in", str(acct_key), "-pubout", "-outform", "DER")[-65:]
        if len(acct_pub65) != 65 or acct_pub65[0] != 0x04:
            raise RuntimeError("openssl returned an unexpected ACME account key")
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
                    return r.status, dict(r.headers), _bounded_read(r)
            except urllib.error.HTTPError as e:
                return e.code, dict(e.headers), _bounded_read(e)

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
            return _der_ecdsa_to_p1363(_openssl("dgst", "-sha256", "-sign", str(acct_key), stdin=signing_input))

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

        def http_answer(name: str, token: str, key_auth: str) -> None:
            """Let the machine answer on port 80, and see that it does before the CA looks."""
            cfg = cli.call_tool("adamant_configure", {"acme_token": token, "acme_key_auth": key_auth})
            if not cfg.get("os"):
                raise RuntimeError(f"Failed to configure ACME HTTP-01 challenge on Adamant OS: {cfg}")
            ep_host = urllib.parse.urlparse(cli.base).hostname or name
            probe_host = ep_host if _is_ip_host(cli.base) else name
            probe_url = f"http://{probe_host}/.well-known/acme-challenge/{token}"
            for _ in range(15):
                try:
                    pre_req = urllib.request.Request(probe_url, headers={"Host": name})
                    with urllib.request.urlopen(pre_req, timeout=8) as r:
                        body = r.read(4096).decode("utf-8", errors="replace")
                        if r.status == 200 and body == key_auth:
                            return
                except Exception:
                    pass
                time.sleep(2.0)
            raise RuntimeError(f"Local HTTP-01 preflight check failed for {probe_url} (Host: {name})")

        # 3. Prove control of every name, through the machine's /.well-known/acme-challenge/* or through a TXT record
        kind = "dns-01" if dns_hook else "http-01"
        for authz_url in order["authorizations"]:
            st, _, raw = acme_post(authz_url, None, kid=kid)
            authz = json.loads(raw.decode("utf-8"))
            if authz.get("status") == "valid":
                continue
            chal = next((c for c in authz.get("challenges", []) if c.get("type") == kind), None)
            if not chal:
                raise RuntimeError(f"No {kind} challenge offered: {authz}")
            key_auth = f"{chal['token']}.{thumbprint}"
            authz_domain = authz.get("identifier", {}).get("value", domain)
            if authz_domain.lower() not in {n.removeprefix("*.").lower() for n in all_dns}:
                raise AdamantSecurityError(f"the CA asks for a proof of {authz_domain!r}, which is not in the order")
            if not dns_hook:
                http_answer(authz_domain, chal["token"], key_auth)
            with _dns_answer(dns_hook, authz_domain, key_auth) if dns_hook else contextlib.nullcontext():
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
                        raise RuntimeError(f"ACME {kind} validation failed: {st_authz}")
                else:
                    raise RuntimeError(f"Timed out waiting for ACME {kind} authorization")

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

        # 5. Download the signed chain, install it, try it as a visitor would, then commit it
        st, _, pem_bytes = acme_post(cert_url, None, kid=kid, accept="application/pem-certificate-chain")
        if st != 200:
            raise RuntimeError(f"ACME certificate download failed ({st}): {pem_bytes.decode(errors='replace')}")
        pem_text = pem_bytes.decode("utf-8")
        install_res = install_certificate(cli, pem_text, all_dns, spki_sha256, visitor, commit=commit)
        cert_list, cert_count = pem_chain_to_tls13_cert_list(pem_text)

        return {
            "ok": True,
            "domain": domain,
            "domains": all_dns,
            "ca_directory": directory_url,
            "proved_by": "dns-01" if dns_hook else "http-01",
            "private_key_exported": False,
            "factotum_p256_pub": factotum_p256_pub,
            "cert_count": cert_count,
            "cert_list_bytes": len(cert_list),
            "test_handshake": "passed",
            "chain_verified": chain_verified,
            "installed": install_res,
        }


class _RefuseArgvToken(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        raise AdamantSecurityError(
            "--token was removed: an argument is visible to every user of this machine and stays in the shell history. "
            "Consider that token exposed; pass tokens with --token-file or ADAMANT_TOKEN"
        )


def main(argv: list[str] | None = None) -> int:
    # Abbreviations are off so that a misremembered option cannot take a token as its value.
    p = argparse.ArgumentParser(description="Adamant OS 1.1 Zero-Shell AI Agent SDK & Control Client", allow_abbrev=False)
    p.add_argument("--endpoint", required=True, help="Target Adamant host or URL (defaults to https://<host>)")
    p.add_argument(
        "--token-file",
        default=None,
        help="Read the bearer token (owner token or capability seal) from this file, which must be private to you; "
        "'-' reads one line of stdin. Without it the ADAMANT_TOKEN environment variable is used",
    )
    p.add_argument("--token", action=_RefuseArgvToken, nargs="?", help=argparse.SUPPRESS)
    p.add_argument("--pin", default=None, metavar="sha256:HEX", help="Trust only the server whose SubjectPublicKeyInfo has this SHA-256")
    p.add_argument("--pin-sha256", default=None, metavar="HEX", help="Like --pin, and also accepts the SHA-256 of the leaf certificate")
    p.add_argument("--pin-store", type=Path, default=None, help="Per-host pins (default: ~/.config/adamant/pins.json)")
    p.add_argument("--ca-file", default=None, help="Verify the server against this PEM CA bundle instead of the system store")
    p.add_argument("--insecure", action="store_true", help="Do not authenticate the server; public calls only, no credential is sent")
    p.add_argument("--proxy", default=None, metavar="URL", help="Connect through this HTTP proxy (the environment's proxies are ignored)")
    sub = p.add_subparsers(dest="cmd", required=True)

    cl = sub.add_parser("claim", help="First use: exchange the console's one-time bootstrap line for an owner token")
    cl.add_argument("--console", required=True, metavar="FILE", help="Serial console text, or the output of `aws ec2 get-console-output`; '-' reads stdin")
    cl.add_argument("--owner-token-file", default=None, metavar="FILE", help="Use the token in this private file instead of a generated one; '-' reads one line of stdin")
    cl.add_argument("--token-out", type=Path, default=None, metavar="FILE", help="Where to store the owner token, mode 0600 (default: ~/.config/adamant/tokens/<host>_<port>)")
    cl.add_argument("--show-token", action="store_true", help="Also print the owner token")
    pn = sub.add_parser("pins", help="Show, set or forget the stored pin of --endpoint")
    pn.add_argument("--set", default=None, metavar="sha256:HEX")
    pn.add_argument("--forget", action="store_true")
    sub.add_parser("discover")
    sub.add_parser("tls-info", help="Print the server certificate SHA-256 pins and expiry (sends no token; not authenticated)")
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
    ai.add_argument("--issuer-ca-file", default=None, metavar="FILE", help="Verify the new certificate against this PEM CA bundle instead of the system store (for a private ACME CA)")
    ai.add_argument("--no-commit", action="store_true", help="Install in RAM without committing to NVMe")
    ai.add_argument("--dns-hook", default="", metavar="COMMAND", help="Prove control through DNS, so that the names need not point to this machine yet. Runs COMMAND add|remove RECORD VALUE for each TXT record, e.g. 'python3 tools/acme_dns_cloudflare.py --zone example.com'")

    rc = sub.add_parser("rcpu")
    rc.add_argument("--op", type=int, default=1)
    rc.add_argument("--param", type=int, default=1)
    rc.add_argument("--kv-key", default="")
    rc.add_argument("--ns-mask", type=int, default=255)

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
    sv.add_argument("--module-sha256", default=None, metavar="HEX", help="Digest of the handler's code (default: the one the machine lists for --op)")
    sv.add_argument("--kv-key", default="")
    sv.add_argument("--kv-read", action="store_true", help="Let the handler read --kv-key")
    sv.add_argument("--kv-write", action="store_true", help="Let the handler write --kv-key")
    sv.add_argument("--public", action="store_true", help="Answer callers without a credential")
    sv.add_argument("--commit", action="store_true")

    sc = sub.add_parser("snapshot-create")
    sr = sub.add_parser("snapshot-restore")
    sr.add_argument("slot", type=int)

    pw = sub.add_parser("power")
    pw.add_argument("action", choices=["reboot", "shutdown"])

    ac = sub.add_parser("acp-state")

    try:
        args = p.parse_args(argv)
        return _dispatch(args)
    except (AdamantSecurityError, site_files.SiteError, safe_run.ChildError) as exc:
        print(f"adamantctl: {exc}", file=sys.stderr)
        return 2


def _dispatch(args: argparse.Namespace) -> int:
    store = PinStore(args.pin_store)
    if args.cmd == "claim":
        return _claim_command(args, store)
    if args.cmd == "pins":
        host = AdamantAgentClient(args.endpoint, token="").authority
        if args.set and args.forget:
            raise AdamantSecurityError("use only one of --set and --forget")
        if args.set or args.forget:
            store.set(host, parse_spki_pin(args.set) if args.set else None)
        pin = store.get(host)
        print(json.dumps({"host": host, "pin": f"sha256:{pin}" if pin else None, "pin_store": str(store.path)}, indent=2))
        return 0
    pin = args.pin
    if not (pin or args.pin_sha256 or args.ca_file or args.insecure):
        stored = store.get(AdamantAgentClient(args.endpoint, token="").authority)
        pin = f"sha256:{stored}" if stored else None
    cli = AdamantAgentClient(
        args.endpoint,
        "" if args.cmd == "tls-info" else _token_from_args(args),
        insecure=args.insecure,
        pin=pin,
        pin_sha256=args.pin_sha256,
        ca_file=args.ca_file,
        proxy=args.proxy,
    )
    return _run_command(cli, args)


def _claim_command(args: argparse.Namespace, store: PinStore) -> int:
    if args.pin or args.pin_sha256 or args.ca_file or args.insecure or args.token_file:
        raise AdamantSecurityError("claim takes the credential and the pin from the console line; give no other")
    if args.console == "-" and args.owner_token_file == "-":
        raise AdamantSecurityError("only one of --console and --owner-token-file can read stdin")
    limit = 4 << 20
    if args.console == "-":
        console = sys.stdin.read(limit + 1)
    else:
        with open(args.console, encoding="utf-8", errors="replace") as f:
            console = f.read(limit + 1)
    if len(console) > limit:
        raise AdamantSecurityError("the console output is too large")
    owner = _token_from_file(args.owner_token_file, "--owner-token-file") if args.owner_token_file else None
    report, token = claim(args.endpoint, console, store=store, token_out=args.token_out, owner_token=owner, proxy=args.proxy)
    if args.show_token:
        report["owner_token"] = token
    print(json.dumps(report, indent=2))
    return 0


def _token_from_file(name: str, option: str) -> str:
    raw = sys.stdin.readline() if name == "-" else _read_private(Path(name), "the token file", 4096)
    token = raw.strip()
    if not token:
        raise AdamantSecurityError(f"{option} holds no token")
    return token


def _token_from_args(args: argparse.Namespace) -> str:
    # Taken out of the environment, so that no child process inherits it.
    inherited = os.environ.pop("ADAMANT_TOKEN", "")
    return _token_from_file(args.token_file, "--token-file") if args.token_file else inherited


def _run_command(cli: AdamantAgentClient, args: argparse.Namespace) -> int:
    if args.cmd == "discover":
        out = cli.discover()
    elif args.cmd == "tls-info":
        out = cli.tls_info()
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
        out = acme_issue_certificate(cli, args.domain, sans=args.san, directory_url=dir_url, commit=not args.no_commit, issuer_ca_file=args.issuer_ca_file, dns_hook=shlex.split(args.dns_hook))
    elif args.cmd == "rcpu":
        out = cli.call_tool(
            "adamant_rcpu_eval",
            {
                "handler_op": args.op,
                "param": args.param,
                "kv_key": args.kv_key,
                "ns_mask": args.ns_mask,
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
        files, hidden = site_sync_files(args.directory)
        for rel, data in files:
            if len(data) > MAX_BODY:
                raise site_files.SiteError(f"{rel} has {len(data)} bytes, but the machine takes {MAX_BODY} at once. Nothing was uploaded")
        for rel, data in files:
            r = cli.put_site_file(rel, data)
            uploaded.append({"path": rel, "result": r})
            if was_refused(r):
                break
        out = {"uploaded": uploaded, "skipped_hidden": hidden}
        if uploaded and was_refused(uploaded[-1]["result"]):
            # A site with a file missing is not committed. What was staged before stays staged, for a retry or a rollback.
            out |= {"ok": False, "error": f"{uploaded[-1]['path']} was refused; {len(uploaded) - 1} of {len(files)} files are staged and nothing was committed"}
        else:
            out["commit"] = cli.call_tool("adamant_commit")
    elif args.cmd == "service-deploy":
        out = deploy_service(
            cli, args.route, args.op, module_sha256=args.module_sha256, kv_key=args.kv_key, kv_read=args.kv_read, kv_write=args.kv_write,
            public=args.public, commit=args.commit,
        )
    elif args.cmd == "snapshot-create":
        out = cli.call_tool("adamant_snapshot_create")
    elif args.cmd == "snapshot-restore":
        out = cli.call_tool("adamant_snapshot_restore", {"slot": args.slot})
    elif args.cmd == "power":
        out = cli.call_tool("adamant_system_power", {"action": args.action})
    elif args.cmd == "acp-state":
        out = cli.acp_frame(opcode=1)
    else:
        raise ValueError(args.cmd)

    print(json.dumps(out, indent=2))
    return 1 if was_refused(out) or was_refused(out.get("commit") if isinstance(out, dict) else None) else 0


if __name__ == "__main__":
    raise SystemExit(main())
