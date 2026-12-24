#!/usr/bin/env python3
"""End-to-end check of the live site `baifai.dev` on Adamant OS + Beacon 2.1. It sends no credential.

  1. Before DNS points to a new machine, against its address and the key it was claimed with:
       python3 tools/verify_live_baifai_dev.py --connect-ip <EIP> [--pin sha256:<hex>]
     Without --pin the pin stored by `adamantctl claim` for that address is used.
  2. Against the public name, with the certificate checked by the system's CAs:
       python3 tools/verify_live_baifai_dev.py

Every connection is authenticated before a request is sent, and every value in the report is what was observed.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import hmac
from http.client import HTTPResponse
import json
import os
from pathlib import Path
import socket
import ssl
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import adamantctl  # noqa: E402
import site_files  # noqa: E402

SITE_DIR = Path(os.environ.get("ADAMANT_SITE_DIR", str(ROOT.parent / "baifai/target/website")))
MAX_REPLY = 16 << 20


class LiveCheckFailed(RuntimeError):
    pass


def require(ok: object, message: object = "") -> None:
    """Like assert, but python -O does not remove it."""
    if not ok:
        raise LiveCheckFailed(str(message) or "the reply is not the expected one")


def raw_http_request(
    connect_host: str,
    port: int,
    use_tls: bool,
    pin: str | None,
    sni_host: str,
    method: str,
    path: str,
    headers: dict[str, str],
    body: bytes = b"",
    timeout: float = 25.0,
    host: str | None = None,
) -> tuple[int, dict[str, str], bytes, str, str]:
    """One request. With TLS the server is authenticated first: by `pin` (SHA-256 of its public key) or by the system's CAs."""
    fields = {"Host": host or sni_host, "Connection": "close", **headers}
    if body or method == "POST":
        fields.setdefault("Content-Length", str(len(body)))
    wire = "\r\n".join([f"{method} {path} HTTP/1.1", *(f"{k}: {v}" for k, v in fields.items())]).encode() + b"\r\n\r\n" + body

    def exchange(sock: socket.socket) -> tuple[int, dict[str, str], bytes]:
        sock.sendall(wire)
        resp = HTTPResponse(sock, method=method)
        resp.begin()
        data = resp.read(MAX_REPLY + 1)
        require(len(data) <= MAX_REPLY, f"{path}: the reply is too large")
        return resp.status, {k.lower(): v for k, v in resp.getheaders()}, data

    with socket.create_connection((connect_host, port), timeout=timeout) as raw_sock:
        if not use_tls:
            return *exchange(raw_sock), "plain", ""
        ctx = ssl.create_default_context()
        ctx.minimum_version = ssl.TLSVersion.TLSv1_3
        if pin:
            ctx.check_hostname, ctx.verify_mode = False, ssl.CERT_NONE  # the pin below decides instead
        with ctx.wrap_socket(raw_sock, server_hostname=sni_host) as tls:
            if pin:
                key = adamantctl.cert_spki_sha256(tls.getpeercert(binary_form=True) or b"")
                require(hmac.compare_digest(key, pin), f"{connect_host} presented the key {key}, not the pinned one. Nothing was sent")
            return *exchange(tls), tls.version() or "", (tls.cipher() or ("",))[0]


def verify_target(connect_ip: str | None, pin: str | None) -> dict:
    target_apex = connect_ip or "baifai.dev"
    target_www = connect_ip or "www.baifai.dev"

    # 1. Every file of the site, byte for byte
    files = site_files.read_site(SITE_DIR).files
    require(files, f"{SITE_DIR} holds no files")
    expected = [(rel, raw, hashlib.sha256(raw).hexdigest()) for rel, raw in files.items()]

    tls_versions: set[str] = set()
    ciphers: set[str] = set()
    server_banners: set[str] = set()

    def check_one_file(item: tuple[str, bytes, str]) -> None:
        rel, exp_bytes, exp_sha = item
        exp_code = 404 if rel == "/404.html" else 200
        st, hdrs, body, tver, tcip = raw_http_request(
            target_apex, 443, True, pin, "baifai.dev", "GET", rel, {}
        )
        require(st == exp_code, f"{rel}: expected {exp_code}, got {st}")
        got_sha = hashlib.sha256(body).hexdigest()
        require(got_sha == exp_sha, f"{rel}: SHA-256 mismatch ({len(body)} vs {len(exp_bytes)} bytes)")
        srv = hdrs.get("server", "")
        require("nginx" not in srv.lower(), f"{rel}: forbidden nginx Server header {srv!r}")
        require("beacon/2.1" in srv.lower(), f"{rel}: unexpected Server header {srv!r}")
        require(hdrs.get("x-baifai-engine") == "baifaiWbServer", f"{rel}: missing X-BAIFAI-Engine")
        require("max-age=31536000" in hdrs.get("strict-transport-security", ""), f"{rel}: missing HSTS")
        if exp_code == 200:
            require(
                hdrs.get("content-security-policy")
                == "default-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'",
                f"{rel}: CSP mismatch {hdrs.get('content-security-policy')!r}",
            )
        tls_versions.add(tver)
        ciphers.add(tcip)
        server_banners.add(srv)

        if rel.endswith("/index.html"):
            alias = rel[: -len("index.html")]
            st_a, _, body_a, _, _ = raw_http_request(
                target_apex, 443, True, pin, "baifai.dev", "GET", alias, {}
            )
            require(st_a == 200 and hashlib.sha256(body_a).hexdigest() == exp_sha, f"alias {alias} mismatch")

    # Run with moderate concurrency (4 workers) so 16 TCP slots never saturate
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(check_one_file, expected))

    # 2. Verify canonical redirects (:443 www.baifai.dev -> https://baifai.dev, :80 -> https://baifai.dev) & foreign Host 404
    st_www, h_www, b_www, _, _ = raw_http_request(
        target_www, 443, True, pin, "www.baifai.dev", "GET", "/adamant/", {}
    )
    require(st_www == 301 and h_www.get("location") == "https://baifai.dev/adamant/" and b_www == b"", (st_www, h_www))

    st_80, h_80, _, _, _ = raw_http_request(
        target_apex, 80, False, None, "baifai.dev", "GET", "/docs/?x=1", {}
    )
    require(st_80 == 301 and h_80.get("location") == "https://baifai.dev/docs/?x=1", (st_80, h_80))

    st_for, _, _, _, _ = raw_http_request(
        target_apex, 443, True, pin, "baifai.dev", "GET", "/", {}, host="booksetter.com"
    )
    require(st_for == 404, f"Expected 404 on foreign Host booksetter.com, got {st_for}")

    # 3. Verify RFC 9110 Range 206 & 416 on /benchmarks/replay.zip
    exp_zip = files["/benchmarks/replay.zip"]
    st_206, h_206, b_206, _, _ = raw_http_request(
        target_apex, 443, True, pin, "baifai.dev", "GET", "/benchmarks/replay.zip", {"Range": "bytes=0-63"}
    )
    require(st_206 == 206 and b_206 == exp_zip[:64] and h_206.get("content-range") == f"bytes 0-63/{len(exp_zip)}")

    st_416, h_416, _, _, _ = raw_http_request(
        target_apex, 443, True, pin, "baifai.dev", "GET", "/benchmarks/replay.zip", {"Range": "bytes=9999999-99999999"}
    )
    require(st_416 == 416 and h_416.get("content-range") == f"bytes */{len(exp_zip)}")

    # 4. Verify Streamable HTTP /mcp (`baifai-docs` parity)
    def mcp_call(payload: dict | list | bytes, extra: dict[str, str] | None = None, path: str = "/mcp", method: str = "POST"):
        raw = payload if isinstance(payload, bytes) else json.dumps(payload).encode("utf-8")
        hdrs = {
            "Content-Type": "application/json",
            "Accept": "application/json, text/event-stream",
            "MCP-Protocol-Version": "2025-11-25",
            **(extra or {}),
        }
        return raw_http_request(target_apex, 443, True, pin, "baifai.dev", method, path, hdrs, raw)

    st_i, h_i, b_i, _, _ = mcp_call(
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "live-verify", "version": "1"}}}
    )
    init_j = json.loads(b_i)
    require(st_i == 200 and init_j["result"]["serverInfo"]["name"] == "baifai-docs")
    require(h_i.get("x-robots-tag") == "noindex" and h_i.get("cache-control") == "no-store, no-transform")

    st_n, _, b_n, _, _ = mcp_call({"jsonrpc": "2.0", "method": "notifications/initialized"})
    require(st_n == 202 and b_n == b"")

    st_tl, _, b_tl, _, _ = mcp_call({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    require(st_tl == 200 and sorted(t["name"] for t in json.loads(b_tl)["result"]["tools"]) == ["fetch", "search"])

    for q, top_id in [("typed holes", "/docs/language/#first-class-typed-holes-hole"), ("Beacon", "/webserver/")]:
        st_s, _, b_s, _, _ = mcp_call({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "search", "arguments": {"query": q}}})
        res_s = json.loads(b_s)["result"]
        require(st_s == 200 and res_s["structuredContent"]["results"][0]["id"] == top_id)

    st_rl, _, b_rl, _, _ = mcp_call({"jsonrpc": "2.0", "id": 4, "method": "resources/list"})
    resources = json.loads(b_rl)["result"]["resources"]
    catalog = json.loads(files["/agents/catalog.json"])
    require(st_rl == 200 and sorted(r["name"] for r in resources) == sorted(d["id"] for d in catalog), f"{len(resources)} documents, expected {len(catalog)}")

    st_g, h_g, _, _, _ = mcp_call(b"", method="GET")
    require(st_g == 405 and h_g.get("allow") == "POST")
    require(mcp_call({"jsonrpc": "2.0", "id": 5, "method": "ping"}, {"Origin": "https://evil.example"})[0] == 403)

    return {
        "verified": True,  # every requirement above raised otherwise
        "target": target_apex,
        "server_authenticated_by": f"pin sha256:{pin}" if pin else "system CAs",
        "tls_versions": sorted(tls_versions),
        "ciphers": sorted(ciphers),
        "server_headers": sorted(server_banners),
        "files_compared": len(expected),
        "largest_file_bytes": max(len(raw) for _, raw, _ in expected),
        "mcp_resources": len(resources),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--connect-ip", default=None, help="Connect to this address, authenticated by its pin")
    ap.add_argument("--pin", default=None, metavar="sha256:HEX", help="SHA-256 of the machine's SubjectPublicKeyInfo")
    ap.add_argument("--strict-ca", action="store_true", help="The default without --connect-ip; kept for old command lines")
    args = ap.parse_args()
    try:
        pin = adamantctl.parse_spki_pin(args.pin) if args.pin else None
        if args.connect_ip and not pin and not args.strict_ca:
            pin = adamantctl.PinStore().get(f"{args.connect_ip}:443")
            require(pin, f"no pin is stored for {args.connect_ip}: claim the machine first, or give --pin")
        out = verify_target(args.connect_ip, pin)
    except (RuntimeError, ValueError, OSError, KeyError, IndexError) as exc:
        print(f"verify_live_baifai_dev: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
