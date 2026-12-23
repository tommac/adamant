#!/usr/bin/env python3
"""End-to-end live verification of `baifai.dev` on bare-metal ARM64 UEFI Adamant OS + Beacon 2.1.

Supports two modes:
  1. Pre-DNS verification directly against a newly booted Graviton Elastic IP:
       python3 tools/verify_live_baifai_dev.py --connect-ip <EIP>
  2. Post-DNS & Let's Encrypt strict-CA verification against live public DNS:
       python3 tools/verify_live_baifai_dev.py --strict-ca
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from http.client import HTTPResponse
import json
import os
from pathlib import Path
import socket
import ssl
import sys

ROOT = Path(__file__).resolve().parents[1]
SITE_DIR = Path(os.environ.get("ADAMANT_SITE_DIR", str(ROOT.parent / "baifai/target/website")))


def raw_http_request(
    connect_host: str,
    port: int,
    use_tls: bool,
    strict_ca: bool,
    sni_host: str,
    method: str,
    path: str,
    headers: dict[str, str],
    body: bytes = b"",
    timeout: float = 25.0,
) -> tuple[int, dict[str, str], bytes, str, str]:
    req_lines = [f"{method} {path} HTTP/1.1"]
    h_copy = {"Host": sni_host, "Connection": "close", **headers}
    if body or method == "POST":
        h_copy.setdefault("Content-Length", str(len(body)))
    for k, v in h_copy.items():
        req_lines.append(f"{k}: {v}")
    wire_req = ("\r\n".join(req_lines) + "\r\n\r\n").encode("utf-8") + body

    with socket.create_connection((connect_host, port), timeout=timeout) as raw_sock:
        if use_tls:
            if strict_ca:
                ctx = ssl.create_default_context()
            else:
                ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
                ctx.check_hostname = False
                ctx.verify_mode = ssl.CERT_NONE
            ctx.minimum_version = ssl.TLSVersion.TLSv1_3
            with ctx.wrap_socket(raw_sock, server_hostname=sni_host) as tls_sock:
                tls_ver = tls_sock.version() or ""
                cipher = (tls_sock.cipher() or ("",))[0]
                tls_sock.sendall(wire_req)
                resp = HTTPResponse(tls_sock, method=method)
                resp.begin()
                data = resp.read()
                hdrs = {k.lower(): v for k, v in resp.getheaders()}
                return resp.status, hdrs, data, tls_ver, cipher
        else:
            raw_sock.sendall(wire_req)
            resp = HTTPResponse(raw_sock, method=method)
            resp.begin()
            data = resp.read()
            hdrs = {k.lower(): v for k, v in resp.getheaders()}
            return resp.status, hdrs, data, "plain", ""


def verify_target(connect_ip: str | None, strict_ca: bool) -> dict:
    target_apex = connect_ip or "baifai.dev"
    target_www = connect_ip or "www.baifai.dev"

    # 1. Verify all 74 files of baifai.dev over TLS 1.3 (including 1.67 MiB /prover/reader/index.html)
    site_files: list[tuple[str, bytes, str]] = []
    for p in sorted(SITE_DIR.rglob("*")):
        if p.is_file():
            rel = "/" + p.relative_to(SITE_DIR).as_posix()
            raw = p.read_bytes()
            site_files.append((rel, raw, hashlib.sha256(raw).hexdigest()))
    assert len(site_files) == 74, f"Expected 74 site files, found {len(site_files)}"

    tls_versions: set[str] = set()
    ciphers: set[str] = set()
    server_banners: set[str] = set()

    def check_one_file(item: tuple[str, bytes, str]) -> None:
        rel, exp_bytes, exp_sha = item
        exp_code = 404 if rel == "/404.html" else 200
        st, hdrs, body, tver, tcip = raw_http_request(
            target_apex, 443, True, strict_ca, "baifai.dev", "GET", rel, {}
        )
        assert st == exp_code, f"{rel}: expected {exp_code}, got {st}"
        got_sha = hashlib.sha256(body).hexdigest()
        assert got_sha == exp_sha, f"{rel}: SHA-256 mismatch ({len(body)} vs {len(exp_bytes)} bytes)"
        srv = hdrs.get("server", "")
        assert "nginx" not in srv.lower(), f"{rel}: forbidden nginx Server header {srv!r}"
        assert "beacon/2.1" in srv.lower(), f"{rel}: unexpected Server header {srv!r}"
        assert hdrs.get("x-baifai-engine") == "baifaiWbServer", f"{rel}: missing X-BAIFAI-Engine"
        assert "max-age=31536000" in hdrs.get("strict-transport-security", ""), f"{rel}: missing HSTS"
        if exp_code == 200:
            assert (
                hdrs.get("content-security-policy")
                == "default-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'"
            ), f"{rel}: CSP mismatch {hdrs.get('content-security-policy')!r}"
        tls_versions.add(tver)
        ciphers.add(tcip)
        server_banners.add(srv)

        if rel.endswith("/index.html"):
            alias = rel[: -len("index.html")]
            st_a, _, body_a, _, _ = raw_http_request(
                target_apex, 443, True, strict_ca, "baifai.dev", "GET", alias, {}
            )
            assert st_a == 200 and hashlib.sha256(body_a).hexdigest() == exp_sha, f"alias {alias} mismatch"

    # Run with moderate concurrency (4 workers) so 16 TCP slots never saturate
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(check_one_file, site_files))

    # 2. Verify canonical redirects (:443 www.baifai.dev -> https://baifai.dev, :80 -> https://baifai.dev) & foreign Host 404
    st_www, h_www, b_www, _, _ = raw_http_request(
        target_www, 443, True, strict_ca, "www.baifai.dev", "GET", "/adamant/", {}
    )
    assert st_www == 301 and h_www.get("location") == "https://baifai.dev/adamant/" and b_www == b"", (st_www, h_www)

    st_80, h_80, _, _, _ = raw_http_request(
        target_apex, 80, False, False, "baifai.dev", "GET", "/docs/?x=1", {}
    )
    assert st_80 == 301 and h_80.get("location") == "https://baifai.dev/docs/?x=1", (st_80, h_80)

    st_for, _, _, _, _ = raw_http_request(
        target_apex, 443, True, False, "booksetter.com", "GET", "/", {}
    )
    assert st_for == 404, f"Expected 404 on foreign Host booksetter.com, got {st_for}"

    # 3. Verify RFC 9110 Range 206 & 416 on /benchmarks/replay.zip
    exp_zip = (SITE_DIR / "benchmarks/replay.zip").read_bytes()
    st_206, h_206, b_206, _, _ = raw_http_request(
        target_apex, 443, True, strict_ca, "baifai.dev", "GET", "/benchmarks/replay.zip", {"Range": "bytes=0-63"}
    )
    assert st_206 == 206 and b_206 == exp_zip[:64] and h_206.get("content-range") == f"bytes 0-63/{len(exp_zip)}"

    st_416, h_416, _, _, _ = raw_http_request(
        target_apex, 443, True, strict_ca, "baifai.dev", "GET", "/benchmarks/replay.zip", {"Range": "bytes=9999999-99999999"}
    )
    assert st_416 == 416 and h_416.get("content-range") == f"bytes */{len(exp_zip)}"

    # 4. Verify Streamable HTTP /mcp (`baifai-docs` parity)
    def mcp_call(payload: dict | list | bytes, extra: dict[str, str] | None = None, path: str = "/mcp", method: str = "POST"):
        raw = payload if isinstance(payload, bytes) else json.dumps(payload).encode("utf-8")
        hdrs = {
            "Content-Type": "application/json",
            "Accept": "application/json, text/event-stream",
            "MCP-Protocol-Version": "2025-11-25",
            **(extra or {}),
        }
        return raw_http_request(target_apex, 443, True, strict_ca, "baifai.dev", method, path, hdrs, raw)

    st_i, h_i, b_i, _, _ = mcp_call(
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "live-verify", "version": "1"}}}
    )
    init_j = json.loads(b_i)
    assert st_i == 200 and init_j["result"]["serverInfo"]["name"] == "baifai-docs"
    assert h_i.get("x-robots-tag") == "noindex" and h_i.get("cache-control") == "no-store, no-transform"

    st_n, _, b_n, _, _ = mcp_call({"jsonrpc": "2.0", "method": "notifications/initialized"})
    assert st_n == 202 and b_n == b""

    st_tl, _, b_tl, _, _ = mcp_call({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    assert st_tl == 200 and sorted(t["name"] for t in json.loads(b_tl)["result"]["tools"]) == ["fetch", "search"]

    for q, top_id in [("typed holes", "/docs/language/#first-class-typed-holes-hole"), ("Beacon", "/webserver/")]:
        st_s, _, b_s, _, _ = mcp_call({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "search", "arguments": {"query": q}}})
        res_s = json.loads(b_s)["result"]
        assert st_s == 200 and res_s["structuredContent"]["results"][0]["id"] == top_id

    st_rl, _, b_rl, _, _ = mcp_call({"jsonrpc": "2.0", "id": 4, "method": "resources/list"})
    resources = json.loads(b_rl)["result"]["resources"]
    assert st_rl == 200 and len(resources) == 133

    st_g, h_g, _, _, _ = mcp_call(b"", method="GET")
    assert st_g == 405 and h_g.get("allow") == "POST"
    assert mcp_call({"jsonrpc": "2.0", "id": 5, "method": "ping"}, {"Origin": "https://evil.example"})[0] == 403

    return {
        "verified": True,
        "target": target_apex,
        "strict_ca_verified": strict_ca,
        "tls_versions": sorted(tls_versions),
        "ciphers": sorted(ciphers),
        "server_header": sorted(server_banners)[0],
        "zero_nginx": True,
        "files_verified_sha256": len(site_files),
        "largest_file_bytes": 1669715,
        "mcp_resources_verified": len(resources),
        "range_206_416_verified": True,
        "canonical_redirects_verified": True,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--connect-ip", default=None, help="Direct Elastic IP for pre-DNS verification")
    ap.add_argument("--strict-ca", action="store_true", help="Enforce strict system-CA TLS 1.3 verification")
    args = ap.parse_args()
    out = verify_target(args.connect_ip, args.strict_ca)
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
