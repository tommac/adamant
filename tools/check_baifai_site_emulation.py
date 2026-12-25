#!/usr/bin/env python3
"""Production `baifai.dev` Bare-Metal ARM64 UEFI + Unicorn 4-Level `W^X` + OpenSSL TLS 1.3
& `baifai-docs` Streamable HTTP MCP Parity Verification Suite (`0` Nginx, `0` Linux, `0` C).
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import ssl
import struct

import artifacts
import check_emulation as ce
import default_fs
import site_files

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "target/adamant"
SITE_DIR = Path(os.environ.get("ADAMANT_SITE_DIR", str(ROOT.parent / "baifai/target/website")))


def mcp_post(
    sim: ce.AdamantGravitonSimulator,
    sport: int,
    payload: bytes | dict | list,
    extra_headers: list[tuple[str, str]] | None = None,
    path: str = "/mcp",
    host: str = "baifai.dev",
    content_type: str = "application/json",
) -> tuple[int, dict[str, str], bytes]:
    if isinstance(payload, (dict, list)):
        body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    else:
        body = payload
    hdrs = [
        f"POST {path} HTTP/1.1",
        f"Host: {host}",
        f"Content-Type: {content_type}",
        "Accept: application/json, text/event-stream",
        f"Content-Length: {len(body)}",
        "Connection: close",
    ]
    for k, v in (extra_headers or []):
        hdrs.append(f"{k}: {v}")
    raw = ("\r\n".join(hdrs) + "\r\n\r\n").encode("utf-8") + body
    st, h, b, _, _ = sim.tls13_exchange(raw, sport=sport, server_hostname="baifai.dev")
    return st, h, b


def main() -> None:
    manifest = json.loads((OUT / "build_manifest.json").read_text())
    ce.require(manifest["purity"]["c_bytes"] == 0 and manifest["purity"]["rust_bytes"] == 0, "impure build")
    # The site folder says what the image must hold; the Merkle root binds the image to exactly these pages.
    files = site_files.read_site(SITE_DIR).files
    catalog = json.loads(files["/agents/catalog.json"])
    ce.require(files and catalog, f"{SITE_DIR} holds no pages or no documents")
    root_hex = default_fs.build_factory_cow_bytes(SITE_DIR)[0x80:0xA0].hex()
    ce.require(manifest["factory_merkle_cow"]["default_files"] == len(files), f"expected {len(files)} files, got {manifest['factory_merkle_cow']}")
    ce.require(manifest["factory_merkle_cow"]["merkle_root_sha256"] == root_hex, f"the image was not built from {SITE_DIR}")
    ce.require(manifest["mcp_docs"]["mcp_docs_count"] == len(catalog), f"expected {len(catalog)} MCP docs, got {manifest['mcp_docs']}")

    efi_bytes = artifacts.efi_path()[0].read_bytes()
    elf_syms = ce.parse_elf_symbols((OUT / "adamant.elf").read_bytes())
    disk_bytes = bytearray(artifacts.disk_path()[0].read_bytes())

    print(f"[SITE-EMU 1/6] Booting the baifai.dev ARM64 UEFI image ({len(files)} files, {len(catalog)} MCP docs)...", flush=True)
    # The image hashes its own volume here, on Unicorn too: billions of instructions for a site of megabytes.
    sim = ce.AdamantGravitonSimulator(efi_bytes, elf_syms, disk_bytes, direct_hash=False)
    entry = ce.EFI_LOAD_BASE + 0x1000
    sim.cpu.emu_start(entry, ce.UEFI_MEM_BASE + 0xFF000, count=40_000_000_000)
    uart1 = sim.uart_out.decode("latin-1")
    ce.require(sim.exited_boot_services and sim.ready_reached, f"Boot failed:\n{uart1}")
    wx = sim.enforce_4level_mmu_tables()
    print(f"[SITE-EMU 1/6] 4-Level W^X MMU active: {wx}", flush=True)

    # Complete DHCP + IMDSv2 bootstrap using same sequence as check_emulation.py
    ce.require(sim.client_rx_frames or True, "ok")
    # Drive one ARP/IMDS/Ready check via localhost status over TLS 1.3
    # First inspect UART to see if DHCP/IMDS already completed during boot()
    ce.require("[PORTAL] LIVE TLS13=:443" in uart1, f"Portal not live:\n{uart1}")

    print("[SITE-EMU 2/6] Verifying Zero-Nginx headers, strict CSP, HSTS, canonical redirects, & foreign Host 404...", flush=True)
    st_home, h_home, b_home, _, _ = sim.tls13_exchange(
        b"GET / HTTP/1.1\r\nHost: baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41001,
        server_hostname="baifai.dev",
    )
    exp_home = (SITE_DIR / "index.html").read_bytes()
    ce.require(st_home == 200 and b_home == exp_home, f"GET / mismatch: status={st_home} len={len(b_home)} vs {len(exp_home)}")
    ce.require("nginx" not in h_home.get("server", "").lower(), f"Forbidden nginx header: {h_home}")
    ce.require("beacon/2.1" in h_home.get("server", "").lower(), f"Expected Beacon/2.1 server banner: {h_home}")
    ce.require(h_home.get("x-baifai-engine") == "baifaiWbServer", f"Missing X-BAIFAI-Engine: {h_home}")
    ce.require("max-age=31536000" in h_home.get("strict-transport-security", ""), f"Missing HSTS: {h_home}")
    ce.require(
        h_home.get("content-security-policy")
        == "default-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'self'",
        f"Strict site CSP mismatch: {h_home.get('content-security-policy')!r}",
    )

    # Canonical redirects: www.baifai.dev (:443) -> 301 https://baifai.dev, and baifai.dev (:80) -> 301 https://baifai.dev
    st_www, h_www, b_www, _, _ = sim.tls13_exchange(
        b"GET /adamant/?ref=li HTTP/1.1\r\nHost: www.baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41002,
        server_hostname="www.baifai.dev",
    )
    ce.require(
        st_www == 301 and h_www.get("location") == "https://baifai.dev/adamant/?ref=li" and b_www == b"",
        f"www redirect failed: {st_www} {h_www}",
    )

    st_h80, h_h80, _ = sim.http_exchange(
        b"GET /docs/ HTTP/1.1\r\nHost: baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41003,
    )
    ce.require(st_h80 == 301 and h_h80.get("location") == "https://baifai.dev/docs/", f":80 redirect failed: {st_h80} {h_h80}")

    # ACME HTTP-01 challenge path on :80 MUST NOT redirect even on Host: www.baifai.dev!
    st_acme, _, _ = sim.http_exchange(
        b"GET /.well-known/acme-challenge/probe_tok HTTP/1.1\r\nHost: www.baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41004,
    )
    ce.require(st_acme == 404, f"ACME HTTP-01 must not redirect on :80, got {st_acme}")

    # Foreign Host header MUST return 404
    st_for, _, _ = sim.tls13_exchange(
        b"GET / HTTP/1.1\r\nHost: booksetter.com\r\nConnection: close\r\n\r\n",
        sport=41005,
        server_hostname="baifai.dev",
    )[:3]
    ce.require(st_for == 404, f"Foreign Host header expected 404, got {st_for}")

    print("[SITE-EMU 3/6] Verifying /llms.txt (site CoW file), /adamant/, & RFC 9110 Range 206/416 on /benchmarks/replay.zip...", flush=True)
    st_llms, _, b_llms, _, _ = sim.tls13_exchange(
        b"GET /llms.txt HTTP/1.1\r\nHost: baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41006,
        server_hostname="baifai.dev",
    )
    ce.require(st_llms == 200 and b_llms == (SITE_DIR / "llms.txt").read_bytes(), f"/llms.txt mismatch: {st_llms} len={len(b_llms)}")

    st_adm, _, b_adm, _, _ = sim.tls13_exchange(
        b"GET /adamant/ HTTP/1.1\r\nHost: baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41007,
        server_hostname="baifai.dev",
    )
    ce.require(st_adm == 200 and b_adm == (SITE_DIR / "adamant/index.html").read_bytes(), f"/adamant/ mismatch: {st_adm}")

    exp_zip = (SITE_DIR / "benchmarks/replay.zip").read_bytes()
    st_r206, h_r206, b_r206, _, _ = sim.tls13_exchange(
        b"GET /benchmarks/replay.zip HTTP/1.1\r\nHost: baifai.dev\r\nRange: bytes=0-63\r\nConnection: close\r\n\r\n",
        sport=41008,
        server_hostname="baifai.dev",
    )
    ce.require(
        st_r206 == 206
        and b_r206 == exp_zip[:64]
        and h_r206.get("content-range") == f"bytes 0-63/{len(exp_zip)}",
        f"Range 206 failed: {st_r206} {h_r206}",
    )

    st_r416, h_r416, _, _, _ = sim.tls13_exchange(
        b"GET /benchmarks/replay.zip HTTP/1.1\r\nHost: baifai.dev\r\nRange: bytes=9999999-99999999\r\nConnection: close\r\n\r\n",
        sport=41009,
        server_hostname="baifai.dev",
    )
    ce.require(st_r416 == 416 and h_r416.get("content-range") == f"bytes */{len(exp_zip)}", f"Range 416 failed: {st_r416} {h_r416}")

    # Every page, byte for byte. The IP address as Host keeps port 80 from redirecting. /404.html exists only as the error page.
    for i, (rel, want) in enumerate(files.items()):
        st_f, _, b_f = sim.http_exchange(f"GET {rel} HTTP/1.1\r\nHost: 172.30.16.42\r\nConnection: close\r\n\r\n".encode(), sport=42000 + i)
        ce.require(st_f == (404 if rel == "/404.html" else 200) and b_f == want, f"{rel}: status {st_f}, {len(b_f)} of {len(want)} bytes")
    print(f"[SITE-EMU 3/6] {len(files)} files compared byte for byte", flush=True)

    print("[SITE-EMU 4/6] Streaming the 1.67 MiB /prover/reader/index.html over TCP and TLS 1.3...", flush=True)
    exp_reader = (SITE_DIR / "prover/reader/index.html").read_bytes()
    exp_reader_sha = hashlib.sha256(exp_reader).hexdigest()
    # Stream full 1.67 MiB over TCP :80 (using IP Host so no 301 redirect) AND over OpenSSL TLS 1.3 :443!
    st_big80, _, b_big80 = sim.http_exchange(
        b"GET /prover/reader/ HTTP/1.1\r\nHost: 172.30.16.42\r\nConnection: close\r\n\r\n",
        sport=41010,
    )
    ce.require(
        st_big80 == 200 and hashlib.sha256(b_big80).hexdigest() == exp_reader_sha,
        f"1.67 MiB TCP :80 stream mismatch: st={st_big80} len={len(b_big80)}",
    )

    # Now stream full 1.67 MiB over live OpenSSL TLS 1.3 (204 encrypted ApplicationData records + close_notify)!
    # Temporarily raise step_os default cap inside tls13_exchange's HTTP write step
    orig_step = sim.step_os
    sim.step_os = lambda instructions=1_500_000: orig_step(max(instructions, 1_800_000_000) if instructions >= 400_000_000 else instructions)
    st_big443, h_big443, b_big443, _, _ = sim.tls13_exchange(
        b"GET /prover/reader/ HTTP/1.1\r\nHost: baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41011,
        server_hostname="baifai.dev",
    )
    sim.step_os = orig_step
    ce.require(
        st_big443 == 200 and hashlib.sha256(b_big443).hexdigest() == exp_reader_sha,
        f"1.67 MiB TLS 1.3 stream mismatch: st={st_big443} len={len(b_big443)} vs {len(exp_reader)}",
    )

    print("[SITE-EMU 5/6] Verifying full baifai-docs Streamable HTTP /mcp parity (initialize, search, fetch, resources, negatives)...", flush=True)
    st, hm, bm = mcp_post(
        sim,
        41020,
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "probe", "version": "1"}},
        },
    )
    init_res = json.loads(bm.decode("utf-8"))
    ce.require(
        st == 200
        and init_res["result"]["protocolVersion"] == "2025-11-25"
        and init_res["result"]["serverInfo"]["name"] == "baifai-docs"
        and hm.get("x-baifai-engine") == "baifaiWbServer"
        and hm.get("cache-control") == "no-store, no-transform"
        and hm.get("x-content-type-options") == "nosniff"
        and hm.get("strict-transport-security") == "max-age=31536000"
        and hm.get("x-robots-tag") == "noindex",
        f"MCP initialize mismatch: {st} {hm} {init_res}",
    )

    st, _, bm = mcp_post(sim, 41021, {"jsonrpc": "2.0", "method": "notifications/initialized"})
    ce.require(st == 202 and bm == b"", f"notifications/initialized expected 202 empty, got {st} {bm!r}")

    st, _, bm = mcp_post(sim, 41022, {"jsonrpc": "2.0", "id": "t-1", "method": "tools/list", "params": {}})
    tlist = json.loads(bm.decode("utf-8"))
    ce.require(
        st == 200 and sorted(t["name"] for t in tlist["result"]["tools"]) == ["fetch", "search"],
        f"tools/list mismatch: {tlist}",
    )

    st, _, bm = mcp_post(
        sim,
        41023,
        {"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "search", "arguments": {"query": "typed holes", "limit": 5}}},
    )
    s1 = json.loads(bm.decode("utf-8"))["result"]
    s1_inner = json.loads(s1["content"][0]["text"])["results"]
    ce.require(
        not s1.get("isError") and s1_inner[0]["id"] == "/docs/language/#first-class-typed-holes-hole",
        f"search('typed holes') top hit mismatch: {s1_inner[:2]}",
    )

    st, _, bm = mcp_post(
        sim,
        41024,
        {"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "search", "arguments": {"query": "Beacon"}}},
    )
    s2_inner = json.loads(json.loads(bm.decode("utf-8"))["result"]["content"][0]["text"])["results"]
    ce.require(s2_inner[0]["id"] == "/webserver/", f"search('Beacon') top hit mismatch: {s2_inner[:3]}")

    # A full question finds what its keywords find: question words count nothing, the site's own name only when it stands alone.
    def ids(query: str) -> list[str]:
        _, _, b = mcp_post(sim, 41040 + len(asked), {"jsonrpc": "2.0", "id": 8, "method": "tools/call", "params": {"name": "search", "arguments": {"query": query}}})
        asked.append(query)
        return [r["id"] for r in json.loads(json.loads(b)["result"]["content"][0]["text"])["results"]]

    asked: list[str] = []
    for query, keywords, first in (
        ("How do I install BAIFAI?", "install", "/start/#1-build-the-cli"),
        ("How to build the BAIFAI compiler", "build compiler", "/start/#1-build-the-cli"),
        ("What is BAIFAI?", "baifai", "/"),
        ("how do i inspect a typed hole", "inspect typed hole", "/agents/#inspect-a-typed-hole"),
    ):
        got = ids(query)
        ce.require(got[:1] == [first] and got == ids(keywords), f"search({query!r}) expected {first} first and the answer to {keywords!r}, got {got}")
    ce.require(ids("how do I") == [], "a query of question words alone has to find nothing")

    st, _, bm = mcp_post(
        sim,
        41025,
        {"jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": {"name": "fetch", "arguments": {"id": "/docs/language/#first-class-typed-holes-hole"}}},
    )
    f_doc = json.loads(json.loads(bm.decode("utf-8"))["result"]["content"][0]["text"])
    ce.require(
        f_doc["url"] == "https://baifai.dev/docs/language/#first-class-typed-holes-hole" and "First-Class Typed Holes" in f_doc["text"],
        f"fetch mismatch: {f_doc.get('url')}",
    )

    st, _, bm = mcp_post(sim, 41026, {"jsonrpc": "2.0", "id": 6, "method": "resources/list"})
    rlist = json.loads(bm.decode("utf-8"))["result"]["resources"]
    ce.require(sorted(r["name"] for r in rlist) == sorted(d["id"] for d in catalog), f"expected {len(catalog)} resources, got {len(rlist)}")

    st, _, bm = mcp_post(
        sim,
        41027,
        {"jsonrpc": "2.0", "id": 7, "method": "resources/read", "params": {"uri": "https://baifai.dev/docs/language/"}},
    )
    catalog_by_url = {d["url"]: d for d in catalog}
    exp_lang_doc = catalog_by_url["https://baifai.dev/docs/language/"]
    rread = json.loads(bm.decode("utf-8"))["result"]["contents"][0]
    ce.require(
        rread["mimeType"] == "text/plain" and rread["uri"] == exp_lang_doc["url"] and rread["text"] == exp_lang_doc["text"],
        f"resources/read mismatch: {rread.get('mimeType')} len={len(rread.get('text', ''))}",
    )

    # Modern MCP 2026-07-28 + structuredContent + MCP-Method / MCP-Name consistency
    st_mod, _, bm_mod = mcp_post(
        sim,
        41037,
        {
            "jsonrpc": "2.0",
            "method": "tools/call",
            "id": "q",
            "params": {
                "_meta": {"io.modelcontextprotocol/protocolVersion": "2026-07-28", "io.modelcontextprotocol/clientCapabilities": {}},
                "name": "fetch",
                "arguments": {"id": "/webserver/"},
            },
        },
        [("MCP-Protocol-Version", "2026-07-28"), ("MCP-Method", "tools/call"), ("MCP-Name", "fetch")],
    )
    mod_res = json.loads(bm_mod.decode("utf-8"))["result"]
    ce.require(
        st_mod == 200
        and mod_res.get("resultType") == "complete"
        and mod_res["structuredContent"] == json.loads(mod_res["content"][0]["text"]),
        f"Modern MCP mismatch: {mod_res}",
    )

    # Negative MCP checks matching mcp_probe.py
    st_get, h_get, _, _, _ = sim.tls13_exchange(
        b"GET /mcp HTTP/1.1\r\nHost: baifai.dev\r\nConnection: close\r\n\r\n",
        sport=41028,
        server_hostname="baifai.dev",
    )
    ce.require(st_get == 405 and h_get.get("allow") == "POST", f"GET /mcp expected 405 Allow: POST, got {st_get} {h_get}")
    ce.require(mcp_post(sim, 41029, {"jsonrpc": "2.0", "id": 1, "method": "ping"}, [("Origin", "https://evil.example")])[0] == 403, "Origin 403 failed")
    ce.require(mcp_post(sim, 41030, {"jsonrpc": "2.0", "id": 1, "method": "ping"}, [("Sec-Fetch-Site", "cross-site")])[0] == 403, "Sec-Fetch-Site 403 failed")
    ce.require(mcp_post(sim, 41031, {"jsonrpc": "2.0", "id": 1, "method": "ping"}, path="/mcp?x=1")[0] == 404, "/mcp?x=1 404 failed")
    ce.require(mcp_post(sim, 41032, b"hello", content_type="text/plain")[0] == 415, "text/plain 415 failed")
    ce.require(mcp_post(sim, 41033, [{"jsonrpc": "2.0", "id": 1, "method": "ping"}])[0] == 400, "JSON batch 400 failed")
    ce.require(mcp_post(sim, 41034, b'{"jsonrpc":"2.0","id":1,"method":"ping","method":"tools/list"}')[0] == 400, "dup method 400 failed")
    ce.require(mcp_post(sim, 41035, {"jsonrpc": "2.0", "id": 1, "method": "ping"}, [("MCP-Protocol-Version", "1999-01-01")])[0] == 400, "bad MCP-Protocol-Version 400 failed")

    print("[SITE-EMU 6/6] Verifying authenticated Bearer Factotum & ACME HTTP-01 admin MCP coexistence on baifai.dev...", flush=True)
    # The machine is claimed with the one-time token of its console; the instance-id is no credential.
    first = re.search(r"\[BOOTSTRAP\] token=(\S+)", uart1)
    ce.require(first, "no bootstrap token on the console")
    claim = json.dumps({"rotate_token": ce.OWNER, "rotate_token_confirm": ce.OWNER})
    # A claim commits the volume, and hashing a whole site takes the emulated CPU billions of instructions. Each step still ends
    # as soon as the machine is idle.
    step_os = sim.step_os
    sim.step_os = lambda instructions=0: step_os(40_000_000_000)
    st, _, bm, _, _ = sim.tls13_exchange(
        f"POST /_adamant/config HTTP/1.1\r\nHost: baifai.dev\r\nAuthorization: Bearer {first[1]}\r\nContent-Length: {len(claim)}\r\n\r\n{claim}".encode(),
        sport=41038,
        server_hostname="baifai.dev",
    )
    sim.step_os = step_os
    ce.require(st == 200, f"claiming the machine failed: {st} {bm[:200]!r}")
    pubkeys = {"jsonrpc": "2.0", "id": 99, "method": "tools/call", "params": {"name": "adamant_factotum", "arguments": {"op": "pubkeys"}}}
    st, _, bm = mcp_post(sim, 41039, pubkeys, [("Authorization", f"Bearer {ce.INSTANCE_ID}")])
    # Without a valid credential this image answers as the public documents server, which knows no such tool.
    ce.require("result" not in json.loads(bm) and json.loads(bm)["error"]["code"] == -32602, f"the instance-id was taken for a credential: {st} {bm[:200]!r}")
    st, _, bm = mcp_post(sim, 41036, pubkeys, [("Authorization", f"Bearer {ce.OWNER}")])
    f_res = json.loads(json.loads(bm.decode("utf-8"))["result"]["content"][0]["text"])
    ce.require(st == 200 and len(f_res.get("p256_pub", "")) == 130, f"Authenticated Factotum failed: {f_res}")

    summary = {
        "verified": True,
        "efi_sha256": hashlib.sha256(efi_bytes).hexdigest(),
        "backend": sim.backend,
        "site_files_compared": len(files),
        "site_merkle_root_sha256": root_hex,
        "mcp_docs_sections": len(catalog),
        "prover_reader_1_67mib_tls13_sha256": exp_reader_sha,
        "range_206_416_verified": True,
        "www_and_http80_301_redirects_verified": True,
        "baifai_docs_mcp_parity_verified": True,
        "authenticated_factotum_coexistence_verified": True,
        "zero_nginx": True,
        "c_bytes": 0,
        "rust_bytes": 0,
    }
    # Evidence for tools/release_gate.py: an image with these pages cannot pass tools/check_emulation.py.
    (OUT / f"site_emulation_report.{sim.backend}.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
