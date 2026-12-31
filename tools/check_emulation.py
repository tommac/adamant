#!/usr/bin/env python3
"""Full ARM64 Hardware Emulation, 4-Level MMU W^X Enforcement, Live OpenSSL 3.6.2 TLS 1.3,
Binary ACP, & Namespace Security Verification Suite for Adamant OS 1.2 (`BOOTAA64.EFI`).

The machine model is tools/sim.py. ADAMANT_SIM selects its CPU backend (unicorn, hvf or auto).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import struct
import ssl
import subprocess
import tempfile

import artifacts
from sim import *  # noqa: F401,F403


OWNER = "owner-token-of-the-emulation-check-0001"


def attested(message: bytes) -> bytes:
    """What the machine signs for `message`: an attestation signature is never valid for anything else."""
    return b"ADAMANT-ATTEST-v1\0" + struct.pack("<I", len(message)) + message


def main() -> None:
    efi_bytes = artifacts.efi_path()[0].read_bytes()
    elf_syms = parse_elf_symbols((OUT / "adamant.elf").read_bytes())
    disk_bytes = bytearray(artifacts.disk_path()[0].read_bytes())

    # 1. Corrupted self-reassembly records MUST halt with 'F' before execution
    print(f"[EMU] CPU backend: {pick_backend()}", flush=True)
    print("[EMU 1/9] Testing corrupted self-reassembly tamper rejection...", flush=True)
    for mode in ("opcode", "operand"):
        bad = AdamantGravitonSimulator(efi_bytes, elf_syms, bytearray(4096), corrupt=mode)
        out = bad.boot()
        require(out == "F" and not bad.ready_reached, f"corrupted {mode} not rejected: {out!r}")

    # 2. Full Cold Boot #1 + 4-Level MMU W^X Page-Table Walk & Unicorn Enforcement!
    print("[EMU 2/9] Booting UEFI -> Bare-Metal Gen1/Gen2 + Crypto POST + NVMe Merkle CoW + ENA...", flush=True)
    sim = AdamantGravitonSimulator(efi_bytes, elf_syms, disk_bytes)
    uart1 = sim.boot()
    require(sim.exited_boot_services and sim.ready_reached, f"Boot #1 failed:\n{uart1}")
    require(sim.gen_observed == {"gen1", "gen2"}, f"Gen1/Gen2 not both observed: {sim.gen_observed}")

    k_begin = elf_syms["kernel_begin"]
    k_size = elf_syms["kernel_end"] - k_begin
    ref_code = bytes(sim.cpu.mem_read(EFI_LOAD_BASE + k_begin, k_size))
    gen1_code = bytes(sim.cpu.mem_read(WS_ALLOC_BASE + 0x040000, k_size))
    gen2_code = bytes(sim.cpu.mem_read(WS_ALLOC_BASE + 0x080000, k_size))
    require(ref_code == gen1_code == gen2_code, "Gen1/Gen2 native machine code mismatch")

    # Enforce 4-level MMU W^X page tables in Unicorn FOR ALL SUBSEQUENT TESTS!
    mmu_report = sim.enforce_4level_mmu_tables()
    print(f"[EMU 2/9] 4-Level W^X MMU enforced by {sim.backend}: {mmu_report}", flush=True)

    # 3. Dual-Stack IPv6 Verification (NDP Neighbor Solicitation -> Advertisement + ICMPv6 Ping)
    print("[EMU 3/9] Verifying Dual-Stack IPv6 NDP & ICMPv6 Echo...", flush=True)
    our_ip6_ll = bytes.fromhex("fe8000000000000000ad4afffe100042")
    cli_ip6_ll = bytes.fromhex("fe80000000000000000000fffe000099")
    sim.client_rx_frames.clear()
    ndp_ns = build_ipv6_icmp6(
        CLIENT_MAC,
        OUR_MAC,
        cli_ip6_ll,
        our_ip6_ll,
        135,
        0,
        b"\x00\x00\x00\x00" + our_ip6_ll + bytes([1, 1]) + CLIENT_MAC,
    )
    sim.inject_rx_frame(ndp_ns)
    sim.step_os(300_000)
    require(len(sim.client_rx_frames) == 1 and sim.client_rx_frames[0][54] == 136, "IPv6 NDP Neighbor Advertisement failed")

    sim.client_rx_frames.clear()
    icmp6_req = build_ipv6_icmp6(CLIENT_MAC, OUR_MAC, cli_ip6_ll, our_ip6_ll, 128, 0, struct.pack(">HH", 0x1234, 1) + b"ADAMANT-IPV6")
    sim.inject_rx_frame(icmp6_req)
    sim.step_os(300_000)
    require(
        len(sim.client_rx_frames) == 1 and sim.client_rx_frames[0][54] == 129 and b"ADAMANT-IPV6" in sim.client_rx_frames[0],
        "ICMPv6 Echo Reply failed",
    )

    # Helper for MCP calls. Everything beyond the public document tools needs Native TLS 1.3 (:443).
    next_port = 53000

    def mcp_tool(tool_name: str, arguments: dict, token: str | None = OWNER, use_tls: bool = True) -> tuple[int, dict]:
        nonlocal next_port
        next_port += 1
        rpc = json.dumps(
            {"jsonrpc": "2.0", "id": next_port, "method": "tools/call", "params": {"name": tool_name, "arguments": arguments}}
        ).encode("utf-8")
        auth_line = f"Authorization: Bearer {token}\r\n" if token else ""
        req = (
            f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\n{auth_line}"
            f"Content-Type: application/json\r\nContent-Length: {len(rpc)}\r\n\r\n"
        ).encode("ascii") + rpc
        if use_tls:
            st, hdrs, body, _, _ = sim.tls13_exchange(req, next_port)
            require("max-age=31536000" in hdrs.get("strict-transport-security", ""), "missing HSTS header on TLS :443")
        else:
            st, hdrs, body = sim.http_exchange(req, next_port)
        parsed = json.loads(body)
        if "result" in parsed:
            txt = parsed["result"]["content"][0]["text"]
            return st, {"isError": parsed["result"]["isError"], "data": json.loads(txt)}
        return st, parsed

    # The machine is claimed once, over TLS, with the one-time token of its serial console. The instance-id is no credential.
    def claim_with(credential: str) -> int:
        nonlocal next_port
        next_port += 1
        body = json.dumps({"rotate_token": OWNER, "rotate_token_confirm": OWNER})
        return sim.tls13_exchange(
            f"POST /_adamant/config HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {credential}\r\nContent-Length: {len(body)}\r\n\r\n{body}".encode("ascii"), next_port
        )[0]

    boot_line = re.search(r"\[BOOTSTRAP\] token=(\S+) spki-sha256=([0-9a-f]{64})", uart1)
    require(boot_line, f"no bootstrap token on the console:\n{uart1}")
    claims = [claim_with(INSTANCE_ID), claim_with(boot_line[1]), claim_with(boot_line[1])]
    require(claims == [401, 200, 401], f"claiming with the instance-id, the bootstrap token, and the bootstrap token again: {claims}")

    # 4. Live OpenSSL 3.6.2 TLS 1.3 (:443) Discovery, HSTS, Binary /_acp, & /mcp Verification!
    print("[EMU 4/9] Verifying Live OpenSSL 3.6.2 Native TLS 1.3 (:443) + HSTS + Binary ACP + MCP...", flush=True)
    st_wk, h_wk, b_wk, tls_v, tls_c = sim.tls13_exchange(
        b"GET /.well-known/adamant.json HTTP/1.1\r\nHost: adamant.local\r\n\r\n", 52990
    )
    wk = json.loads(b_wk)
    rpc_tlist = json.dumps({"jsonrpc": "2.0", "id": 700, "method": "tools/list", "params": {}}).encode()
    _, _, b_tl, _, _ = sim.tls13_exchange(
        f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\nContent-Type: application/json\r\nContent-Length: {len(rpc_tlist)}\r\n\r\n".encode() + rpc_tlist, 52989
    )
    require(
        st_wk == 200
        and wk["paradigm"] == "by-ai-for-ai-zero-shell"
        and wk["repository"] == "https://github.com/tommac/adamant"
        and wk["mcp"]["tools"] == len(json.loads(b_tl)["result"]["tools"]) == 31
        and wk["mcp"]["public_open_mcp"]["auth_required"] is False
        and "strict-transport-security" in h_wk,
        f"TLS 1.3 discovery mismatch: {wk}",
    )

    # Verify Open Public Unauthenticated MCP (`authed == 0`, NO token):
    # - tools/list exposes clean 2-tool public knowledge/telemetry suite (adamant_about, adamant_status)
    # - adamant_about(topic="aws") returns AWS Graviton launch instructions
    # - adamant_status redacts instance_id ("redacted") when unauthenticated, returns real instance_id when authenticated
    # - resources/list and resources/read work unauthenticated over TLS 1.3!
    rpc_pub_tlist = json.dumps({"jsonrpc": "2.0", "id": 701, "method": "tools/list", "params": {}}).encode()
    _, _, b_pub_tl, _, _ = sim.tls13_exchange(
        f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nContent-Type: application/json\r\nContent-Length: {len(rpc_pub_tlist)}\r\n\r\n".encode()
        + rpc_pub_tlist,
        52991,
    )
    pub_tools = [t["name"] for t in json.loads(b_pub_tl)["result"]["tools"]]
    require(pub_tools == ["adamant_about", "adamant_status"], f"unexpected public tools/list: {pub_tools}")

    _, pub_about_aws = mcp_tool("adamant_about", {"topic": "aws"}, token=None, use_tls=True)
    require(
        not pub_about_aws["isError"]
        and pub_about_aws["data"]["topic"] == "aws"
        and "deploy_ec2.py" in pub_about_aws["data"]["option_a_command_line"],
        f"unauthenticated adamant_about(aws) failed: {pub_about_aws}",
    )

    _, pub_st = mcp_tool("adamant_status", {"full": True}, token=None)
    _, auth_st = mcp_tool("adamant_status", {"full": True})
    require(
        pub_st["data"]["instance_id"] == "redacted" and auth_st["data"]["instance_id"] == INSTANCE_ID,
        f"status instance_id redaction failed: pub={pub_st['data']['instance_id']} auth={auth_st['data']['instance_id']}",
    )

    rpc_rread = json.dumps({"jsonrpc": "2.0", "id": 702, "method": "resources/read", "params": {"uri": "adamant://architecture"}}).encode()
    _, _, b_rread = sim.http_exchange(
        f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nContent-Type: application/json\r\nContent-Length: {len(rpc_rread)}\r\n\r\n".encode()
        + rpc_rread,
        52992,
    )
    rr_parsed = json.loads(json.loads(b_rread)["result"]["contents"][0]["text"])
    require(rr_parsed["topic"] == "architecture", f"unauthenticated resources/read failed: {rr_parsed}")
    require(
        "HMAC-SHA-256" in rr_parsed["rfork_capability_seals"]
        and "128" in rr_parsed["rfork_capability_seals"]
        and "not affiliated" in rr_parsed["notice"],
        f"architecture resource must describe the seal tag accurately and carry the non-affiliation notice: {rr_parsed}",
    )

    # 5. Native Binary Machine-to-Machine ACP (`POST /_acp` — zero human text!)
    def acp_call(opcode: int, flags: int = 0, arg0: int = 0, arg1: int = 0, payload: bytes = b"", use_tls: bool = True,
                 token: str = OWNER) -> tuple[int, int, int, bytes, bytes]:
        nonlocal next_port
        next_port += 1
        frame = struct.pack("<QIIQQQQQQ", ACP_MAGIC, opcode, flags, 0, 0, arg0, arg1, 0, len(payload)) + payload
        req = (
            f"POST /_acp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {token}\r\n"
            f"Content-Type: application/octet-stream\r\nContent-Length: {len(frame)}\r\n\r\n"
        ).encode("ascii") + frame
        if use_tls:
            _, _, body, _, _ = sim.tls13_exchange(req, next_port)
        else:
            _, _, body = sim.http_exchange(req, next_port)
        magic, status, rlen, exec_st, res_u64 = struct.unpack_from("<QIIQQ", body, 0)
        require(magic == ACP_MAGIC, "bad ACP response magic")
        return status, exec_st, res_u64, body[32:64], body[64 : 64 + rlen]

    # Run Binary ACP STATE_VEC over Native TLS 1.3 (:443)!
    acp_st, acp_x21, _, acp_merkle0, acp_vec = acp_call(1, use_tls=True)
    require(acp_st == 200 and len(acp_vec) == 48 and len(acp_merkle0) == 32, "ACP STATE_VEC failed")

    # Binary KV CAS Put + Binary KV Get + Binary Factotum Ed25519 Sign!
    kv_bin_key = b"db/stock"
    kv_bin_val = b"100"
    acp_pst, _, acp_ver1, _, _ = acp_call(3, flags=0, arg0=len(kv_bin_key), arg1=0, payload=kv_bin_key + kv_bin_val)
    require(acp_pst == 201 and acp_ver1 == 1, f"ACP KV_PUT_CAS failed: {acp_pst} v={acp_ver1}")
    acp_gst, _, acp_gver, _, acp_gval = acp_call(2, payload=kv_bin_key)
    require(acp_gst == 200 and acp_gver == 1 and acp_gval == b"100", f"ACP KV_GET failed: {acp_gval}")

    acp_chal = b"binary-agent-capsule-attestation-2027"
    acp_sst, _, _, _, acp_sig64 = acp_call(5, payload=acp_chal)
    require(acp_sst == 200 and len(acp_sig64) == 64, "ACP FACTOTUM_SIGN failed")

    # 6. Factotum Enclave, Ed25519 OpenSSL Verification, Attenuated Sub-Agent Caps & O(1) Revocation!
    print("[EMU 5/9] Verifying Factotum Ed25519 OpenSSL signature, 403 key isolation, & rfork capabilities...", flush=True)
    # Run authenticated MCP Factotum call over Native TLS 1.3 (:443)!
    _, f_pub = mcp_tool("adamant_factotum", {"op": "pubkeys"}, use_tls=True)
    ed_pub_bytes = bytes.fromhex(f_pub["data"]["ed25519_pub"])

    def attested(msg: bytes) -> bytes:  # what crypto_attest_sign signs, never the bare message
        return b"ADAMANT-ATTEST-v1\0" + struct.pack("<I", len(msg)) + msg

    require(verify_ed25519_openssl(ed_pub_bytes, attested(acp_chal), acp_sig64), "OpenSSL rejected ACP Factotum Ed25519 signature!")
    require(verify_ed25519_openssl(ed_pub_bytes, attested(acp_chal), acp_sig64), "OpenSSL rejected ACP Factotum Ed25519 signature!")
    require(not verify_ed25519_openssl(ed_pub_bytes, acp_chal, acp_sig64), "the attestation key signed a bare message")

    _, f_exp = mcp_tool("adamant_factotum", {"op": "export_private_key"})
    require(f_exp["isError"] and f_exp["data"]["status"] == 403, f"Factotum private key export must be 403: {f_exp}")

    _, ns_priv = mcp_tool("adamant_ns_walk", {"path": "/factotum/priv"})
    require(ns_priv["isError"] and ns_priv["data"]["status"] == 403, "Walking /factotum/priv must be 403!")

    _, f_sig = mcp_tool("adamant_factotum", {"op": "sign", "challenge": "mcp-zero-shell-proof"})
    require(
        verify_ed25519_openssl(ed_pub_bytes, attested(b"mcp-zero-shell-proof"), bytes.fromhex(f_sig["data"]["signature"])),
        "OpenSSL rejected MCP Factotum Ed25519 signature!",
    )

    # Verify Factotum NIST P-256 (secp256r1) CSR signing in-enclave with BOTH OpenSSL 4.x AND Apple LibreSSL,
    # then issue a 2-cert CA chain for adamant.baifai.dev, hot-load via adamant_tls_cert, and test STRICT CERT_REQUIRED TLS 1.3!
    p256_pub_bytes = bytes.fromhex(f_pub["data"]["p256_pub"])
    require(len(p256_pub_bytes) == 65 and p256_pub_bytes[0] == 0x04, "bad Factotum P-256 uncompressed pubkey")
    p256_spki_der = bytes.fromhex("3059301306072a8648ce3d020106082a8648ce3d030107034200") + p256_pub_bytes
    # The P-256 key signs certificate requests for itself and nothing else.
    _, f_p256 = mcp_tool("adamant_factotum", {"op": "sign_p256", "data_hex": b"CertificationRequestInfo-zero-key-export-test".hex()})
    p256_refuses_other_text = f_p256["isError"]

    import tempfile as _tf
    with _tf.TemporaryDirectory() as _td:
        _tdp = Path(_td)
        openssl_4 = "/opt/homebrew/bin/openssl" if Path("/opt/homebrew/bin/openssl").exists() else "openssl"
        # Synthesize synthetic Root CA + Intermediate CA + signed Leaf for Factotum's non-exportable P-256 key!
        subprocess.run([openssl_4, "ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(_tdp / "ca.key")], check=True, capture_output=True, timeout=60)
        subprocess.run([openssl_4, "req", "-x509", "-new", "-key", str(_tdp / "ca.key"), "-sha256", "-days", "365", "-subj", "/CN=Adamant Test Root CA", "-out", str(_tdp / "ca.pem")], check=True, capture_output=True, timeout=60)
        ca_pem_str = (_tdp / "ca.pem").read_text()
        ca_der = subprocess.check_output([openssl_4, "x509", "-in", str(_tdp / "ca.pem"), "-outform", "DER"], timeout=60)

        # Build PKCS#10 CSR signed by Factotum in-enclave!
        import adamantctl as _actl
        _dom = b"adamant.baifai.dev"
        _csr_info = _actl._der_tlv(
            0x30,
            bytes([0x02, 0x01, 0x00])
            + _actl._der_tlv(0x30, _actl._der_tlv(0x31, _actl._der_tlv(0x30, bytes.fromhex("0603550403") + _actl._der_tlv(0x0C, _dom))))
            + p256_spki_der
            + _actl._der_tlv(
                0xA0,
                _actl._der_tlv(
                    0x30,
                    bytes.fromhex("06092a864886f70d01090e")
                    + _actl._der_tlv(0x31, _actl._der_tlv(0x30, _actl._der_tlv(0x30, bytes.fromhex("0603551d11") + _actl._der_tlv(0x04, _actl._der_tlv(0x30, _actl._der_tlv(0x82, _dom)))))),
                ),
            ),
        )
        _, _csr_sig_res = mcp_tool("adamant_factotum", {"op": "sign_p256_csr", "data_hex": _csr_info.hex()})
        require(not _csr_sig_res["isError"] and _csr_sig_res["data"]["alg"] == "ECDSA_P256_SHA256", f"Factotum sign_p256_csr failed: {_csr_sig_res}")
        _csr_sig = bytes.fromhex(_csr_sig_res["data"]["signature_der"])
        (_tdp / "pub.der").write_bytes(p256_spki_der)
        (_tdp / "msg.bin").write_bytes(_csr_info)
        (_tdp / "sig.der").write_bytes(_csr_sig)
        subprocess.run([openssl_4, "pkey", "-pubin", "-inform", "DER", "-in", str(_tdp / "pub.der"), "-out", str(_tdp / "pub.pem")], check=True, capture_output=True, timeout=60)
        for _ossl in [openssl_4, *(["/usr/bin/openssl"] if Path("/usr/bin/openssl").exists() else [])]:
            _vr = subprocess.run([_ossl, "dgst", "-sha256", "-verify", str(_tdp / "pub.pem"), "-signature", str(_tdp / "sig.der"), str(_tdp / "msg.bin")], capture_output=True, timeout=60)
            require(_vr.returncode == 0, f"{_ossl} rejected Factotum ECDSA-P256 signature: {_vr.stderr}")
        _csr_der = _actl._der_tlv(0x30, _csr_info + bytes.fromhex("300a06082a8648ce3d040302") + _actl._der_tlv(0x03, b"\x00" + _csr_sig))
        (_tdp / "leaf.csr").write_bytes(_csr_der)
        for _ossl in [openssl_4, *(["/usr/bin/openssl"] if Path("/usr/bin/openssl").exists() else [])]:
            _vr = subprocess.run([_ossl, "req", "-inform", "DER", "-in", str(_tdp / "leaf.csr"), "-noout", "-verify"], capture_output=True, timeout=60)
            require(_vr.returncode == 0, f"{_ossl} rejected the request signed in-enclave: {_vr.stderr}")
        (_tdp / "ext.cnf").write_text("basicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\nextendedKeyUsage=serverAuth\nsubjectAltName=DNS:adamant.baifai.dev\n")
        subprocess.run(
            [openssl_4, "x509", "-req", "-in", str(_tdp / "leaf.csr"), "-inform", "DER", "-CA", str(_tdp / "ca.pem"), "-CAkey", str(_tdp / "ca.key"), "-CAcreateserial", "-out", str(_tdp / "leaf.der"), "-outform", "DER", "-days", "90", "-sha256", "-extfile", str(_tdp / "ext.cnf")],
            check=True,
            capture_output=True,
            timeout=60,
        )
        leaf_der = (_tdp / "leaf.der").read_bytes()
        cert_list_bytes = len(leaf_der).to_bytes(3, "big") + leaf_der + b"\x00\x00" + len(ca_der).to_bytes(3, "big") + ca_der + b"\x00\x00"

    def refused(tool: str, arguments: dict, status: int, token: str = OWNER) -> None:
        _, res = mcp_tool(tool, arguments, token=token)
        require(res["isError"] and res["data"].get("status") == status, f"{tool} {str(arguments)[:120]}: expected a {status} tool error, got {res}")

    # A chain whose first certificate is for another key (here the CA's own) could never complete a handshake.
    ca_only = len(ca_der).to_bytes(3, "big") + ca_der + b"\x00\x00"
    refused("adamant_tls_cert", {"cert_list_hex": ca_only.hex(), "cert_count": 1, "cert_alg": 0, "commit": True}, 422)
    _, st_leaf = mcp_tool("adamant_status", {"full": True})
    require(st_leaf["data"]["tls_cert_custom"] is False, "a refused certificate chain was installed")

    _, tlsc_res = mcp_tool(
        "adamant_tls_cert",
        {"cert_list_hex": cert_list_bytes.hex(), "cert_count": 2, "cert_alg": 0, "commit": True},
        use_tls=True,
    )
    require(not tlsc_res["isError"] and tlsc_res["data"]["tls_cert_custom"] is True and tlsc_res["data"]["committed"] is True, f"adamant_tls_cert failed: {tlsc_res}")

    # Verify STRICT CERT_REQUIRED + check_hostname=True TLS 1.3 handshake to adamant.baifai.dev!
    st_strict, _, _, _, _ = sim.tls13_exchange(
        b"GET /.well-known/adamant.json HTTP/1.1\r\nHost: adamant.baifai.dev\r\n\r\n",
        53888,
        ca_pem=ca_pem_str,
        server_hostname="adamant.baifai.dev",
    )
    require(st_strict == 200, "Strict CERT_REQUIRED TLS 1.3 handshake failed!")

    # Mint Web-Only Agent Seal (ns_mask=1 [/web], rights=11 [READ|WRITE|COMMIT])
    _, web_cap_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 11})
    web_cap = web_cap_res["data"]["token"]
    require(web_cap.startswith("cap_") and len(web_cap) == 69, f"bad minted capability token: {web_cap}")

    # Web-Only Agent CAN update /index.html & commit, CANNOT see /kv (404) or /sys power (404)!
    v1_html = "<!doctype html><html><body><h1>Adamant AI Agent v1</h1></body></html>\n"
    _, wp_ok = mcp_tool("adamant_put_file", {"path": "/index.html", "content": v1_html, "commit": True}, token=web_cap)
    require(not wp_ok["isError"] and wp_ok["data"]["committed"] is True, f"Web sub-agent put_file failed: {wp_ok}")

    _, wp_kv_deny = mcp_tool("adamant_kv_put", {"key": "pwn", "value": "1"}, token=web_cap)
    require(wp_kv_deny["isError"] and wp_kv_deny["data"]["status"] == 404, f"Web sub-agent must get 404 on /kv: {wp_kv_deny}")

    _, wp_pwr_deny = mcp_tool("adamant_system_power", {"action": "reboot"}, token=web_cap)
    require(wp_pwr_deny["isError"] and wp_pwr_deny["data"]["status"] == 404, f"Web sub-agent must get 404 on /sys: {wp_pwr_deny}")

    # REST must enforce the same seal as MCP, and only root may read instance_id (it is an identifier, not a credential).
    rest_port = 53900

    def rest(method: str, path: str, body: str = "", token: str = OWNER):
        nonlocal rest_port
        rest_port += 1
        raw = (
            f"{method} {path} HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {token}\r\n"
            f"Content-Length: {len(body)}\r\n\r\n{body}"
        ).encode("ascii")
        status, _, reply, _, _ = sim.tls13_exchange(raw, rest_port)
        return status, reply.decode("utf-8", errors="replace")

    _, zero_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 0})
    zero_cap = zero_res["data"]["token"]
    denied = [
        (zero_cap, "POST", "/_adamant/config", '{"rotate_token":"delegated-takeover-0001"}', 403),
        (zero_cap, "POST", "/_baifai/config", '{"rotate_token":"delegated-takeover-0001"}', 403),
        (zero_cap, "GET", "/_adamant/status", "", 403),
        (zero_cap, "PUT", "/_adamant/site/index.html", "pwn", 403),
        (zero_cap, "DELETE", "/_adamant/site/index.html", "", 403),
        (zero_cap, "GET", "/_adamant/site/index.html", "", 403),
        (zero_cap, "POST", "/_adamant/commit", "{}", 403),
        (zero_cap, "POST", "/_adamant/rollback", "{}", 403),
        (web_cap, "PUT", "/_adamant/kv/pwn", "1", 404),
        (web_cap, "GET", "/_adamant/kv/db/stock", "", 404),
        (web_cap, "POST", "/_adamant/power", '{"action":"reboot"}', 404),
        (web_cap, "POST", "/_adamant/config", "{}", 404),
    ]
    for tok, method, path, body, want in denied:
        got, reply = rest(method, path, body, tok)
        require(got == want, f"REST {method} {path} with a delegated seal: expected {want}, got {got}: {reply[:200]}")
    for tok in (zero_cap, web_cap):
        _, st_del = mcp_tool("adamant_status", {"full": True}, token=tok)
        require(INSTANCE_ID not in json.dumps(st_del), "delegated adamant_status disclosed instance_id")
    got, reply = rest("GET", "/_adamant/status", token=web_cap)
    require(got == 200 and INSTANCE_ID not in reply, "delegated REST status failed or disclosed instance_id")
    got, reply = rest("GET", "/_adamant/health", token=zero_cap)
    require(got == 200 and INSTANCE_ID not in reply, "delegated REST health failed or disclosed instance_id")
    got, reply = rest("GET", "/_adamant/status")
    require(got == 200 and INSTANCE_ID in reply, "root REST status must still work and show instance_id")

    # Only the root token may replace the root token, even when a delegated seal holds every right.
    _, all_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 255, "rights": 511})
    all_cap = all_res["data"]["token"]
    for path in ("/_adamant/config", "/_baifai/config"):
        got, reply = rest("POST", path, '{"cache_mode":3,"rotate_token":"delegated-takeover-0001","rotate_token_confirm":"delegated-takeover-0001"}', all_cap)
        require(got == 403, f"POST {path} let a delegated seal rotate the root token: {got} {reply[:200]}")
    _, rot_del = mcp_tool("adamant_configure", {"cache_mode": 3, "rotate_token": "delegated-takeover-0001", "rotate_token_confirm": "delegated-takeover-0001"}, token=all_cap)
    require(rot_del["isError"] and rot_del["data"]["status"] == 403, f"delegated adamant_configure rotated the root token: {rot_del}")
    for bad in ('{"cache_mode":3,"rotate_token":7}', '{"cache_mode":3,"rotate_token" : null}'):
        got, reply = rest("POST", "/_adamant/config", bad, all_cap)
        require(got == 403, f"a delegated seal named rotate_token and was not refused: {bad} {got} {reply[:200]}")
    got, _ = rest("GET", "/_adamant/status", token="delegated-takeover-0001")
    require(got == 401, f"the refused root token was accepted: {got}")
    got, reply = rest("GET", "/_adamant/status")
    require(got == 200 and '"cache_mode":3' not in reply, "a refused rotation still changed the root token or cache_mode")
    got, _ = rest("POST", "/_adamant/config", "{}", all_cap)
    require(got == 200, f"a delegated ADMIN seal must keep the other config fields: {got}")

    # `"commit": true` is the same act as adamant_commit: a /web READ|WRITE seal without COMMIT is refused
    # before anything is staged, exactly as adamant_commit refuses it, and nothing changes.
    _, web_rw_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 3})
    web_rw_cap = web_rw_res["data"]["token"]
    _, st_nc_before = mcp_tool("adamant_status", {"full": True})
    _, nc_put = mcp_tool("adamant_put_file", {"path": "/nocommit.html", "content": "x", "commit": True}, token=web_rw_cap)
    require(nc_put["isError"] and nc_put["data"]["status"] == 403, f"commit flag without COMMIT must be 403: {nc_put}")
    _, nc_cmt = mcp_tool("adamant_commit", {}, token=web_rw_cap)
    require(nc_cmt["isError"] and nc_cmt["data"]["status"] == 403, f"adamant_commit without COMMIT must be 403: {nc_cmt}")
    _, nc_get = mcp_tool("adamant_get_file", {"path": "/nocommit.html"}, token=web_rw_cap)
    _, st_nc_after = mcp_tool("adamant_status", {"full": True})
    require(
        nc_get["isError"]
        and all(st_nc_after["data"][k] == st_nc_before["data"][k] for k in ("generation", "nvme_commits", "files", "staged_dirty")),
        f"refused commit flag must not stage or commit: {nc_get} {st_nc_before['data']} -> {st_nc_after['data']}",
    )

    # Mint Read-Only DB Inspector Agent Seal (ns_mask=2 [/kv], rights=1 [READ])
    _, db_ro_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 2, "rights": 1})
    db_ro_cap = db_ro_res["data"]["token"]
    _, db_scan_ok = mcp_tool("adamant_kv_scan", {"prefix": "db/"}, token=db_ro_cap)
    require(not db_scan_ok["isError"] and db_scan_ok["data"]["count"] == 1, f"DB RO scan failed: {db_scan_ok}")
    _, db_put_deny = mcp_tool("adamant_kv_put", {"key": "db/stock", "value": "999"}, token=db_ro_cap)
    require(db_put_deny["isError"] and db_put_deny["data"]["status"] == 403, f"DB RO agent must get 403 on write: {db_put_deny}")

    # Negative authorization matrix for the REST control plane (/_adamant/* and /_baifai/*):
    # an attenuated seal must be refused (403 or 404, never 2xx) on every route its MCP rights do not
    # cover, must change nothing, and must never be shown the instance-id.
    _, ro_web_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 1})
    require(
        not ro_web_res["isError"] and ro_web_res["data"]["ns_mask"] == 1 and ro_web_res["data"]["rights"] == 1,
        f"could not mint READ-only /web seal: {ro_web_res}",
    )
    ro_web_cap = ro_web_res["data"]["token"]

    def rest_call(method: str, path: str, token: str | None, body: bytes = b"") -> tuple[int, bytes]:
        nonlocal next_port
        next_port += 1
        auth_line = f"Authorization: Bearer {token}\r\n" if token else ""
        rest_req = (
            f"{method} {path} HTTP/1.1\r\nHost: adamant.local\r\n{auth_line}Content-Length: {len(body)}\r\n\r\n"
        ).encode("ascii") + body
        st_rest, _, b_rest, _, _ = sim.tls13_exchange(rest_req, next_port)
        return st_rest, b_rest

    neg_fields = ("auth_mode", "generation", "nvme_commits", "files", "kv_records", "staged_dirty", "merkle_root_sha256")
    _, neg_before = mcp_tool("adamant_status", {"full": True})
    rest_denied_for_web_ro = (
        ("POST", "/config", b'{"rotate_token":"negative-matrix-token-0001"}'),
        ("POST", "/commit", b"{}"),
        ("POST", "/rollback", b"{}"),
        ("PUT", "/kv/negative-matrix", b"1"),
        ("GET", "/kv/db/stock", b""),
        ("POST", "/power", b'{"action":"shutdown"}'),
        ("PUT", "/site/negative-matrix.html", b"<h1>negative</h1>"),
        ("DELETE", "/site/index.html", b""),
    )
    for rest_prefix in ("/_adamant", "/_baifai"):
        for neg_method, neg_sub, neg_body in rest_denied_for_web_ro:
            st_neg, b_neg = rest_call(neg_method, rest_prefix + neg_sub, ro_web_cap, neg_body)
            require(
                st_neg in (403, 404),
                f"READ-only /web seal must be refused on REST {neg_method} {rest_prefix}{neg_sub}, got {st_neg}: {b_neg[:120]!r}",
            )
            require(INSTANCE_ID.encode() not in b_neg, f"instance-id disclosed on refused REST {neg_method} {rest_prefix}{neg_sub}")
        # The READ|WRITE|COMMIT /web seal has no business in /sys or /kv on this plane either.
        for neg_method, neg_sub, neg_body in rest_denied_for_web_ro[:1] + rest_denied_for_web_ro[3:6]:
            st_neg, b_neg = rest_call(neg_method, rest_prefix + neg_sub, web_cap, neg_body)
            require(
                st_neg in (403, 404),
                f"/web seal must be refused on REST {neg_method} {rest_prefix}{neg_sub}, got {st_neg}: {b_neg[:120]!r}",
            )
        st_neg, b_neg = rest_call("POST", rest_prefix + "/commit", None, b"{}")
        require(st_neg == 401, f"unauthenticated REST commit must be 401, got {st_neg}")

    # The refused requests changed nothing and the root bearer was not rotated.
    st_root_rest, b_root_rest = rest_call("GET", "/_adamant/status", OWNER)
    require(
        st_root_rest == 200 and json.loads(b_root_rest)["instance_id"] == INSTANCE_ID,
        f"root bearer must still pass on REST status: {st_root_rest} {b_root_rest[:120]!r}",
    )
    _, neg_after = mcp_tool("adamant_status", {"full": True})
    require(
        all(neg_before["data"][k] == neg_after["data"][k] for k in neg_fields),
        f"refused REST requests changed state: {[(k, neg_before['data'][k], neg_after['data'][k]) for k in neg_fields]}",
    )
    _, kv_neg = mcp_tool("adamant_kv_get", {"key": "negative-matrix"})
    require(kv_neg["data"].get("found") is False, f"refused REST kv PUT left a tuple behind: {kv_neg}")

    # A seal never reads the instance-id back: MCP status, catalog and namespace walk, REST health/status.
    for iid_tool, iid_args in (
        ("adamant_status", {}),
        ("adamant_list_files", {}),
        ("adamant_ns_walk", {"path": "/web"}),
    ):
        _, iid_res = mcp_tool(iid_tool, iid_args, token=ro_web_cap)
        require(
            not iid_res["isError"] and iid_res["data"].get("instance_id", "redacted") == "redacted" and INSTANCE_ID not in json.dumps(iid_res),
            f"instance-id not redacted for a READ-only /web seal in {iid_tool}: {iid_res['data'].get('instance_id')}",
        )
    for iid_path in ("/_adamant/health", "/_adamant/status", "/_baifai/status"):
        st_hl, b_hl = rest_call("GET", iid_path, ro_web_cap)
        require(
            st_hl in (200, 403, 404) and INSTANCE_ID.encode() not in b_hl,
            f"REST GET {iid_path} disclosed the instance-id to a seal: {st_hl}",
        )

    # A refused request changes nothing and says so. Every request below is refused whole; the state is read back.
    def seal(ns_mask: int, rights: int) -> str:
        return mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": ns_mask, "rights": rights})[1]["data"]["token"]

    def state_word(offset: int, fmt: str = "<I") -> int:
        return struct.unpack(fmt, sim.cpu.mem_read(sim.state_at + offset, struct.calcsize(fmt)))[0]

    same_fields = (*neg_fields, "cache_mode", "csp_strict", "tls_cert_custom")
    _, ref_before = mcp_tool("adamant_status", {"full": True})

    # Configuration: one member that cannot be used refuses the body, also its other members. A root token has to
    # be presentable (20..95 printable characters without spaces, shaped neither like a seal nor like a bootstrap
    # token) and has to be sent twice, or the owner is locked out.
    for bad_member in (
        {"rotate_token": "nineteen-characters"},
        {"rotate_token": "only-named-once-in-the-request"},
        {"rotate_token": "named-twice-but-differently-1", "rotate_token_confirm": "named-twice-but-differently-2"},
        {"rotate_token": "A" * 43},
        {"rotate_token": 12345678},
        {"rotate_token": "x" * 96},
        {"rotate_token": "three words here"},
        {"rotate_token": "read-with-its-newline\n"},
        {"rotate_token": "cap_0123456789abcdef_0123456789abcdef"},
        {"acme_token": "without-acme_key_auth"},
    ):
        if "acme_token" not in bad_member and "once" not in str(bad_member):
            bad_member = {"rotate_token_confirm": bad_member["rotate_token"], **bad_member}
        bad_cfg = {"cache_mode": 3, "csp_strict": not ref_before["data"]["csp_strict"], **bad_member}
        got, reply = rest("POST", "/_adamant/config", json.dumps(bad_cfg))
        why = 422 if all(isinstance(v, str) for v in bad_member.values()) else 400      # a value of another type than the schema says is no request at all
        require(got == why, f"REST config {bad_member}: expected {why}, got {got}: {reply[:200]}")
        refused("adamant_configure", bad_cfg, why)

    # Power: an action that is missing or unknown schedules nothing.
    for bad_action in ("{}", '{"action":"restart"}', '{"action":3}'):
        got, reply = rest("POST", "/_adamant/power", bad_action)
        require(got == 400 and not sim.psci_calls, f"REST power {bad_action}: expected 400, got {got}: {reply[:200]}")
    slot_b = state_word(0x0358, "<Q")  # ST_AB_SLOT_B_META
    refused("adamant_system_power", {"action": "ab_upgrade", "version": 9}, 400)
    refused("adamant_system_power", {"action": "ab_upgrade"}, 501)
    require(state_word(0x0358, "<Q") == slot_b, "a refused A/B upgrade changed the slot B metadata")

    # JSON-RPC: an id that cannot be echoed exactly is an invalid request and the call is not executed.
    for bad_id in ("i" * 30, 'quo"te', 1.5):
        got, reply = rest("POST", "/mcp", json.dumps(
            {"jsonrpc": "2.0", "id": bad_id, "method": "tools/call", "params": {"name": "adamant_kv_put", "arguments": {"key": "refused", "value": "1"}}}
        ))
        require(got == 400 and json.loads(reply)["id"] is None and json.loads(reply)["error"]["code"] == -32600, f"id {bad_id!r}: {got} {reply[:200]}")
    got, reply = rest("POST", "/mcp", json.dumps({"jsonrpc": "2.0", "id": "i" * 29, "method": "ping"}))
    require(got == 200 and json.loads(reply)["id"] == "i" * 29, f"a 29-character id must be echoed: {got} {reply[:200]}")

    # Binary ACP asks for the rights of the tools it mirrors: COMMIT for the commit flag, a tree of the
    # adamant_commit row for COMMIT_MERKLE, SIGN for a signature.
    acp_new = b"refused"
    for want, opcode, tok, frame in (
        (403, 3, seal(2, 2), {"flags": 1, "arg0": len(acp_new), "payload": acp_new + b"1"}),
        (404, 6, seal(4 | 64, 511), {}),        # /dump and /plumb hold nothing that a commit could store
        (403, 5, seal(8, 511 - 256), {"payload": acp_chal}),
        (200, 5, seal(8, 256), {"payload": acp_chal}),
    ):
        acp_ref_st, *_ = acp_call(opcode, token=tok, **frame)
        require(acp_ref_st == want, f"ACP opcode {opcode} {frame}: expected {want}, got {acp_ref_st}")

    # A request that does not fit the receive buffer (131,056 bytes) is refused, not stored cut off.
    got, reply = rest("PUT", "/_adamant/site/cut-off.txt", "x" * 131_000)
    require(got == 413, f"oversized request: expected 413, got {got}: {reply[:200]}")

    # Persisting a certificate chain takes COMMIT in addition to the row of the tool (WRITE|ADMIN).
    chain = {"cert_list_hex": cert_list_bytes.hex(), "cert_count": 2, "cert_alg": 0, "commit": True}
    refused("adamant_tls_cert", chain, 403, token=seal(8, 66))

    _, ref_after = mcp_tool("adamant_status", {"full": True})
    require(
        all(ref_after["data"][k] == ref_before["data"][k] for k in same_fields) and ref_after["data"]["instance_id"] == INSTANCE_ID,
        f"refused requests changed state: {[(k, ref_before['data'][k], ref_after['data'][k]) for k in same_fields]}",
    )
    _, kv_ref = mcp_tool("adamant_kv_get", {"key": "refused"})
    require(kv_ref["data"].get("found") is False, f"a refused request stored a tuple: {kv_ref}")
    _, chain_ok = mcp_tool("adamant_tls_cert", chain, token=seal(8, 66 | 8))
    require(not chain_ok["isError"] and chain_ok["data"]["committed"] is True, f"certificate seal with COMMIT failed: {chain_ok}")

    # Instant O(1) Revocation of all delegated sub-agent capability seals!
    _, rev_res = mcp_tool("adamant_factotum", {"op": "revoke_all"})
    require(rev_res["data"]["new_epoch"] == 2, "epoch did not increment on revoke_all")
    st_rev, _ = mcp_tool("adamant_list_files", {}, token=web_cap)
    require(st_rev == 401, f"revoked capability seal must be rejected with 401, got {st_rev}")

    # 7. Venti `/dump/0/...` Time-Travel, ACID CAS 409, Proof-Carrying `/api/inventory`, Plumber, rcpu & Fault Isolation!
    print("[EMU 6/9] Verifying Venti /dump/0 time-travel, ACID KV CAS, /api/inventory DB capsule, & guard-page fault isolation...", flush=True)
    _, snap0 = mcp_tool("adamant_snapshot_create", {})
    require(snap0["data"]["slot"] == 0, f"expected snapshot slot 0: {snap0}")

    # Mutate /index.html to v2 & test ACID KV CAS (version 1 -> 2 succeeds; stale expected_version=1 -> 409!)
    v2_html = "<!doctype html><html><body><h1>Mutated v2</h1></body></html>\n"
    mcp_tool("adamant_put_file", {"path": "/index.html", "content": v2_html, "commit": False})
    _, cas_ok = mcp_tool("adamant_kv_put", {"key": "db/stock", "value": "80", "cas_mode": 1, "expected_version": 1})
    require(not cas_ok["isError"] and cas_ok["data"]["version"] == 2, f"CAS v1->v2 failed: {cas_ok}")
    _, cas_conflict = mcp_tool("adamant_kv_put", {"key": "db/stock", "value": "50", "cas_mode": 1, "expected_version": 1})
    require(cas_conflict["isError"] and cas_conflict["data"]["status"] == 409, f"expected 409 CAS conflict: {cas_conflict}")

    # Venti /dump/0/web/index.html & /dump/0/kv/db/stock read v1 state live without restoring, while writes get 405!
    _, dump_web = mcp_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html"})
    require(dump_web["data"]["content"] == v1_html, f"Venti /dump/0/web/index.html mismatch: {dump_web}")
    _, dump_kv = mcp_tool("adamant_ns_walk", {"path": "/dump/0/kv/db/stock"})
    require(dump_kv["data"]["value"] == "100", f"Venti /dump/0/kv/db/stock mismatch: {dump_kv}")
    _, dump_wr = mcp_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html", "op": "write"})
    require(dump_wr["isError"] and dump_wr["data"]["status"] == 405, f"Venti /dump write must be 405: {dump_wr}")

    # adamant_ns_walk returns data, so it needs READ like adamant_kv_get: a WRITE-only /kv seal is refused,
    # a READ-only /kv seal still walks /kv but may not ask for op "write".
    _, kv_w_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 2, "rights": 2})
    _, walk_w = mcp_tool("adamant_ns_walk", {"path": "/kv/db/stock"}, token=kv_w_res["data"]["token"])
    require(walk_w["isError"] and walk_w["data"]["status"] == 403, f"ns_walk without READ must be 403: {walk_w}")
    _, kv_r_res = mcp_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 2, "rights": 1})
    _, walk_r = mcp_tool("adamant_ns_walk", {"path": "/kv/db/stock"}, token=kv_r_res["data"]["token"])
    require(not walk_r["isError"], f"ns_walk with READ must still work: {walk_r}")
    _, walk_rw = mcp_tool("adamant_ns_walk", {"path": "/kv/db/stock", "op": "write"}, token=kv_r_res["data"]["token"])
    require(walk_rw["isError"] and walk_rw["data"]["status"] == 403, f"ns_walk op=write without WRITE must be 403: {walk_rw}")

    # Restore Snapshot 0 -> rolls back both /index.html (v1_html) and db/stock ("100")!
    # The drafts of the page and of the record are still drafts, and the answer says so.
    _, restored = mcp_tool("adamant_snapshot_restore", {"slot": 0})
    require(not restored["isError"] and restored["data"]["your_drafts"] == 2, f"snapshot restore: {restored}")
    _, dropped = mcp_tool("adamant_rollback", {})
    require(not dropped["isError"] and dropped["data"]["dropped"] == 2, f"rollback of the drafts: {dropped}")

    # Server functions: a deployment names a built-in handler and the SHA-256 of its code; a caller's word about a proof
    # is worth nothing. DB_DEBIT_FLOOR (op=7) is deployed for the public with the key it may use.
    digests = mcp_tool("adamant_status", {"full": True})[1]["data"]["service_handlers"]
    op7 = {"route": "/api/inventory", "handler_op": 7, "kv_key": "db/stock", "module_sha256": digests[6]}
    refused("adamant_service_deploy", {"route": "/api/bad", "handler_op": 2, "proven_total": False}, 400)
    refused("adamant_service_deploy", {"route": "/api/bad", "handler_op": 2, "module_sha256": digests[1], "proven_total": True}, 400)
    refused("adamant_service_deploy", {"route": "/api/bad", "handler_op": 2, "module_sha256": digests[2]}, 422)
    refused("adamant_service_deploy", {"route": "/api/bad", "handler_op": 2}, 400)

    _, good_svc = mcp_tool("adamant_service_deploy", {**op7, "public": True, "kv_read": True, "kv_write": True, "plumb": True, "commit": True})
    require(not good_svc["isError"] and good_svc["data"]["deployed"] is True, f"service deploy failed: {good_svc}")

    def service(query: str, token: str | None = None) -> tuple[int, dict]:
        nonlocal next_port
        next_port += 1
        auth_line = f"Authorization: Bearer {token}\r\n" if token else ""
        st_svc, _, b_svc, _, _ = sim.tls13_exchange(f"GET /api/inventory?{query} HTTP/1.1\r\nHost: adamant.local\r\n{auth_line}\r\n".encode("ascii"), next_port)
        return st_svc, json.loads(b_svc)

    # Hit /api/inventory?param=25 -> debits db/stock from 100 to 75!
    st_api, b_api = service("param=25")
    require(st_api == 200 and b_api["result"] == 75, f"/api/inventory debit failed: {b_api}")

    # Route semantic Plumber message to port 0 (/api/inventory) with param=15 -> debits 75 -> 60!
    _, pl_res = mcp_tool("adamant_plumb", {"dst_port": 0, "param": 15})
    require(not pl_res["isError"] and pl_res["data"]["result"] == 60, f"Plumber delivery failed: {pl_res}")

    # rcpu capsule evaluation (`rfork` strips /net & /sys -> rfork_ns_mask == 111!)
    _, rcpu_res = mcp_tool("adamant_rcpu_eval", {"handler_op": 1, "param": 40, "kv_key": "db/stock"})
    require(
        not rcpu_res["isError"] and rcpu_res["data"]["rfork_ns_mask"] == 111 and rcpu_res["data"]["result"] == 100,
        f"rcpu eval failed: {rcpu_res}",
    )

    # The fault probe is a diagnostic for callers that may run capsules (/srv + EXEC): without a
    # credential `?fault=1` is refused, the service does not run and nothing is isolated.
    st_nflt, b_nflt = service("fault=1")
    _, st_nflt_after = mcp_tool("adamant_status", {"full": True})
    require(
        st_nflt == 401 and b_nflt.get("ok") is False and st_nflt_after["data"]["fault_isolations"] == 0,
        f"unauthenticated fault probe must be refused: {st_nflt} {b_nflt}",
    )

    # Trigger hardware MMU guard-page fault inside worker (`/api/inventory?fault=1`) -> isolated without panic!
    # The probe loads from the guard page at EL0. If that did not trap, the answer would be the loaded value and 200.
    st_flt, flt_json = service("fault=1", OWNER)
    require(st_flt == 500 and flt_json["error"] == "worker_fault_isolated" and flt_json["fault_isolations"] == 1, f"fault isolation failed: {flt_json}")

    # 8. Stateful Firewall CIDR Block Verification
    print("[EMU 7/9] Verifying Stateful Firewall CIDR Drop & Audit Ledger...", flush=True)
    # A rule with a member that is not understood, or that would block nothing or nearly everything, is refused whole.
    def fw_rule() -> tuple[int, ...]:
        return tuple(state_word(o) for o in (0x0328, 0x032C, 0x0324))  # ST_FW_DENY_IP, ST_FW_DENY_MASK, ST_FW_SYN_CAP

    fw_idle = fw_rule()
    refused("adamant_firewall_rule", {"deny_ipv4": ATTACKER_IP}, 422)
    require(fw_rule() == fw_idle == (0, 0, 256), f"refused firewall rule changed the rule in force: {fw_rule()}")
    mcp_tool("adamant_firewall_rule", {"deny_ipv4": ATTACKER_IP, "deny_mask": 0xFFFFFFFF})
    fw_in_force = (ATTACKER_IP, 0xFFFFFFFF, 256)
    for bad_rule in (
        {"deny_ipv4": "203.0.113.10", "deny_mask": 0xFFFFFFFF},
        {"deny_ipv4": 0xCB00710A, "deny_mask": 0xFF00FF00},
        {"deny_ipv4": 0xCB00710A, "deny_mask": 0xFE000000},
        {"deny_ipv4": 1 << 32},
        {"deny_mask": True},
        {"syn_burst_cap": 15},
        {"syn_burst_cap": 65536},
        {"syn_burst_cap": "512"},
        {"syn_burst_cap": 512.5},
    ):
        refused("adamant_firewall_rule", bad_rule, 400 if any(isinstance(v, (str, bool)) for v in bad_rule.values()) else 422)
        require(fw_rule() == fw_in_force, f"refused firewall rule {bad_rule} changed the rule in force: {fw_rule()}")
    # Changing only the burst cap leaves the address rule as it is (one from an older volume too, see tests/security/test_network.py).
    _, fw_cap = mcp_tool("adamant_firewall_rule", {"deny_ipv4": None, "syn_burst_cap": 512})
    require(not fw_cap["isError"] and fw_rule() == (ATTACKER_IP, 0xFFFFFFFF, 512), f"burst cap change failed: {fw_cap} {fw_rule()}")
    _, fw_all = mcp_tool("adamant_firewall_rule", {"syn_burst_cap": 256, "deny_mask": 0xFFFFFFFF})
    require(not fw_all["isError"] and fw_rule() == fw_in_force, f"firewall rule update failed: {fw_all} {fw_rule()}")
    sim.client_rx_frames.clear()
    sim.inject_rx_frame(build_tcp_pkt(GW_MAC, OUR_MAC, ATTACKER_IP, OUR_IP, 44444, 443, 1000, 0, 0x02))
    sim.step_os(300_000)
    require(len(sim.client_rx_frames) == 0, "Firewall failed to drop blocked CIDR SYN!")

    # Commit state & verify hash-chained audit logs + metrics
    mcp_tool("adamant_commit", {})
    _, aud_res = mcp_tool("adamant_audit_logs", {})
    require(aud_res["data"]["total_entries"] >= 8, f"expected >=8 audit entries: {aud_res}")

    # 9. Cold Reboot Persistence + NVMe Venti /dump Recovery + Instant ARM PSCI SYSTEM_RESET (0x84000009)!
    print("[EMU 8/9] Cold-rebooting fresh CPU to verify NVMe Merkle CoW + TLS 1.3 + Venti /dump/0 persistence...", flush=True)
    sim2 = AdamantGravitonSimulator(efi_bytes, elf_syms, disk_bytes, nvram=sim.nvram)  # the same machine: disk and firmware variables
    uart2 = sim2.boot()
    require(sim2.ready_reached, f"Cold reboot failed:\n{uart2}")
    require("[BOOTSTRAP]" not in uart2, "a machine that has an owner printed another bootstrap token")
    owner_port = 54100

    def owner(method: str, path: str, body: str = "", token: str = OWNER) -> tuple[int, dict]:
        nonlocal owner_port
        owner_port += 1
        raw = (
            f"{method} {path} HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {token}\r\n"
            f"Content-Length: {len(body)}\r\n\r\n{body}"
        ).encode("ascii")
        status, _, reply, _, _ = sim2.tls13_exchange(raw, owner_port)
        return status, json.loads(reply)

    sim2.enforce_4level_mmu_tables()

    st_r, h_r, b_r, _, _ = sim2.tls13_exchange(
        b"GET / HTTP/1.1\r\nHost: adamant.baifai.dev\r\n\r\n",
        54001,
        ca_pem=ca_pem_str,
        server_hostname="adamant.baifai.dev",
    )
    require(st_r == 200 and b_r.decode("utf-8") == v1_html, "Website or CA-signed TLS 1.3 cert chain lost across cold reboot!")
    require(h_r.get("accept-ranges") == "bytes" and h_r.get("x-baifai-engine") == "baifaiWbServer", f"missing Range/Engine headers: {h_r}")

    # Verify RFC 9110 Range (206 Partial Content & 416), canonical www.baifai.dev 301 redirect, and >100 KiB ACK-paced TLS 1.3 streaming!
    st_rng, h_rng, b_rng = sim2.http_exchange(
        b"GET /index.html HTTP/1.1\r\nHost: adamant.local\r\nRange: bytes=0-14\r\n\r\n", 54010
    )
    require(
        st_rng == 206 and b_rng == v1_html.encode()[:15] and h_rng.get("content-range") == f"bytes 0-14/{len(v1_html)}",
        f"Range 206 failed: {st_rng} {h_rng} {b_rng!r}",
    )
    st_r416, h_r416, _ = sim2.http_exchange(
        b"GET /index.html HTTP/1.1\r\nHost: adamant.local\r\nRange: bytes=99999-100000\r\n\r\n", 54011
    )
    require(st_r416 == 416 and h_r416.get("content-range") == f"bytes */{len(v1_html)}", f"Range 416 failed: {st_r416} {h_r416}")

    st_www, h_www, _ = sim2.http_exchange(
        b"GET /docs/?q=1 HTTP/1.1\r\nHost: www.baifai.dev\r\n\r\n", 54012
    )
    require(st_www == 301 and h_www.get("location") == "https://baifai.dev/docs/?q=1", f"www 301 redirect failed: {st_www} {h_www}")

    # Stage & commit a 120 KiB asset (~89 TCP segments = 8 ACK-paced window bursts!) and stream over OpenSSL TLS 1.3!
    big_blob = ("BAIFAI-ACK-PACED-STREAM-" * 5000).encode("ascii")  # 120,000 bytes
    put_big_req = (
        f"PUT /_adamant/site/big.txt HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\n"
        f"Content-Length: {len(big_blob)}\r\n\r\n"
    ).encode("ascii") + big_blob
    st_pb, _, _, _, _ = sim2.tls13_exchange(put_big_req, 54013)
    require(st_pb in (200, 201), f"120 KiB REST stage put failed: {st_pb}")
    st_cb, _, _, _, _ = sim2.tls13_exchange(
        f"POST /_adamant/commit HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\nContent-Length: 2\r\n\r\n{{}}".encode("ascii"),
        54014,
    )
    require(st_cb == 200, f"120 KiB commit failed: {st_cb}")
    st_gb, _, b_gb, _, _ = sim2.tls13_exchange(
        b"GET /big.txt HTTP/1.1\r\nHost: adamant.baifai.dev\r\n\r\n",
        54015,
        ca_pem=ca_pem_str,
        server_hostname="adamant.baifai.dev",
    )
    require(st_gb == 200 and b_gb == big_blob, f"120 KiB ACK-paced TLS 1.3 download mismatch: st={st_gb} len={len(b_gb)}")

    # Verify Venti /dump/0/web/index.html still loads from NVMe after cold reboot!
    rpc_dump = json.dumps(
        {"jsonrpc": "2.0", "id": 99, "method": "tools/call", "params": {"name": "adamant_ns_walk", "arguments": {"path": "/dump/0/web/index.html"}}}
    ).encode()
    _, _, b_dmp2, _, _ = sim2.tls13_exchange(
        (
            f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\n"
            f"Content-Type: application/json\r\nContent-Length: {len(rpc_dump)}\r\n\r\n"
        ).encode()
        + rpc_dump,
        54002,
    )
    dmp2_data = json.loads(json.loads(b_dmp2)["result"]["content"][0]["text"])
    require(dmp2_data.get("content") == v1_html, f"NVMe Venti /dump/0 lost across cold reboot: {dmp2_data}")

    # REST mutations leave an audit record with the status that was answered.
    def last_audit() -> tuple[str, int]:
        _, logs = owner("POST", "/mcp", json.dumps({"jsonrpc": "2.0", "id": 101, "method": "tools/call", "params": {"name": "adamant_audit_logs", "arguments": {}}}))
        entry = max(json.loads(logs["result"]["content"][0]["text"])["entries"], key=lambda e: e["seq"])
        return entry["event"], entry["status"]

    st_kv, _ = owner("PUT", "/_adamant/kv/audited", "1")
    require((st_kv, last_audit()) == (201, ("rest:kv_put /kv/audited", 201)), f"REST kv PUT audit record: {st_kv} {last_audit()}")
    st_rb, _ = owner("POST", "/_adamant/rollback", "{}")
    require((st_rb, last_audit()) == (200, ("rest:rollback", 200)), f"REST rollback audit record: {st_rb} {last_audit()}")

    # Rotating the root token takes effect at once: the new token is accepted, the previous one is not.
    rotated = "rotated-root-token-0001"
    twice = lambda new: json.dumps({"rotate_token": new, "rotate_token_confirm": new})
    rotation = [
        owner("POST", "/_adamant/config", twice(rotated))[0],
        owner("GET", "/_adamant/status")[0],
        owner("GET", "/_adamant/status", token=rotated)[0],
        owner("POST", "/_adamant/config", twice(OWNER), token=rotated)[0],
        owner("GET", "/_adamant/status", token=rotated)[0],
        owner("GET", "/_adamant/status")[0],
    ]
    require(rotation == [200, 401, 200, 200, 401, 200], f"root token rotation: {rotation}")

    # Without TLS nothing privileged is answered, whatever credential comes along (the connection is closed instead).
    for clear_req in (
        f"GET /_adamant/status HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\n\r\n",
        "GET /_adamant/status HTTP/1.1\r\nHost: adamant.local\r\n\r\n",
        f"GET / HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\n\r\n",
    ):
        owner_port += 1
        st_clr, h_clr, b_clr = sim2.http_exchange(clear_req.encode("ascii"), owner_port)
        require(st_clr == 403 and json.loads(b_clr)["error"] == "tls_required" and h_clr.get("connection") == "close", f"cleartext {clear_req[:40]!r}: {st_clr} {b_clr[:120]!r}")

    # Schedule PSCI hardware reboot over MCP and verify `HVC #0` fires with `0x84000009`!
    print("[EMU 9/9] Verifying ARM PSCI SYSTEM_RESET (0x84000009) via HVC #0...", flush=True)
    rpc_pwr = json.dumps(
        {"jsonrpc": "2.0", "id": 100, "method": "tools/call", "params": {"name": "adamant_system_power", "arguments": {"action": "reboot"}}}
    ).encode()
    st_p, _, b_p, _, _ = sim2.tls13_exchange(
        (
            f"POST /mcp HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {OWNER}\r\n"
            f"Content-Type: application/json\r\nContent-Length: {len(rpc_pwr)}\r\n\r\n"
        ).encode()
        + rpc_pwr,
        54003,
    )
    require(st_p == 200, "power reboot request failed")
    pwr_reply = json.loads(json.loads(b_p)["result"]["content"][0]["text"])
    require(pwr_reply.get("power_scheduled") is True, f"power reboot reply did not come from the OS: {b_p[:160]!r}")
    if not sim2.psci_calls:
        sim2.step_os(2_000_000)
    require(sim2.psci_calls == [0x84000009], f"expected PSCI_SYSTEM_RESET 0x84000009, got {sim2.psci_calls}")

    report = {
        "verified": True,
        "efi_sha256": hashlib.sha256(efi_bytes).hexdigest(),
        "backend": sim.backend,
        "rebuilt_a64_words": k_size // 4,
        "equal_generations": 2,
        "tamper_rejection_checked": True,
        "mmu_4level_wx": mmu_report,
        "tls13_live_openssl": {"version": tls_v, "cipher": tls_c, "openssl": ssl.OPENSSL_VERSION, "hsts": True},
        "acp_binary_protocol_checked": True,
        "factotum_ed25519_openssl_verified": True,
        "factotum_private_key_403_verified": True,
        "rfork_subagent_capability_isolation_and_o1_revocation_checked": True,
        "venti_dump_time_travel_and_405_immutability_checked": True,
        "acid_kv_cas_scan_and_db_debit_service_checked": True,
        "hardware_guard_page_fault_isolation_checked": True,
        "ipv6_ndp_and_icmpv6_checked": True,
        "stateful_firewall_cidr_drop_checked": True,
        "refused_requests_change_nothing_checked": True,
        "root_token_rotation_checked": True,
        "bootstrap_claim_checked": True,
        "cleartext_control_plane_refused_checked": True,
        "nvme_merkle_cow_cold_reboot_persistence_checked": True,
        "psci_system_reset_0x84000009_checked": True,
        "factotum_p256_refuses_other_text": p256_refuses_other_text,
        "boot1_uart": re.sub(r"(\[BOOTSTRAP\] token=)\S+", r"\1<not recorded>", uart1),
    }
    (OUT / f"emulation_report.{sim.backend}.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
