#!/usr/bin/env python3
"""Adamant OS 1.0 — Zero-Shell AI Agent SDK & Binary ACP / 21-Tool MCP Client (`adamantctl`).

Designed for autonomous AI agents operating bare-metal Adamant OS instances over Native TLS 1.3 (:443):
  - Binary Machine-to-Machine ACP Frames (`POST /_acp`, 64-byte `ADMNTACP` state-vector & Merkle protocol)
  - 21-Tool Plan 9 / 9front Synthetic Namespace MCP Portal (`POST /mcp`)
  - Factotum zero-key-exposure Ed25519 attestation & attenuated per-agent `rfork` capability minting
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import ssl
import struct
import sys
import urllib.error
import urllib.request

ACP_MAGIC = 0x504341544E4D4441  # b"ADMNTACP"


class AdamantAgentClient:
    """Zero-dependency TLS 1.3 Agent SDK for Adamant OS (`/mcp` + binary `/_acp`)."""

    def __init__(self, endpoint: str, token: str | None = None, timeout: float = 15.0):
        if "://" not in endpoint:
            endpoint = f"https://{endpoint}"
        self.base = endpoint.rstrip("/")
        self.token = token or os.environ.get("ADAMANT_TOKEN")
        self.timeout = timeout
        self._rpc_id = 0
        self.ssl_ctx = ssl.create_default_context()
        # Ephemeral RAM-only Factotum Ed25519 self-signed X.509v3 cert; pin/verify pubkey via Factotum!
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


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Adamant OS 1.0 Zero-Shell AI Agent SDK & Control Client")
    p.add_argument("--endpoint", required=True, help="Target Adamant host or URL (defaults to https://<host>)")
    p.add_argument("--token", default=None, help="Factotum capability seal cap_<meta>_<mac> or bootstrap token")
    sub = p.add_subparsers(dest="cmd", required=True)

    sub.add_parser("discover")
    sub.add_parser("status")
    sub.add_parser("metrics")
    sub.add_parser("tools")
    sub.add_parser("audit")
    sub.add_parser("commit")
    sub.add_parser("rollback")

    w = sub.add_parser("ns-walk")
    w.add_argument("path")
    w.add_argument("--op", default="read")

    f = sub.add_parser("factotum")
    f.add_argument("op", choices=["pubkeys", "sign", "mint_cap", "revoke_all", "export_private_key"])
    f.add_argument("--challenge", default="adamant-attestation")
    f.add_argument("--ns-mask", type=int, default=1)
    f.add_argument("--rights", type=int, default=11)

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
    cli = AdamantAgentClient(args.endpoint, args.token)

    if args.cmd == "discover":
        out = cli.discover()
    elif args.cmd == "metrics":
        print(cli.metrics())
        return 0
    elif args.cmd == "tools":
        out = cli.mcp_rpc("tools/list")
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
            {"op": args.op, "challenge": args.challenge, "ns_mask": args.ns_mask, "rights": args.rights},
        )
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
