#!/usr/bin/env python3
"""Measure reboot recovery and request latency on a temporary Adamant Graviton instance.

Launches one instance from --ami-id, runs the trials, writes the report and
terminates the instance. Every trial is kept, including failures. Latency is
measured from the calling machine over the public internet with a new TCP and
TLS 1.3 connection per request, so it includes network round trips.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import socket
import statistics
import struct
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "cloud/aws")]
import deploy_ec2 as d  # noqa: E402


def summary(xs: list[float]) -> dict:
    s = sorted(xs)
    return {
        "n": len(s),
        "median": round(statistics.median(s), 4),
        "mean": round(statistics.fmean(s), 4),
        "stdev": round(statistics.stdev(s), 4) if len(s) > 1 else None,
        "min": round(s[0], 4),
        "p95": round(s[max(0, -(-95 * len(s) // 100) - 1)], 4),
        "max": round(s[-1], 4),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--region", type=d.policy.region, default="us-east-1")
    ap.add_argument("--ami-id", required=True)
    ap.add_argument("--efi-sha256", required=True, help="the image the AMI must be made of")
    ap.add_argument("--admin-cidr", action="append", required=True, metavar="CIDR", help="the network this machine measures from")
    ap.add_argument("--vpc-id", required=True)
    ap.add_argument("--subnet-id", required=True)
    ap.add_argument("--reboots", type=int, default=10)
    ap.add_argument("--requests", type=int, default=100)
    ap.add_argument("--out", type=Path, default=d.OUT / "measurements.json", help="cloud/aws/measurements.json is the record the paper cites")
    a = ap.parse_args()

    tmp = tempfile.TemporaryDirectory()
    inst = d.launch_instance(
        a.region, admin_cidrs=a.admin_cidr, vpc_id=a.vpc_id, subnet_id=a.subnet_id, ami_id=a.ami_id, efi_sha256=a.efi_sha256,
        name="adamant-measure-temporary", token_out=Path(tmp.name) / "owner",
    )
    iid, ip = inst["instance_id"], inst["public_ip"]
    owner = Path(inst["owner_token_file"]).read_text().strip()
    # Every request is a new connection, and every connection is checked against the machine's key.
    cli = d.adamantctl.AdamantAgentClient(f"https://{ip}", token=owner, timeout=5.0, pin=inst["pin"])

    def req(method: str, path: str, body: bytes = b"", timeout: float = 5.0) -> tuple[int, bytes]:
        cli.timeout = timeout
        status, _, reply = cli._request(method, path, body)
        return status, reply

    try:
        acp = struct.pack("<QIIQQQQQQ", 0x504341544E4D4441, 1, 0, 0, 0, 0, 0, 0, 0)
        mcp = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_status", "arguments": {}}}).encode()

        def tcp() -> None:
            socket.create_connection((ip, 443), timeout=5).close()

        def call(method: str, path: str, body: bytes) -> None:
            st, _ = req(method, path, body)
            if st != 200:
                raise RuntimeError(f"{path} returned {st}")

        kinds = {
            "tcp_connect_only": tcp,
            "acp_state_vec": lambda: call("POST", "/_acp", acp),
            "mcp_adamant_status": lambda: call("POST", "/mcp", mcp),
        }
        lat: dict[str, list[float]] = {k: [] for k in kinds}
        fails: dict[str, list[str]] = {k: [] for k in kinds}
        for _ in range(a.requests):  # interleaved, so network drift affects each kind alike
            for k, f in kinds.items():
                t = time.perf_counter()
                try:
                    f()
                    lat[k].append((time.perf_counter() - t) * 1000)
                except Exception as e:
                    fails[k].append(type(e).__name__)

        def handshakes(timeout: float) -> int:
            _, raw = req("POST", "/mcp", mcp, timeout=timeout)
            return json.loads(json.loads(raw)["result"]["content"][0]["text"])["tls13_handshakes"]

        boots, boot_fail = [], []
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_system_power", "arguments": {"action": "reboot"}}}).encode()
        for _ in range(a.reboots):
            # The handshake counter restarts at boot. A reply counts as recovery only
            # if the counter went down, so a reply sent before the reset is rejected.
            try:
                before = max(handshakes(5) for _ in range(6))
                st, _ = req("POST", "/mcp", body)
            except Exception as e:
                boot_fail.append(f"before reboot: {type(e).__name__}")
                continue
            t = time.perf_counter()
            if st != 200:
                boot_fail.append(f"power call returned {st}")
                continue
            while time.perf_counter() - t < 60:
                try:
                    if handshakes(0.5) < before:
                        boots.append(time.perf_counter() - t)
                        break
                except Exception:
                    pass
                time.sleep(0.05)
            else:
                boot_fail.append("no recovery in 60 s")
        rep = {
            "measured_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "platform": "AWS EC2 Graviton t4g.nano, " + a.region,
            "ami_id": a.ami_id,
            "efi_sha256": inst["efi_sha256"],
            "method": "client over public internet, new TCP and TLS 1.3 connection per request, sequential, interleaved; reboot time runs from the accepted power call to the first authenticated MCP status reply whose handshake counter has restarted",
            "latency_ms": {k: {**summary(v), "failures": fails[k]} for k, v in lat.items()},
            "reboot_recovery_seconds": {**summary(boots), "trials": [round(x, 3) for x in boots], "failures": boot_fail},
        }
        d._atomic_write_bytes(a.out, (json.dumps(rep, indent=2) + "\n").encode())
        print(json.dumps(rep, indent=2))
    finally:
        d.terminate(a.region, iid)
        d.forget_address(ip)
        tmp.cleanup()
        print("temporary instance terminated", file=sys.stderr)


if __name__ == "__main__":
    main()
