#!/usr/bin/env python3
"""Measure the latency and the reboot time of an Adamant image on temporary Graviton instances.

Starts a small Linux instance as the client and, in the same subnet, one Adamant instance after the other from --ami-id.
The client runs measure_client.py, so neither the public internet nor the load of the operator's computer is in the
numbers. Every trial is kept, including failures. In the end the instances and the security groups made here are removed.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import io
import json
import os
from pathlib import Path
import statistics
import sys
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "cloud/aws")]
import deploy_ec2 as d  # noqa: E402

CLIENT_NAME, TARGET_NAME = "adamant-measure-client-temporary", "adamant-measure-temporary"
CLIENT_IMAGE = "resolve:ssm:/aws/service/ami-amazon-linux-latest/al2023-ami-kernel-default-arm64"
STEPS = ("connect", "handshake", "reply")


def summary(xs: list[float]) -> dict:
    s = sorted(xs)
    if not s:
        return {"n": 0}
    return {
        "n": len(s),
        "median": round(statistics.median(s), 4),
        "mean": round(statistics.fmean(s), 4),
        "stdev": round(statistics.stdev(s), 4) if len(s) > 1 else None,
        "min": round(s[0], 4),
        "p95": round(s[max(0, -(-95 * len(s) // 100) - 1)], 4),
        "p99": round(s[max(0, -(-99 * len(s) // 100) - 1)], 4),
        "max": round(s[-1], 4),
    }


def summarize(runs: list[dict]) -> dict:
    """All runs together. measure_client.py describes the samples."""
    latency = {}
    for kind in runs[0]["latency"]:
        samples = [s for r in runs for s in r["latency"][kind]["samples_ms"]]
        steps = {STEPS[i]: summary([s[i] for s in samples]) for i in range(len(samples[0]))} if samples else {}
        latency[kind] = {
            **summary([sum(s) for s in samples]),
            "steps": steps,
            "median_of_each_machine": [summary([sum(s) for s in r["latency"][kind]["samples_ms"]]).get("median") for r in runs],
            "failures": [[m, *f] for m, r in enumerate(runs) for f in r["latency"][kind]["failures"]],
        }
    reboot = {
        **summary([t for r in runs for t in r["reboot"]["trials_seconds"]]),
        "median_of_each_machine": [summary(r["reboot"]["trials_seconds"]).get("median") for r in runs],
        "failures": [[m, *f] for m, r in enumerate(runs) for f in r["reboot"]["failures"]],
    }
    return {"latency_ms": latency, "reboot_recovery_seconds": reboot}


class Client:
    """A temporary Amazon Linux instance that only the operator's networks reach, and only by SSH."""

    def __init__(self, region: str, vpc_id: str, subnet_id: str, networks: list[str], instance_type: str, folder: Path):
        self.region, self.folder, self.id, self.key = region, folder, "", folder / "key"
        name = f"{CLIENT_NAME}-{os.urandom(4).hex()}"
        self.group = d.ensure_group(region, vpc_id, name, {("tcp", 22, 22, n) for n in networks}, "Adamant measurements: SSH to the temporary client")
        try:
            tags = {"Name": CLIENT_NAME, "Project": d.policy.PROJECT_TAG, "ManagedBy": d.policy.MANAGED_BY}
            self.id = d.aws_json(
                ["ec2", "run-instances", "--image-id", CLIENT_IMAGE, "--instance-type", instance_type, "--count", "1", "--subnet-id", subnet_id,
                 "--security-group-ids", self.group, "--associate-public-ip-address", "--metadata-options", "HttpTokens=required,HttpEndpoint=enabled",
                 "--tag-specifications", d._tag_spec("instance", tags)], region
            )["Instances"][0]["InstanceId"]
            inst = d.wait_instance_running(region, self.id)
            self.ip, self.private_ip, self.image = inst["PublicIpAddress"], inst["PrivateIpAddress"], inst["ImageId"]
            d.safe_run.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(self.key)], timeout=60)
        except BaseException:
            self.remove()
            remove_group(region, self.group)
            raise

    def run(self, command: str, data: bytes = b"", timeout: float = 120.0) -> bytes:
        """One command by SSH. EC2 Instance Connect accepts the key for a minute, so it is sent before each command."""
        d.aws_json(["ec2-instance-connect", "send-ssh-public-key", "--instance-id", self.id, "--instance-os-user", "ec2-user",
                    "--ssh-public-key", f"file://{self.key}.pub"], self.region)
        r = d.safe_run.run(
            ["ssh", "-i", str(self.key), "-o", "IdentitiesOnly=yes", "-o", "BatchMode=yes", "-o", "ConnectTimeout=20", "-o", "ServerAliveInterval=15",
             "-o", "StrictHostKeyChecking=accept-new", "-o", f"UserKnownHostsFile={self.folder / 'known_hosts'}", f"ec2-user@{self.ip}", command],
            input=data, timeout=timeout, max_output=64 << 20)
        if r.returncode != 0:
            raise RuntimeError(f"{command.split()[0]} on the client ended with {r.returncode}: {r.stderr.decode(errors='replace').strip()[-600:]}")
        return r.stdout

    def prepare(self) -> None:
        deadline = time.monotonic() + 180
        while True:
            try:
                self.run("true")
                break
            except RuntimeError:
                if time.monotonic() > deadline:
                    raise
                time.sleep(5)
        pack = io.BytesIO()
        with tarfile.open(fileobj=pack, mode="w:gz") as tar:
            for path in (*sorted((ROOT / "tools").glob("*.py")), ROOT / "cloud/aws/measure_client.py"):
                tar.add(path, path.name)
        self.run("tar xz", pack.getvalue())
        self.run("python3 -c 'import measure_client'")

    def remove(self) -> None:
        if self.id:
            d.terminate(self.region, self.id)


def remove_group(region: str, group: str, timeout_sec: float = 420.0) -> bool:
    """AWS refuses to delete a group until the instances in it are gone."""
    deadline = time.monotonic() + timeout_sec
    while True:
        try:
            d.aws_json(["ec2", "delete-security-group", "--group-id", group], region)
            return True
        except RuntimeError as exc:
            if "DependencyViolation" not in str(exc) or time.monotonic() > deadline:
                print(f"[MEASURE] security group {group} REMAINS: {exc}", file=sys.stderr)
                return False
            time.sleep(10)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--region", type=d.policy.region, default="us-east-1")
    ap.add_argument("--ami-id", required=True)
    ap.add_argument("--efi-sha256", required=True, help="the image the AMI must be made of")
    ap.add_argument("--admin-cidr", action="append", required=True, metavar="CIDR", help="the network this machine reaches AWS from")
    ap.add_argument("--vpc-id", required=True)
    ap.add_argument("--subnet-id", required=True)
    ap.add_argument("--machines", type=int, default=3, help="Adamant instances, one after the other")
    ap.add_argument("--requests", type=int, default=500, help="of each kind, on each machine")
    ap.add_argument("--reboots", type=int, default=10, help="on each machine")
    ap.add_argument("--client-type", default="t4g.small")
    ap.add_argument("--out", type=Path, default=d.OUT / "measurements.json")
    a = ap.parse_args()

    networks = d.policy.admin_networks(a.admin_cidr)
    d.check_network(a.region, a.vpc_id, a.subnet_id)
    runs, groups, removed = [], [], []
    with tempfile.TemporaryDirectory() as tmp:
        client = Client(a.region, a.vpc_id, a.subnet_id, networks, a.client_type, Path(tmp))
        groups.append(client.group)
        try:
            client.prepare()
            # The group of the machines names the client's address, so no other run has it.
            admins = d.policy.admin_networks([*networks, f"{client.private_ip}/32"])
            groups.append(d.ensure_admin_group(a.region, a.vpc_id, admins))
            for n in range(a.machines):
                inst = d.launch_instance(a.region, admin_cidrs=admins, vpc_id=a.vpc_id, subnet_id=a.subnet_id, ami_id=a.ami_id, efi_sha256=a.efi_sha256,
                                         name=TARGET_NAME, token_out=Path(tmp) / f"owner{n}")
                try:
                    target = d.wait_instance_running(a.region, inst["instance_id"])["PrivateIpAddress"]
                    job = {"ip": target, "pin": inst["pin"], "token": Path(inst["owner_token_file"]).read_text().strip(), "requests": a.requests, "reboots": a.reboots}
                    print(f"[MEASURE] machine {n + 1} of {a.machines}: {a.requests} requests of each kind, {a.reboots} reboots", file=sys.stderr)
                    runs.append(json.loads(client.run("python3 measure_client.py", json.dumps(job).encode(), timeout=1800)))
                finally:
                    d.terminate(a.region, inst["instance_id"])
                    d.forget_address(inst["public_ip"])
        except BaseException as exc:
            print(f"[MEASURE] {type(exc).__name__}: {exc}\n[MEASURE] removing the instances and groups of this run", file=sys.stderr)
            raise
        finally:
            client.remove()
            removed = [remove_group(a.region, g) for g in groups]
    report = {
        "measured_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "platform": f"AWS EC2 Graviton t4g.nano, {a.region}",
        "ami_id": a.ami_id,
        "efi_sha256": a.efi_sha256,
        "client": {"instance_type": a.client_type, "image": client.image, "place": "the subnet of the machine, private addresses", **runs[0]["client"]},
        "method": "each request on a new TCP and TLS 1.3 connection, sequential, the kinds in rotation; a sample is [connect, handshake, reply] in milliseconds; "
                  "reboot time runs from the accepted power call to the first authenticated MCP status reply whose handshake counter has restarted, "
                  "with a new connection tried every 0.02 s",
        **summarize(runs),
        "machines": [{k: r[k] for k in ("machine_before", "machine_after", "latency", "reboot")} for r in runs],
    }
    a.out.parent.mkdir(parents=True, exist_ok=True)
    d._atomic_write_bytes(a.out, (json.dumps(report, separators=(",", ":")) + "\n").encode())
    print(json.dumps({k: report[k] for k in ("measured_at_utc", "client", "latency_ms", "reboot_recovery_seconds")}, indent=2))
    return 0 if all(removed) else 1


if __name__ == "__main__":
    sys.exit(main())
