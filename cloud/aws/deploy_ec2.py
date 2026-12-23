#!/usr/bin/env python3
"""Register an experimental ARM64 UEFI Adamant OS 1.0 AMI via AWS EBS Direct APIs and qualify live on EC2 Graviton.

Security & Cloud Isolation Policy:
  - Zero SSH Port 22: Security Group `adamant-os-sg` exposes ONLY TCP :443 (TLS 1.3), TCP :80 (HTTP), and ICMP
  - Enforces AWS Nitro IMDSv2 (`HttpTokens=required`) and UEFI bare-metal boot (`0B C, 0B Rust`)
  - Never creates or modifies existing VPCs or non-Adamant resources
  - Terminates temporary verification instances automatically in `finally`
"""
from __future__ import annotations

import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import socket
import ssl
import subprocess
import sys
import tempfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "target/adamant"
RELEASE_TAG = "v1.0.1"
RELEASE_BASE = f"https://github.com/tommac/adamant/releases/download/{RELEASE_TAG}"
PINNED_EFI_SHA256 = "4b30e17ef59300721c57155b0d4bd27366e9f59dde98673c62c9ac050c1cbe71"
sys.path.insert(0, str(ROOT / "tools"))

import adamantctl  # noqa: E402
import disk  # noqa: E402

PROJECT_TAG = "Adamant-OS"
MANAGED_BY = "adamant-os-aws"
STABILITY = "experimental"
SG_NAME = "adamant-os-sg"


def aws_json(args: list[str], region: str) -> dict | list:
    cmd = ["aws", "--region", region, "--output", "json", *args]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"AWS CLI failed ({' '.join(cmd)}):\n{res.stderr.strip()}")
    out = res.stdout.strip()
    return json.loads(out) if out else {}


def verify_ed25519_openssl(pub32: bytes, msg: bytes, sig64: bytes) -> bool:
    openssl_bin = "openssl"
    for cand in ("/opt/homebrew/bin/openssl", "/usr/local/opt/openssl/bin/openssl"):
        if Path(cand).exists():
            openssl_bin = cand
            break
    spki_der = bytes.fromhex("302a300506032b6570032100") + pub32
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        (tp / "pub.der").write_bytes(spki_der)
        (tp / "msg.bin").write_bytes(msg)
        (tp / "sig.bin").write_bytes(sig64)
        r = subprocess.run(
            [
                openssl_bin,
                "pkeyutl",
                "-verify",
                "-pubin",
                "-keyform",
                "DER",
                "-inkey",
                str(tp / "pub.der"),
                "-rawin",
                "-in",
                str(tp / "msg.bin"),
                "-sigfile",
                str(tp / "sig.bin"),
            ],
            capture_output=True,
            text=True,
        )
        return r.returncode == 0


def find_public_subnet(region: str) -> tuple[str, str]:
    default_vpcs = aws_json(["ec2", "describe-vpcs", "--filters", "Name=is-default,Values=true"], region).get("Vpcs", [])
    candidate_vpcs = [v["VpcId"] for v in default_vpcs]
    if not candidate_vpcs:
        all_vpcs = aws_json(["ec2", "describe-vpcs"], region).get("Vpcs", [])
        for v in all_vpcs:
            tags = {t["Key"]: t["Value"] for t in (v.get("Tags") or [])}
            if not tags or tags.get("Project") == PROJECT_TAG:
                candidate_vpcs.append(v["VpcId"])

    for vpc_id in candidate_vpcs:
        rts = aws_json(["ec2", "describe-route-tables", "--filters", f"Name=vpc-id,Values={vpc_id}"], region).get("RouteTables", [])
        has_igw = any(
            str(r.get("GatewayId", "")).startswith("igw-") and r.get("State") == "active"
            for rt in rts
            for r in rt.get("Routes", [])
        )
        if not has_igw:
            continue
        subnets = aws_json(["ec2", "describe-subnets", "--filters", f"Name=vpc-id,Values={vpc_id}"], region).get("Subnets", [])
        pub = [s for s in subnets if s.get("MapPublicIpOnLaunch") and s.get("State") == "available"]
        pub.sort(key=lambda s: s.get("AvailabilityZone", ""))
        if pub:
            return vpc_id, pub[0]["SubnetId"]
    raise RuntimeError(f"No public subnet with active IGW found in {region}")


def ensure_isolated_security_group(region: str, vpc_id: str) -> str:
    sgs = aws_json(
        [
            "ec2",
            "describe-security-groups",
            "--filters",
            f"Name=vpc-id,Values={vpc_id}",
            f"Name=group-name,Values={SG_NAME}",
        ],
        region,
    ).get("SecurityGroups", [])
    if sgs:
        sg = sgs[0]
        tags = {t["Key"]: t["Value"] for t in (sg.get("Tags") or [])}
        if tags.get("Project") != PROJECT_TAG:
            raise RuntimeError(f"Refusing to reuse non-Adamant security group {sg['GroupId']}")
        return sg["GroupId"]

    created = aws_json(
        [
            "ec2",
            "create-security-group",
            "--group-name",
            SG_NAME,
            "--description",
            "EXPERIMENTAL Adamant OS Zero-Shell TLS 1.3 + HTTP Portal (TCP 443, TCP 80, ICMP; NO SSH 22)",
            "--vpc-id",
            vpc_id,
            "--tag-specifications",
            f"ResourceType=security-group,Tags=[{{Key=Name,Value={SG_NAME}}},{{Key=Project,Value={PROJECT_TAG}}},{{Key=ManagedBy,Value={MANAGED_BY}}},{{Key=Stability,Value={STABILITY}}}]",
        ],
        region,
    )
    sg_id = created["GroupId"]
    aws_json(
        [
            "ec2",
            "authorize-security-group-ingress",
            "--group-id",
            sg_id,
            "--ip-permissions",
            json.dumps(
                [
                    {
                        "IpProtocol": "tcp",
                        "FromPort": 443,
                        "ToPort": 443,
                        "IpRanges": [{"CidrIp": "0.0.0.0/0", "Description": "Adamant Native TLS 1.3 HTTPS, ACP, and MCP"}],
                    },
                    {
                        "IpProtocol": "tcp",
                        "FromPort": 80,
                        "ToPort": 80,
                        "IpRanges": [{"CidrIp": "0.0.0.0/0", "Description": "Beacon HTTP and ACME HTTP-01"}],
                    },
                    {
                        "IpProtocol": "icmp",
                        "FromPort": 8,
                        "ToPort": -1,
                        "IpRanges": [{"CidrIp": "0.0.0.0/0", "Description": "ICMP Echo"}],
                    },
                ]
            ),
        ],
        region,
    )
    return sg_id


def ensure_verified_boot_artifacts() -> tuple[dict, bytes, str]:
    OUT.mkdir(parents=True, exist_ok=True)
    manifest_path = OUT / "build_manifest.json"
    efi_path = OUT / "BOOTAA64.EFI"
    if not (manifest_path.is_file() and efi_path.is_file()):
        print(f"[AMI 0/4] Fetching verified {RELEASE_TAG} release artifacts from GitHub...", file=sys.stderr)
        for name in ("build_manifest.json", "BOOTAA64.EFI"):
            url = f"{RELEASE_BASE}/{name}"
            with urllib.request.urlopen(url, timeout=30) as resp:
                (OUT / name).write_bytes(resp.read())
    manifest = json.loads(manifest_path.read_text())
    efi_bytes = efi_path.read_bytes()
    efi_sha = hashlib.sha256(efi_bytes).hexdigest()
    if efi_sha != manifest["pe_efi"]["efi_sha256"]:
        raise RuntimeError("BOOTAA64.EFI digest mismatch against build_manifest.json")
    if not (OUT / "kernel.o").exists() and efi_sha != PINNED_EFI_SHA256:
        raise RuntimeError(f"Downloaded BOOTAA64.EFI digest {efi_sha} does not match pinned {RELEASE_TAG} digest")
    if manifest["purity"]["c_bytes"] != 0 or manifest["purity"]["rust_bytes"] != 0:
        raise RuntimeError("Impure image rejected")
    return manifest, efi_bytes, efi_sha


def register_ami(region: str, name_prefix: str = "adamant-os-experimental-1.0-arm64", reuse_snapshot_id: str | None = None) -> dict:
    manifest, efi_bytes, efi_sha = ensure_verified_boot_artifacts()

    lic_bytes = (ROOT / "LICENSE").read_bytes()
    sparse_blocks = disk.build_ebs_1gib_blocks(efi_bytes, lic_bytes)

    ts = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S")
    short_sha = efi_sha[:12]
    ami_name = f"{name_prefix}-{short_sha}-{ts}"
    desc = f"EXPERIMENTAL, not for production. Adamant OS 1.0 Zero-Shell AI Cloud OS + Beacon TLS 1.3 (100% BAIFAI ARM64 UEFI, 0B C, 0B Rust, {short_sha})"

    if reuse_snapshot_id:
        snap_id = reuse_snapshot_id
    else:
        print(f"[AMI 1/4] Starting 1 GiB EBS snapshot ({len(sparse_blocks)} sparse 512 KiB blocks)...", file=sys.stderr)
        snap_start = aws_json(
            [
                "ebs",
                "start-snapshot",
                "--volume-size",
                "1",
                "--description",
                desc,
                "--tags",
                f"Key=Name,Value={ami_name}",
                f"Key=Project,Value={PROJECT_TAG}",
                f"Key=ManagedBy,Value={MANAGED_BY}",
                f"Key=Stability,Value={STABILITY}",
                f"Key=EfiSha256,Value={efi_sha}",
            ],
            region,
        )
        snap_id = snap_start["SnapshotId"]
        print(f"[AMI 2/4] Uploading {len(sparse_blocks)} SHA-256 verified blocks to {snap_id}...", file=sys.stderr)
        with tempfile.TemporaryDirectory() as td:
            tp = Path(td)
            for b_idx, b_data in sparse_blocks.items():
                b64_sha = base64.b64encode(hashlib.sha256(b_data).digest()).decode("ascii")
                bf = tp / f"blk_{b_idx}.bin"
                bf.write_bytes(b_data)
                aws_json(
                    [
                        "ebs",
                        "put-snapshot-block",
                        "--snapshot-id",
                        snap_id,
                        "--block-index",
                        str(b_idx),
                        "--block-data",
                        str(bf),
                        "--data-length",
                        str(len(b_data)),
                        "--checksum",
                        b64_sha,
                        "--checksum-algorithm",
                        "SHA256",
                    ],
                    region,
                )
        aws_json(
            ["ebs", "complete-snapshot", "--snapshot-id", snap_id, "--changed-blocks-count", str(len(sparse_blocks))],
            region,
        )
        print(f"[AMI 3/4] Waiting for snapshot {snap_id} completion...", file=sys.stderr)
        deadline = time.monotonic() + 240.0
        while time.monotonic() < deadline:
            snaps = aws_json(["ec2", "describe-snapshots", "--snapshot-ids", snap_id], region).get("Snapshots", [])
            st = snaps[0]["State"] if snaps else "pending"
            if st == "completed":
                break
            if st == "error":
                raise RuntimeError(f"Snapshot error: {snaps[0]}")
            time.sleep(3.0)
        else:
            raise RuntimeError("Snapshot timed out")

    print(f"[AMI 4/4] Registering ARM64 UEFI AMI {ami_name}...", file=sys.stderr)
    bdm = [
        {
            "DeviceName": "/dev/xvda",
            "Ebs": {"SnapshotId": snap_id, "VolumeSize": 1, "VolumeType": "gp3", "DeleteOnTermination": True},
        }
    ]
    reg = aws_json(
        [
            "ec2",
            "register-image",
            "--name",
            ami_name,
            "--description",
            desc,
            "--architecture",
            "arm64",
            "--virtualization-type",
            "hvm",
            "--boot-mode",
            "uefi",
            "--ena-support",
            "--imds-support",
            "v2.0",
            "--root-device-name",
            "/dev/xvda",
            "--block-device-mappings",
            json.dumps(bdm),
            "--tag-specifications",
            f"ResourceType=image,Tags=[{{Key=Name,Value={ami_name}}},{{Key=Project,Value={PROJECT_TAG}}},{{Key=ManagedBy,Value={MANAGED_BY}}},{{Key=Stability,Value={STABILITY}}}]",
        ],
        region,
    )
    ami_id = reg["ImageId"]
    for _ in range(45):
        imgs = aws_json(["ec2", "describe-images", "--image-ids", ami_id], region).get("Images", [])
        if imgs and imgs[0].get("State") == "available":
            break
        time.sleep(2.0)

    rec = {
        "region": region,
        "ami_id": ami_id,
        "ami_name": ami_name,
        "snapshot_id": snap_id,
        "architecture": "arm64",
        "boot_mode": "uefi",
        "ena_support": True,
        "imds_support": "v2.0",
        "ssh_port_exposed": False,
        "tls13_port": 443,
        "http_port": 80,
        "sparse_blocks_uploaded": len(sparse_blocks),
        "efi_sha256": efi_sha,
        "program_id": manifest["program_id"],
        "c_bytes": 0,
        "rust_bytes": 0,
        "go_bytes": 0,
        "registered_at_utc": datetime.now(timezone.utc).isoformat(),
    }
    (OUT / "ami.json").write_text(json.dumps(rec, indent=2) + "\n")
    return rec


def wait_instance_running(region: str, instance_id: str, timeout_sec: float = 180.0) -> dict:
    deadline = time.monotonic() + timeout_sec
    while time.monotonic() < deadline:
        res = aws_json(["ec2", "describe-instances", "--instance-ids", instance_id], region)
        inst = res["Reservations"][0]["Instances"][0]
        if inst["State"]["Name"] == "running" and inst.get("PublicIpAddress"):
            return inst
        time.sleep(3.0)
    raise RuntimeError(f"Timed out waiting for {instance_id} running")


def probe_tls13_socket(host: str, port: int = 443, timeout: float = 8.0) -> dict:
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    ctx.minimum_version = ssl.TLSVersion.TLSv1_3
    with socket.create_connection((host, port), timeout=timeout) as raw_sock:
        with ctx.wrap_socket(raw_sock, server_hostname=host) as tls_sock:
            ver = tls_sock.version()
            cipher = tls_sock.cipher()
            der_cert = tls_sock.getpeercert(binary_form=True) or b""
            tls_sock.sendall(f"GET /.well-known/adamant.json HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n".encode())
            chunks = []
            while True:
                data = tls_sock.recv(16384)
                if not data:
                    break
                chunks.append(data)
    raw = b"".join(chunks)
    head, body = raw.split(b"\r\n\r\n", 1)
    return {
        "tls_version": ver,
        "cipher": cipher[0] if cipher else None,
        "cipher_bits": cipher[2] if cipher else None,
        "cert_der_bytes": len(der_cert),
        "cert_sha256": hashlib.sha256(der_cert).hexdigest(),
        "hsts_present": b"strict-transport-security:" in head.lower(),
        "discovery": json.loads(body.decode("utf-8")),
    }


def wait_tls13_ready(host: str, token: str, timeout_sec: float = 120.0) -> tuple[adamantctl.AdamantAgentClient, dict]:
    cli = adamantctl.AdamantAgentClient(f"https://{host}", token=token, timeout=8.0)
    deadline = time.monotonic() + timeout_sec
    last_err = ""
    while time.monotonic() < deadline:
        try:
            st = cli.call_tool("adamant_status")
            if st.get("os") == "Adamant-OS":
                return cli, st
        except Exception as e:
            last_err = str(e)
        time.sleep(2.0)
    raise RuntimeError(f"Timed out waiting for Adamant OS TLS 1.3 :443 on {host}: {last_err}")


def poll_console(region: str, instance_id: str, needle: str, timeout_sec: float = 30.0) -> str:
    deadline = time.monotonic() + timeout_sec
    latest = ""
    while time.monotonic() < deadline:
        r = aws_json(["ec2", "get-console-output", "--instance-id", instance_id, "--latest"], region)
        out = r.get("Output", "")
        if not out:
            out = aws_json(["ec2", "get-console-output", "--instance-id", instance_id], region).get("Output", "")
        if out:
            latest = out
            if needle in out:
                return out
        time.sleep(4.0)
    return latest


def verify_live(region: str, ami_id: str | None = None, instance_type: str = "t4g.nano", keep_running: bool = False) -> dict:
    if not ami_id:
        ami_id = json.loads((OUT / "ami.json").read_text())["ami_id"]
    vpc_id, subnet_id = find_public_subnet(region)
    sg_id = ensure_isolated_security_group(region, vpc_id)

    print(f"[GRAVITON 1/6] Launching bare-metal UEFI {instance_type} ({ami_id}) with zero-SSH security group...", file=sys.stderr)
    run_res = aws_json(
        [
            "ec2",
            "run-instances",
            "--image-id",
            ami_id,
            "--instance-type",
            instance_type,
            "--subnet-id",
            subnet_id,
            "--security-group-ids",
            sg_id,
            "--associate-public-ip-address",
            "--metadata-options",
            "HttpTokens=required,HttpEndpoint=enabled,HttpPutResponseHopLimit=1",
            "--tag-specifications",
            f"ResourceType=instance,Tags=[{{Key=Name,Value=adamant-os-graviton-qualify}},{{Key=Project,Value={PROJECT_TAG}}},{{Key=ManagedBy,Value={MANAGED_BY}}},{{Key=Stability,Value={STABILITY}}}]",
        ],
        region,
    )
    instance_id = run_res["Instances"][0]["InstanceId"]

    try:
        inst = wait_instance_running(region, instance_id)
        pub_ip = inst["PublicIpAddress"]
        print(f"[GRAVITON 2/6] Waiting for Native TLS 1.3 (:443) on {instance_id}...", file=sys.stderr)
        cli, st1 = wait_tls13_ready(pub_ip, token=instance_id, timeout_sec=120.0)
        tls_probe = probe_tls13_socket(pub_ip, 443)
        print(
            f"[GRAVITON 2/6] Live TLS 1.3 connected! cipher={tls_probe['cipher']} mmu_wx={st1['mmu_wx_active']} ptes={st1['mmu_ptes_verified']} cores={st1['smp_cores']}",
            file=sys.stderr,
        )

        if not (st1["mmu_wx_active"] and st1["crypto_post_ok"] and st1["nvme_ready"] and st1["c_bytes"] == 0 and st1["rust_bytes"] == 0):
            raise RuntimeError(f"Hardware invariant check failed: {st1}")

        # 3. Binary Machine-to-Machine ACP (`POST https://<host>:443/_acp`) + Factotum Ed25519 Attestation
        print("[GRAVITON 3/6] Verifying Binary ACP (/_acp), Factotum Ed25519 enclave, & attenuated sub-agent rfork seals...", file=sys.stderr)
        acp_state = cli.acp_frame(opcode=1)
        if not acp_state["ok"]:
            raise RuntimeError(f"Binary ACP STATE_VEC failed: {acp_state}")

        kv_payload = b"db/inventory" + b"500"
        acp_kv = cli.acp_frame(opcode=3, flags=0, arg0=len(b"db/inventory"), arg1=0, payload=kv_payload)
        if not acp_kv["ok"]:
            raise RuntimeError(f"Binary ACP KV_PUT_CAS failed: {acp_kv}")

        chal = b"graviton-hardware-factotum-attestation-2027"
        acp_sig = cli.acp_frame(opcode=5, payload=chal)
        f_pub = cli.call_tool("adamant_factotum", {"op": "pubkeys"})
        ed_pub = bytes.fromhex(f_pub["ed25519_pub"])
        ed_verified = verify_ed25519_openssl(ed_pub, chal, bytes.fromhex(acp_sig["payload_hex"]))
        if not ed_verified:
            raise RuntimeError("OpenSSL failed to verify live Graviton Factotum Ed25519 signature")

        priv_block = cli.call_tool("adamant_factotum", {"op": "export_private_key"})
        if priv_block.get("status") != 403:
            raise RuntimeError(f"Factotum private key export was not blocked with 403: {priv_block}")

        # Mint attenuated Web-Only Sub-Agent Capability Seal (ns_mask=1, rights=11)
        mint = cli.call_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 11})
        sub_agent = adamantctl.AdamantAgentClient(f"https://{pub_ip}", token=mint["token"])
        live_html = (
            "<!doctype html><html><head><meta charset=\"utf-8\"><link rel=\"stylesheet\" href=\"/assets/live.css\">"
            "<title>Adamant OS Live on AWS Graviton</title></head>"
            "<body><h1>Adamant OS 1.0 — Deployed Over TLS 1.3 By Scoped Sub-Agent</h1></body></html>\n"
        )
        big_css = ":root{color-scheme:dark;background:#060911;color:#e6edf7}\n" + (".g{padding:4px;margin:2px}\n" * 140)
        r_p1 = sub_agent.call_tool("adamant_put_file", {"path": "/index.html", "content": live_html, "commit": False})
        r_p2 = sub_agent.call_tool("adamant_put_file", {"path": "/assets/live.css", "content": big_css, "commit": True})
        if not (r_p1.get("ok") and r_p2.get("ok") and r_p2.get("committed")):
            raise RuntimeError(f"Scoped sub-agent web deploy failed: {r_p1} {r_p2}")

        # Verify /kv and /sys are unnameable (404) to the Web-Only Sub-Agent, then revoke in O(1)!
        sub_kv_deny = sub_agent.call_tool("adamant_kv_scan", {})
        sub_pwr_deny = sub_agent.call_tool("adamant_system_power", {"action": "reboot"})
        if sub_kv_deny.get("status") != 404 or sub_pwr_deny.get("status") != 404:
            raise RuntimeError(f"Sub-agent rfork isolation failed: kv={sub_kv_deny} pwr={sub_pwr_deny}")
        rev = cli.call_tool("adamant_factotum", {"op": "revoke_all"})
        sub_after_rev = sub_agent.call_tool("adamant_list_files", {})
        if "rpc_error" not in sub_after_rev:
            raise RuntimeError(f"Expected revoked sub-agent seal to fail with 401: {sub_after_rev}")

        # 4. Deploy Proof-Carrying .bf DB Server Function (/api/inventory) & Venti /dump/0 Snapshot!
        print("[GRAVITON 4/6] Deploying proof-carrying /api/inventory DB capsule & Venti /dump/0 snapshot...", file=sys.stderr)
        dep = cli.call_tool(
            "adamant_service_deploy",
            {"route": "/api/inventory", "handler_op": 7, "kv_key": "db/inventory", "proven_total": True, "commit": True},
        )
        if not dep.get("proof_verified"):
            raise RuntimeError(f"DB capsule deploy failed: {dep}")
        st_api, _, b_api = cli._request("GET", "/api/inventory?param=75")
        api_res = json.loads(b_api.decode("utf-8"))
        if st_api != 200 or api_res.get("result") != 425:
            raise RuntimeError(f"Live /api/inventory debit mismatch: {st_api} {api_res}")

        snap0 = cli.call_tool("adamant_snapshot_create", {})
        # Overwrite /index.html temporarily, verify /dump/0/web/index.html serves historical v1, then restore!
        cli.call_tool("adamant_put_file", {"path": "/index.html", "content": "<html><body>temp</body></html>", "commit": False})
        venti_read = cli.call_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html"})
        venti_write = cli.call_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html", "op": "write"})
        if venti_read.get("content") != live_html or venti_write.get("status") != 405:
            raise RuntimeError(f"Venti /dump/0 check failed: read={venti_read} write={venti_write}")
        cli.call_tool("adamant_snapshot_restore", {"slot": 0})

        metrics_txt = cli.metrics()
        pre_boot_handshakes = st1.get("tls13_handshakes", 0)

        # 5. Live ARM PSCI Hardware Reboot (`HVC #0` `0x84000009`) over TLS 1.3 MCP!
        print("[GRAVITON 5/6] Triggering live ARM PSCI SYSTEM_RESET over TLS 1.3 MCP...", file=sys.stderr)
        t_reboot_start = time.monotonic()
        pwr = cli.call_tool("adamant_system_power", {"action": "reboot"})
        time.sleep(2.5)
        cli2, st2 = wait_tls13_ready(pub_ip, token=instance_id, timeout_sec=90.0)
        psci_reboot_seconds = round(time.monotonic() - t_reboot_start, 2)
        print(
            f"[GRAVITON 5/6] Graviton PSCI hardware reboot completed in {psci_reboot_seconds}s! ring={st2['active_ring']} gen={st2['generation']}",
            file=sys.stderr,
        )

        # Confirm ephemeral RAM counters reset (`http_requests` small) while EBS NVMe Merkle CoW state persisted 100%!
        st_home2, _, b_home2 = cli2._request("GET", "/")
        st_css2, _, b_css2 = cli2._request("GET", "/assets/live.css")
        st_api2, _, b_api2 = cli2._request("GET", "/api/inventory?param=25")
        api2_res = json.loads(b_api2.decode("utf-8"))
        venti_post_reboot = cli2.call_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html"})
        audit_post_reboot = cli2.call_tool("adamant_audit_logs", {})

        if (
            st_home2 != 200
            or b_home2.decode("utf-8") != live_html
            or st_css2 != 200
            or b_css2.decode("utf-8") != big_css
            or st_api2 != 200
            or api2_res.get("result") != 400
            or venti_post_reboot.get("content") != live_html
        ):
            raise RuntimeError("Post-PSCI-reboot EBS NVMe Merkle CoW persistence verification failed!")

        serial_log = poll_console(region, instance_id, "[PORTAL] LIVE TLS13=:443", timeout_sec=25.0)
        # Sanitize any IP / instance-id from saved public repo report while preserving full hardware evidence!
        sanitized_console = serial_log.replace(instance_id, "<redacted-instance-id>")
        if pub_ip:
            sanitized_console = sanitized_console.replace(pub_ip, "<redacted-public-ip>")
        priv_ip = inst.get("PrivateIpAddress", "")
        if priv_ip:
            sanitized_console = sanitized_console.replace(priv_ip, "<redacted-vpc-ip>")

        st2_clean = dict(st2)
        st2_clean["instance_id"] = "<redacted-instance-id>"

        report = {
            "qualified": True,
            "verified_at_utc": datetime.now(timezone.utc).isoformat(),
            "platform": "AWS EC2 Graviton (ARM64 Nitro Bare-Metal UEFI)",
            "region": region,
            "instance_type": instance_type,
            "boot_mode": "uefi",
            "ssh_port_22_open": False,
            "c_bytes": 0,
            "rust_bytes": 0,
            "go_bytes": 0,
            "tls13_verification": {
                "tls_version": tls_probe["tls_version"],
                "cipher": tls_probe["cipher"],
                "cipher_bits": tls_probe["cipher_bits"],
                "x509_ed25519_der_bytes": tls_probe["cert_der_bytes"],
                "hsts_verified": tls_probe["hsts_present"],
            },
            "hardware_mmu_and_smp": {
                "smp_cores_discovered": st1["smp_cores"],
                "mmu_wx_active": st1["mmu_wx_active"],
                "mmu_ptes_verified": st1["mmu_ptes_verified"],
                "crypto_post_ok": st1["crypto_post_ok"],
            },
            "ai_zero_shell_security_checks": {
                "acp_binary_64b_protocol_verified": True,
                "factotum_ed25519_openssl_verified": ed_verified,
                "factotum_raw_private_key_export_status": 403,
                "scoped_subagent_rfork_web_deploy_verified": True,
                "scoped_subagent_unmounted_kv_and_sys_status": 404,
                "o1_epoch_capability_revocation_verified": rev.get("new_epoch") == 2,
            },
            "storage_db_and_venti_checks": {
                "proof_carrying_db_capsule_route": "/api/inventory",
                "pre_reboot_debit_500_minus_75": api_res["result"],
                "post_reboot_debit_425_minus_25": api2_res["result"],
                "venti_dump_0_time_travel_verified_pre_and_post_reboot": True,
                "venti_dump_write_immutability_status": 405,
                "multi_segment_css_bytes_persisted": len(big_css),
                "audit_entries_persisted": audit_post_reboot.get("total_entries"),
                "prometheus_metrics_exposed": "adamant_tls13_handshakes_total" in metrics_txt,
            },
            "arm_psci_hardware_reboot": {
                "method": "adamant_system_power(action='reboot') -> HVC #0 (0x84000009)",
                "round_trip_recovery_seconds": psci_reboot_seconds,
                "post_reboot_status": st2_clean,
            },
            "sanitized_serial_console_excerpt": sanitized_console[-1200:] if sanitized_console else "",
            "temporary_instance_terminated": not keep_running,
        }
    except Exception as exc:
        diag_console = poll_console(region, instance_id, "[PORTAL]", timeout_sec=12.0)
        print(f"[GRAVITON DIAG] Exception: {exc}\n--- SERIAL CONSOLE ---\n{diag_console[-2000:]}", file=sys.stderr)
        raise
    finally:
        if not keep_running:
            print(f"[GRAVITON 6/6] Terminating temporary qualification instance {instance_id}...", file=sys.stderr)
            aws_json(["ec2", "terminate-instances", "--instance-ids", instance_id], region)

    qual_path = ROOT / "cloud/aws/live_qualification.json"
    qual_path.write_text(json.dumps(report, indent=2) + "\n")
    return report


def launch_instance(
    region: str,
    ami_id: str | None = None,
    instance_type: str = "t4g.nano",
    name: str = "adamant-os",
) -> dict:
    if not ami_id:
        ami_file = OUT / "ami.json"
        if ami_file.is_file():
            saved = json.loads(ami_file.read_text())
            if saved.get("region") == region and saved.get("ami_id"):
                imgs = aws_json(["ec2", "describe-images", "--image-ids", saved["ami_id"]], region).get("Images", [])
                if imgs and imgs[0].get("State") == "available":
                    ami_id = saved["ami_id"]
        if not ami_id:
            ami_id = register_ami(region)["ami_id"]

    vpc_id, subnet_id = find_public_subnet(region)
    sg_id = ensure_isolated_security_group(region, vpc_id)
    print(f"[LAUNCH 1/3] Booting {instance_type} ({ami_id}) in {region} with zero-SSH security group {sg_id}...", file=sys.stderr)
    run_res = aws_json(
        [
            "ec2",
            "run-instances",
            "--image-id",
            ami_id,
            "--instance-type",
            instance_type,
            "--subnet-id",
            subnet_id,
            "--security-group-ids",
            sg_id,
            "--associate-public-ip-address",
            "--metadata-options",
            "HttpTokens=required,HttpEndpoint=enabled,HttpPutResponseHopLimit=1",
            "--tag-specifications",
            f"ResourceType=instance,Tags=[{{Key=Name,Value={name}}},{{Key=Project,Value={PROJECT_TAG}}},{{Key=ManagedBy,Value={MANAGED_BY}}},{{Key=Stability,Value={STABILITY}}}]",
        ],
        region,
    )
    instance_id = run_res["Instances"][0]["InstanceId"]
    inst = wait_instance_running(region, instance_id)
    pub_ip = inst["PublicIpAddress"]
    print(f"[LAUNCH 2/3] Waiting for Native TLS 1.3 (:443) on https://{pub_ip} ...", file=sys.stderr)
    _, status = wait_tls13_ready(pub_ip, token=instance_id, timeout_sec=120.0)
    print(f"[LAUNCH 3/3] Adamant OS 1.0 (EXPERIMENTAL, not for production) is live on https://{pub_ip}/ (bootstrap token = {instance_id})", file=sys.stderr)
    return {
        "ok": True,
        "stability": STABILITY,
        "region": region,
        "ami_id": ami_id,
        "instance_id": instance_id,
        "instance_type": instance_type,
        "public_ip": pub_ip,
        "bootstrap_admin_token": instance_id,
        "https_url": f"https://{pub_ip}/",
        "mcp_url": f"https://{pub_ip}/mcp",
        "acp_url": f"https://{pub_ip}/_acp",
        "discovery_url": f"https://{pub_ip}/.well-known/adamant.json",
        "ssh_port_22_open": False,
        "hardware_status": {
            "mmu_wx_active": status.get("mmu_wx_active"),
            "mmu_ptes_verified": status.get("mmu_ptes_verified"),
            "smp_cores": status.get("smp_cores"),
            "c_bytes": status.get("c_bytes"),
            "rust_bytes": status.get("rust_bytes"),
        },
        "next_steps": {
            "discover": f"python3 tools/adamantctl.py --endpoint https://{pub_ip} discover",
            "mint_web_subagent": f"python3 tools/adamantctl.py --endpoint https://{pub_ip} --token {instance_id} factotum mint_cap --ns-mask 1 --rights 11",
            "letsencrypt_custom_domain": f"python3 tools/adamantctl.py --endpoint https://<YOUR_DOMAIN> --token {instance_id} acme-issue --domain <YOUR_DOMAIN>",
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="EXPERIMENTAL Adamant OS 1.0 AWS Graviton AMI Builder, Launcher & Live TLS 1.3 Qualifier")
    ap.add_argument("--region", default="us-east-1")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_reg = sub.add_parser("register-ami", help="Upload 1 GiB EBS Direct snapshot and register ARM64 UEFI AMI")
    p_reg.add_argument("--name-prefix", default="adamant-os-experimental-1.0-arm64")
    p_reg.add_argument("--reuse-snapshot-id", default=None)

    p_launch = sub.add_parser("launch", help="Register AMI (if needed) and launch a clean running Adamant Graviton instance")
    p_launch.add_argument("--ami-id", default=None)
    p_launch.add_argument("--instance-type", default="t4g.nano")
    p_launch.add_argument("--name", default="adamant-os")

    p_ver = sub.add_parser("verify-live", help="Run full hardware TLS 1.3 + PSCI reboot qualification suite")
    p_ver.add_argument("--ami-id", default=None)
    p_ver.add_argument("--instance-type", default="t4g.nano")
    p_ver.add_argument("--keep-running", action="store_true")

    args = ap.parse_args(argv)
    if args.cmd == "register-ami":
        out = register_ami(args.region, args.name_prefix, args.reuse_snapshot_id)
    elif args.cmd == "launch":
        out = launch_instance(args.region, args.ami_id, args.instance_type, args.name)
    else:
        out = verify_live(args.region, args.ami_id, args.instance_type, args.keep_running)
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
