#!/usr/bin/env python3
"""Register an experimental ARM64 UEFI Adamant OS AMI via AWS EBS Direct APIs, launch it, and qualify it on EC2 Graviton.

  deploy_ec2.py register-ami [--allow-local-build] [--reuse-snapshot-id snap-...]
  deploy_ec2.py launch       --admin-cidr 203.0.113.7/32 --vpc-id vpc-... --subnet-id subnet-... [--public-web]
  deploy_ec2.py verify-live  --admin-cidr ... --vpc-id ... --subnet-id ... [--allow-local-build]

What it holds to:
  - The image is the pinned release (the digest is in this file, never fetched), or with --allow-local-build an image that
    passes tools/release_gate.py. A development build is refused.
  - A snapshot or AMI is used only if its tags and its blocks are those of that image.
  - Only the networks given with --admin-cidr can connect. --public-web opens ports 80 and 443 to the world, after the
    machine has an owner. Port 22 does not exist.
  - The root credential is the one-time token on the serial console. The machine is claimed over TLS with the key the
    console names; the owner token goes to a file with mode 0600 and is never printed.
  - VPC and subnet are named by the operator. Nothing outside this project is changed.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import http.client
import json
from pathlib import Path
import re
import secrets
import shlex
import socket
import sys
import tempfile
import time
from typing import Callable
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "target/adamant"
# The release this checkout deploys. Both lines change together, in a reviewed commit.
RELEASE_TAG = "v1.2.0"
PINNED_EFI_SHA256 = "5d1cc0e9131f915c27d521b71a565e4ddb9c729ea1969b935cad00341f6b7257"
RELEASE_BASE = f"https://github.com/tommac/adamant/releases/download/{RELEASE_TAG}"
MAX_DOWNLOAD = 16 << 20
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "cloud/aws")]

import adamantctl  # noqa: E402
import artifacts  # noqa: E402
import disk  # noqa: E402
import policy  # noqa: E402
import release_gate  # noqa: E402
import safe_run  # noqa: E402

AWS_TIMEOUT = 120.0
BOOTSTRAP_LINE = b"[BOOTSTRAP] token="


def aws_json(args: list[str], region: str) -> dict | list:
    """One AWS CLI call. An error names the operation, not the arguments."""
    r = safe_run.run(["aws", "--region", region, "--output", "json", *args], timeout=AWS_TIMEOUT, max_output=32 << 20, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"aws {' '.join(args[:2])} failed: {policy.redact(r.stderr.strip())[:2000]}")
    out = r.stdout.strip()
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
        r = safe_run.run(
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
            timeout=60,
        )
        return r.returncode == 0


def check_network(region: str, vpc_id: str, subnet_id: str) -> None:
    policy.check_ids(vpc_id, subnet_id)
    subnets = aws_json(["ec2", "describe-subnets", "--subnet-ids", subnet_id], region).get("Subnets", [])
    tables = aws_json(["ec2", "describe-route-tables", "--filters", f"Name=vpc-id,Values={vpc_id}"], region).get("RouteTables", [])
    policy.check_subnet(subnets, tables, vpc_id=vpc_id, subnet_id=subnet_id)


def _tag_spec(kind: str, tags: dict[str, str]) -> str:
    return json.dumps([{"ResourceType": kind, "Tags": [{"Key": k, "Value": v} for k, v in tags.items()]}])


def ensure_group(region: str, vpc_id: str, name: str, rules: set[policy.Rule], description: str) -> str:
    """A security group with exactly these rules: an existing one after a check of every rule, or a new one."""

    def look() -> list[dict]:
        filters = [f"Name=vpc-id,Values={vpc_id}", f"Name=group-name,Values={name}"]
        return aws_json(["ec2", "describe-security-groups", "--filters", *filters], region).get("SecurityGroups", [])

    found = look()
    if not found:
        tags = {"Name": name, "Project": policy.PROJECT_TAG, "ManagedBy": policy.MANAGED_BY, "Stability": policy.STABILITY}
        group = aws_json(
            ["ec2", "create-security-group", "--group-name", name, "--description", description, "--vpc-id", vpc_id,
             "--tag-specifications", _tag_spec("security-group", tags)], region
        )["GroupId"]
        aws_json(["ec2", "authorize-security-group-ingress", "--group-id", group, "--ip-permissions", json.dumps(policy.ip_permissions(rules))], region)
        found = look()  # what AWS now holds, not what was sent
    policy.need(len(found) == 1, f"{len(found)} security groups are called {name} in {vpc_id}")
    return policy.check_group(found[0], name=name, vpc_id=vpc_id, rules=rules)


def ensure_admin_group(region: str, vpc_id: str, networks: list[str]) -> str:
    return ensure_group(region, vpc_id, policy.admin_group_name(networks), policy.admin_rules(networks), "EXPERIMENTAL Adamant OS: operator networks only (443, 80, ICMP echo)")


def _atomic_write_bytes(path: Path, data: bytes) -> None:
    artifacts.write_atomic(path, data)


def _parse_manifest(raw: bytes) -> dict:
    """The fields this tool reads, with their exact types. `false` is not the number 0."""
    try:
        manifest = json.loads(raw)
        ok = (
            isinstance(manifest, dict)
            and isinstance(manifest.get("program_id"), str)
            and re.fullmatch(r"[0-9a-f]{64}", manifest["pe_efi"]["efi_sha256"])
            and all(type(manifest["purity"][k]) is int for k in ("c_bytes", "rust_bytes"))
        )
    except (ValueError, KeyError, TypeError):
        ok = False
    if not ok:
        raise RuntimeError("Invalid build_manifest.json: a field is missing or of the wrong type")
    return manifest


def _check_artifacts(manifest_raw: bytes, efi: bytes, allow_local_build: bool) -> tuple[dict, str]:
    efi_sha = hashlib.sha256(efi).hexdigest()
    if efi_sha != PINNED_EFI_SHA256 and not allow_local_build:
        raise RuntimeError(
            f"BOOTAA64.EFI ({efi_sha}) is not the image pinned for {RELEASE_TAG} ({PINNED_EFI_SHA256}). For an image you built "
            "and verified here, pass --allow-local-build"
        )
    if efi[artifacts.MARK_AT : artifacts.MARK_AT + 20] == artifacts.MARK[artifacts.DEVELOPMENT]:
        raise RuntimeError("BOOTAA64.EFI is a development build (--skip-lean or --unpinned-tools) and is never deployed")
    manifest = _parse_manifest(manifest_raw)
    if efi_sha != manifest["pe_efi"]["efi_sha256"]:
        raise RuntimeError("BOOTAA64.EFI digest mismatch against build_manifest.json")
    if manifest["purity"]["c_bytes"] != 0 or manifest["purity"]["rust_bytes"] != 0:
        raise RuntimeError("Impure image rejected")
    return manifest, efi_sha


def _download(name: str) -> bytes:
    with urllib.request.urlopen(f"{RELEASE_BASE}/{name}", timeout=30) as resp:
        headers = getattr(resp, "headers", None)
        if headers is not None and not 0 < int(headers.get("Content-Length") or 0) <= MAX_DOWNLOAD:
            raise RuntimeError(f"{name}: the server gives no size or more than {MAX_DOWNLOAD} bytes")
        return resp.read()


def ensure_verified_boot_artifacts(*, allow_local_build: bool = False) -> tuple[dict, bytes, str]:
    """(manifest, EFI, digest) of the pinned release, found or downloaded, or of a local build if that is allowed.

    The pinned digest applies to files already in target/ as well, whatever else lies beside them. Nothing is written
    before everything downloaded has been checked, and each file is replaced as a whole.
    """
    OUT.mkdir(parents=True, exist_ok=True)
    manifest_path, efi_path = OUT / "build_manifest.json", OUT / "BOOTAA64.EFI"
    if (OUT / artifacts.EFI_NAME[artifacts.DEVELOPMENT]).exists():
        raise RuntimeError("target/adamant holds a development build, which is never deployed: run tools/build.py without --skip-lean and --unpinned-tools")
    if manifest_path.is_file() and efi_path.is_file():
        manifest_raw, efi = manifest_path.read_bytes(), efi_path.read_bytes()
        manifest, efi_sha = _check_artifacts(manifest_raw, efi, allow_local_build)
        return manifest, efi, efi_sha
    if allow_local_build:
        raise RuntimeError("--allow-local-build needs a finished build in target/adamant; refusing to download a release in its place")
    print(f"[AMI] Fetching {RELEASE_TAG} from GitHub; its digest is pinned here...", file=sys.stderr)
    manifest_raw, efi = _download("build_manifest.json"), _download("BOOTAA64.EFI")
    manifest, efi_sha = _check_artifacts(manifest_raw, efi, False)
    _atomic_write_bytes(manifest_path, manifest_raw)
    _atomic_write_bytes(efi_path, efi)
    return manifest, efi, efi_sha


def verify_snapshot(region: str, snapshot_id: str, blocks: dict[int, bytes]) -> None:
    """Read the snapshot back. It must hold exactly these blocks: tags can be set by anyone who may tag."""
    listed: dict[int, str] = {}
    token = None
    deadline = time.monotonic() + 300.0
    for _ in range(64):
        while True:  # EBS direct finds a snapshot only about a minute after EC2 calls it completed
            try:
                page = aws_json(["ebs", "list-snapshot-blocks", "--snapshot-id", snapshot_id, "--no-paginate", *(["--next-token", token] if token else [])], region)
                break
            except RuntimeError as exc:
                if "SNAPSHOT_NOT_FOUND" not in str(exc) or time.monotonic() > deadline:
                    raise
                time.sleep(5.0)
        policy.need(page.get("BlockSize", disk.EBS_BLOCK_BYTES) == disk.EBS_BLOCK_BYTES, f"{snapshot_id} has another block size")
        for b in page.get("Blocks", []):
            listed[b["BlockIndex"]] = b["BlockToken"]
        token = page.get("NextToken")
        if not token:
            break
    policy.need(not token and set(listed) == set(blocks), f"{snapshot_id} holds other blocks than this image: {sorted(set(listed) ^ set(blocks))[:8]}")
    with tempfile.TemporaryDirectory() as tmp:
        for index, want in sorted(blocks.items()):
            path = Path(tmp) / "block"
            path.unlink(missing_ok=True)
            aws_json(["ebs", "get-snapshot-block", "--snapshot-id", snapshot_id, "--block-index", str(index), "--block-token", listed[index], str(path)], region)
            policy.need(path.is_file() and path.read_bytes() == want, f"block {index} of {snapshot_id} is not the one of this image")


def _snapshot(region: str, snapshot_id: str) -> dict:
    found = aws_json(["ec2", "describe-snapshots", "--owner-ids", "self", "--snapshot-ids", snapshot_id], region).get("Snapshots", [])
    policy.need(len(found) == 1 and found[0].get("SnapshotId") == snapshot_id, f"snapshot {snapshot_id} is not one of this account")
    return found[0]


def _upload_snapshot(region: str, blocks: dict[int, bytes], tags: dict[str, str], description: str) -> str:
    print(f"[AMI 1/4] Starting 1 GiB EBS snapshot ({len(blocks)} sparse 512 KiB blocks)...", file=sys.stderr)
    snap_id = aws_json(
        ["ebs", "start-snapshot", "--volume-size", "1", "--description", description, "--tags", *(f"Key={k},Value={v}" for k, v in tags.items())], region
    )["SnapshotId"]
    print(f"[AMI 2/4] Uploading {len(blocks)} blocks to {snap_id}...", file=sys.stderr)
    with tempfile.TemporaryDirectory() as tmp:
        for index, data in blocks.items():
            path = Path(tmp) / f"blk_{index}.bin"
            path.write_bytes(data)
            aws_json(
                ["ebs", "put-snapshot-block", "--snapshot-id", snap_id, "--block-index", str(index), "--block-data", str(path),
                 "--data-length", str(len(data)), "--checksum", policy.block_checksum(data), "--checksum-algorithm", "SHA256"], region
            )
            path.unlink()
    aws_json(["ebs", "complete-snapshot", "--snapshot-id", snap_id, "--changed-blocks-count", str(len(blocks))], region)
    print(f"[AMI 3/4] Waiting for snapshot {snap_id}...", file=sys.stderr)
    deadline = time.monotonic() + 240.0
    while (state := _snapshot(region, snap_id).get("State")) != "completed":
        if state == "error" or time.monotonic() > deadline:
            raise RuntimeError(f"snapshot {snap_id} did not complete ({state})")
        time.sleep(3.0)
    return snap_id


def register_ami(
    region: str, name_prefix: str = "adamant-os-experimental-1.2-arm64", reuse_snapshot_id: str | None = None, *, allow_local_build: bool = False
) -> dict:
    """Snapshot and AMI of the verified image, bound to its digest by tags and by reading the blocks back."""
    manifest, efi_bytes, efi_sha = ensure_verified_boot_artifacts(allow_local_build=allow_local_build)
    local = efi_sha != PINNED_EFI_SHA256
    # A local image carries its own evidence. The gate recomputes it and runs both suites itself.
    release_gate.require_verified_build(OUT, local_build=local, rerun=local)
    if BOOTSTRAP_LINE not in efi_bytes:
        raise RuntimeError(
            "this image never prints a [BOOTSTRAP] line, so nobody could claim it safely (v1.0.1 and earlier take the instance id as "
            "root token). Build this checkout and pass --allow-local-build"
        )

    blocks = disk.build_ebs_1gib_blocks(efi_bytes, (ROOT / "LICENSE").read_bytes())
    content = policy.content_sha256(blocks)
    ami_name = f"{name_prefix}-{efi_sha[:12]}-{datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')}"
    desc = f"EXPERIMENTAL, not for production. Adamant OS 1.2 for ARM64 UEFI, no shell and no SSH (EFI {efi_sha[:12]})"
    tags = policy.lineage_tags(ami_name, efi_sha, content)
    snap_id = reuse_snapshot_id or _upload_snapshot(region, blocks, tags, desc)
    policy.check_snapshot(_snapshot(region, snap_id), efi_sha256=efi_sha, content=content)
    verify_snapshot(region, snap_id, blocks)

    print(f"[AMI 4/4] Registering ARM64 UEFI AMI {ami_name}...", file=sys.stderr)
    bdm = [{"DeviceName": "/dev/xvda", "Ebs": {"SnapshotId": snap_id, "VolumeSize": 1, "VolumeType": "gp3", "DeleteOnTermination": True}}]
    ami_id = aws_json(
        ["ec2", "register-image", "--name", ami_name, "--description", desc, "--architecture", "arm64", "--virtualization-type", "hvm",
         "--boot-mode", "uefi", "--ena-support", "--imds-support", "v2.0", "--root-device-name", "/dev/xvda",
         "--block-device-mappings", json.dumps(bdm), "--tag-specifications", _tag_spec("image", tags)], region
    )["ImageId"]
    for _ in range(45):
        images = aws_json(["ec2", "describe-images", "--image-ids", ami_id], region).get("Images", [])
        if images and images[0].get("State") == "available":
            break
        time.sleep(2.0)
    require_lineage(region, ami_id, efi_sha)

    rec = {
        "region": region,
        "ami_id": ami_id,
        "ami_name": ami_name,
        "snapshot_id": snap_id,
        "snapshot_blocks": len(blocks),
        "snapshot_content_sha256": content,
        "efi_sha256": efi_sha,
        "image": "local build, passed tools/release_gate.py" if local else f"release {RELEASE_TAG}, pinned digest",
        "program_id": manifest["program_id"] if local else None,  # a downloaded manifest is not pinned
        "registered_at_utc": datetime.now(timezone.utc).isoformat(),
    }
    _atomic_write_bytes(OUT / "ami.json", (json.dumps(rec, indent=2) + "\n").encode())
    return rec


def require_lineage(region: str, ami_id: str, efi_sha256: str) -> dict:
    """The AMI's description, if the AMI and its snapshot are ours and made from this EFI."""
    policy.need(re.fullmatch(r"ami-[0-9a-f]{8,17}", ami_id or ""), f"{ami_id!r} is not an AMI id")
    policy.need(re.fullmatch(r"[0-9a-f]{64}", efi_sha256 or ""), "the EFI digest must be 64 lower-case hex digits")
    images = aws_json(["ec2", "describe-images", "--owners", "self", "--image-ids", ami_id], region).get("Images", [])
    policy.need(len(images) == 1 and images[0].get("ImageId") == ami_id, f"image {ami_id} is not one of this account in {region}")
    disks = images[0].get("BlockDeviceMappings") or [{}]
    snapshot = _snapshot(region, str((disks[0].get("Ebs") or {}).get("SnapshotId")))
    policy.check_image(images[0], snapshot, efi_sha256=efi_sha256)
    return images[0]


def current_efi(allow_local_build: bool) -> str:
    """Digest of the image `register-ami` would register now: the pinned one, or the local build in target/."""
    path = OUT / "BOOTAA64.EFI"
    return hashlib.sha256(path.read_bytes()).hexdigest() if allow_local_build and path.is_file() else PINNED_EFI_SHA256


def choose_ami(region: str, ami_id: str | None, efi_sha256: str | None, current: str | None = None) -> tuple[str, str] | None:
    """(AMI, EFI digest) to start: the one named, or the one this checkout registered. The digest is always checked.

    With `current`, an AMI on record that was made from another image does not count: the checkout has moved on since.
    """
    path = OUT / "ami.json"
    saved = json.loads(path.read_text()) if path.is_file() else {}
    if ami_id is None:
        if saved.get("region") != region or not saved.get("ami_id"):
            return None
        if current and saved.get("efi_sha256") != current:
            print(f"[AMI] {saved['ami_id']} in {path} was made from another image ({str(saved.get('efi_sha256'))[:12]}) and is not used.", file=sys.stderr)
            return None
        ami_id = saved["ami_id"]
    if efi_sha256 is None:
        policy.need(saved.get("ami_id") == ami_id, f"--efi-sha256 is required for {ami_id}: this checkout did not register it")
        efi_sha256 = saved.get("efi_sha256")
    require_lineage(region, ami_id, efi_sha256)
    return ami_id, efi_sha256


def wait_instance_running(region: str, instance_id: str, timeout_sec: float = 180.0) -> dict:
    deadline = time.monotonic() + timeout_sec
    while time.monotonic() < deadline:
        try:
            res = aws_json(["ec2", "describe-instances", "--instance-ids", instance_id], region)
        except RuntimeError as exc:  # EC2 can take seconds to know an instance it has just started
            if "InvalidInstanceID.NotFound" not in str(exc):
                raise
            time.sleep(3.0)
            continue
        inst = res["Reservations"][0]["Instances"][0]
        if inst["State"]["Name"] == "running" and inst.get("PublicIpAddress"):
            return inst
        time.sleep(3.0)
    raise RuntimeError(f"Timed out waiting for {instance_id} running")


def start_instance(region: str, ami_id: str, *, instance_type: str, name: str, subnet_id: str, group: str) -> str:
    """Start one instance that only the operator's networks can reach. IMDSv2 is required."""
    tags = {"Name": name, "Project": policy.PROJECT_TAG, "ManagedBy": policy.MANAGED_BY, "Stability": policy.STABILITY}
    run = aws_json(
        ["ec2", "run-instances", "--image-id", ami_id, "--instance-type", instance_type, "--count", "1", "--subnet-id", subnet_id,
         "--security-group-ids", group, "--associate-public-ip-address",
         "--metadata-options", "HttpTokens=required,HttpEndpoint=enabled,HttpPutResponseHopLimit=1",
         "--tag-specifications", _tag_spec("instance", tags)], region
    )
    return run["Instances"][0]["InstanceId"]


def terminate(region: str, instance_id: str) -> None:
    aws_json(["ec2", "terminate-instances", "--instance-ids", instance_id], region)


def forget_address(ip: str) -> None:
    """AWS gives the address of a terminated machine to somebody else, so its pin must not stay."""
    if ip:
        adamantctl.PinStore().set(f"{ip}:443", None)


def wait_for_bootstrap(region: str, instance_id: str, timeout_sec: float = 600.0) -> str:
    """The serial console, once it shows the line that names the machine's key and its one-time token."""
    deadline = time.monotonic() + timeout_sec
    while True:
        for latest in (["--latest"], []):
            text = aws_json(["ec2", "get-console-output", "--instance-id", instance_id, *latest], region).get("Output") or ""
            try:
                adamantctl.parse_bootstrap(text)
                return text
            except adamantctl.AdamantSecurityError as exc:
                last = str(exc)
        if time.monotonic() > deadline:
            raise RuntimeError(f"{instance_id} did not offer itself to be claimed: {last}")
        time.sleep(5.0)


def claim_instance(region: str, instance_id: str, ip: str, *, token_out: Path | None = None) -> tuple[adamantctl.AdamantAgentClient, dict]:
    """Make this operator the owner, over TLS with the key the console names. Returns (owner client, report without secrets).

    The console comes through the AWS API, so whoever answers on the address cannot forge the line. The one-time token is
    dead afterwards; the console, which anyone with ec2:GetConsoleOutput can read, then holds nothing of use.
    """
    console = wait_for_bootstrap(region, instance_id)
    deadline = time.monotonic() + 120.0
    while True:  # the console can be ahead of the network
        try:
            socket.create_connection((ip, 443), timeout=5).close()
            break
        except OSError:
            if time.monotonic() > deadline:
                raise RuntimeError(f"{instance_id} does not answer on port 443 from here: is this machine inside --admin-cidr?") from None
            time.sleep(2.0)
    report, owner = adamantctl.claim(f"https://{ip}", console, store=adamantctl.PinStore(), token_out=token_out)
    return adamantctl.AdamantAgentClient(f"https://{ip}", token=owner, timeout=8.0, pin=report["pin"]), report


def wait_ready(cli: adamantctl.AdamantAgentClient, timeout_sec: float = 120.0, *, handshakes_below: int | None = None) -> dict:
    """The status the machine gives its owner. A wrong key ends the wait at once: no retry makes it right.

    The handshake counter starts at zero with every boot. With `handshakes_below` an answer from before the reset does not count.
    """
    deadline, last = time.monotonic() + timeout_sec, ""
    while time.monotonic() < deadline:
        try:
            status = cli.call_tool("adamant_status", {"full": True})
            if status.get("os") != "Adamant-OS":
                last = "it is not Adamant OS, or does not know this owner"
            elif handshakes_below is None or status.get("tls13_handshakes", handshakes_below) < handshakes_below:
                return status
            else:
                last = "it has not restarted"
        except adamantctl.AdamantSecurityError:
            raise
        except (OSError, ValueError, http.client.HTTPException) as exc:
            last = type(exc).__name__
        time.sleep(2.0)
    raise RuntimeError(f"timed out waiting for {cli.host}: {last}")


def port_state(host: str, port: int, timeout: float = 5.0) -> str:
    try:
        socket.create_connection((host, port), timeout=timeout).close()
        return "open"
    except ConnectionRefusedError:
        return "refused"
    except OSError:
        return "no answer"


class Checks:
    """What was tried, what came back, and whether that is what it should be. Nothing is entered that was not observed."""

    def __init__(self) -> None:
        self.results: dict[str, dict] = {}

    def add(self, name: str, ok: object, observed: object) -> bool:
        policy.need(name not in self.results, f"check {name} was made twice")
        self.results[name] = {"passed": bool(ok), "observed": observed}
        return bool(ok)

    def failed(self) -> list[str]:
        return [n for n, r in self.results.items() if not r["passed"]]


ATTEST_DOMAIN = b"ADAMANT-ATTEST-v1"
QUALIFY_PAGE = (
    '<!doctype html><html><head><meta charset="utf-8"><link rel="stylesheet" href="/assets/live.css">'
    "<title>Adamant OS qualification</title></head><body><h1>Written by a web-only agent</h1></body></html>\n"
)
QUALIFY_CSS = ":root{color-scheme:dark;background:#060911;color:#e6edf7}\n" + ".g{padding:4px;margin:2px}\n" * 140


def attestation_ok(public_key: bytes, challenge: bytes, reply: dict) -> bool:
    """An attestation signs a labelled message, never the caller's bytes as they are."""
    if reply.get("domain") != ATTEST_DOMAIN.decode() or not isinstance(reply.get("signature"), str):
        return False
    message = ATTEST_DOMAIN + b"\0" + len(challenge).to_bytes(4, "little") + challenge
    return verify_ed25519_openssl(public_key, message, bytes.fromhex(reply["signature"]))


def _status_of(reply: dict) -> int | None:
    """The refusal code of a tool call, or None if it was not refused."""
    if "rpc_error" in reply:
        return 401
    return reply.get("status") if reply.get("_is_error") or reply.get("ok") is False else None


def qualify_before_reboot(cli: adamantctl.AdamantAgentClient, agent: Callable[[str], adamantctl.AdamantAgentClient], checks: Checks) -> None:
    tls, status = cli.tls_info(), cli.call_tool("adamant_status", {"full": True})
    checks.add("tls_1_3_with_the_key_from_the_console", tls["tls_version"] == "TLSv1.3" and tls["spki_sha256"] == cli.pin_sha256,
               {"tls_version": tls["tls_version"], "spki_sha256": tls["spki_sha256"]})
    checks.add("status_reports_mmu_crypto_and_nvme", all(status.get(k) is True for k in ("mmu_wx_active", "crypto_post_ok", "nvme_ready")),
               {k: status.get(k) for k in ("mmu_wx_active", "mmu_ptes_verified", "crypto_post_ok", "nvme_ready", "smp_cores", "auth_mode")})
    code, headers, _ = cli._request("GET", "/")
    checks.add("hsts_on_https", code == 200 and "max-age=" in headers.get("strict-transport-security", ""), headers.get("strict-transport-security"))
    checks.add("no_control_without_a_credential", (c := _status_of(agent("").call_tool("adamant_list_files", {}))) is not None, c)
    checks.add("acp_state", (r := cli.acp_frame(opcode=1))["ok"], r.get("status"))
    checks.add("acp_kv_put", (r := cli.acp_frame(opcode=3, arg0=len(b"db/inventory"), payload=b"db/inventory500"))["ok"], r.get("status"))
    # The seal below covers /web only, and it may not commit while something outside /web is staged.
    checks.add("owner_commit", (r := cli.call_tool("adamant_commit", {})).get("durable") is True, _status_of(r))

    challenge = b"graviton-qualification " + secrets.token_hex(16).encode()
    keys = cli.call_tool("adamant_factotum", {"op": "pubkeys"})
    signed = cli.call_tool("adamant_factotum", {"op": "sign", "challenge": challenge.decode()})
    checks.add("attestation_signature_verified_by_openssl", attestation_ok(bytes.fromhex(keys.get("ed25519_pub", "")), challenge, signed), signed.get("domain"))
    checks.add("private_key_export_refused", (c := _status_of(cli.call_tool("adamant_factotum", {"op": "export_private_key"}))) in (400, 403), c)

    # A seal for the web files only: it writes them, sees nothing else, and ends when the owner says so.
    web = agent(cli.call_tool("adamant_factotum", {"op": "mint_cap", "ns_mask": 1, "rights": 11})["token"])
    wrote = [web.call_tool("adamant_put_file", {"path": "/index.html", "content": QUALIFY_PAGE, "commit": False}),
             web.call_tool("adamant_put_file", {"path": "/assets/live.css", "content": QUALIFY_CSS, "commit": True})]
    checks.add("web_seal_deploys_files", all(r.get("ok") is True for r in wrote) and wrote[1].get("committed") is True, [r.get("ok") for r in wrote])
    denied = [_status_of(web.call_tool("adamant_kv_scan", {})), _status_of(web.call_tool("adamant_system_power", {"action": "reboot"}))]
    checks.add("web_seal_sees_no_kv_and_no_sys", all(c in (403, 404) for c in denied), denied)
    revoked = cli.call_tool("adamant_factotum", {"op": "revoke_all"})
    checks.add("revoked_seal_refused", revoked.get("ok") is True and (c := _status_of(web.call_tool("adamant_list_files", {}))) is not None, c if revoked.get("ok") else revoked)

    deployed = adamantctl.deploy_service(cli, "/api/inventory", 7, kv_key="db/inventory", kv_read=True, kv_write=True, commit=True)
    checks.add("service_deployed_by_code_digest", deployed.get("ok") is True, _status_of(deployed))
    checks.add("service_debits_500_by_75", (n := _result(cli, "/api/inventory?param=75")) == 425, n)

    snap = cli.call_tool("adamant_snapshot_create", {})
    cli.call_tool("adamant_put_file", {"path": "/index.html", "content": "<html><body>temp</body></html>", "commit": False})
    old = cli.call_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html"})
    checks.add("snapshot_keeps_the_old_page", snap.get("ok") is True and old.get("content") == QUALIFY_PAGE, snap.get("ok"))
    checks.add("snapshot_is_read_only", (c := _status_of(cli.call_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html", "op": "write"}))) in (403, 405), c)
    checks.add("snapshot_restored", (r := cli.call_tool("adamant_snapshot_restore", {"slot": 0})).get("durable") is True and _status_of(r) is None, _status_of(r))
    # The draft written above is still one. The reboot below commits, and would publish it.
    checks.add("draft_dropped", (r := cli.call_tool("adamant_rollback", {})).get("dropped") == 1, r.get("dropped"))
    page = cli._request("GET", "/")
    checks.add("restored_page_is_served", page[0] == 200 and page[2].decode() == QUALIFY_PAGE, page[0])
    checks.add("metrics_exposed", (n := cli.metrics().count("adamant_tls13_handshakes_total")) > 0, n)


def _result(cli: adamantctl.AdamantAgentClient, path: str) -> object:
    code, _, body = cli._request("GET", path)
    return json.loads(body).get("result") if code == 200 else f"HTTP {code}"


def qualify_after_reboot(cli: adamantctl.AdamantAgentClient, checks: Checks) -> None:
    """`cli` still holds the pin and the owner token from before, so an answer shows that key and owner survived."""
    page, css = cli._request("GET", "/"), cli._request("GET", "/assets/live.css")
    checks.add("files_survive_reboot", page[0] == css[0] == 200 and page[2].decode() == QUALIFY_PAGE and css[2].decode() == QUALIFY_CSS, [page[0], css[0]])
    checks.add("kv_and_service_survive_reboot", (n := _result(cli, "/api/inventory?param=25")) == 400, n)
    old = cli.call_tool("adamant_ns_walk", {"path": "/dump/0/web/index.html"})
    checks.add("snapshot_survives_reboot", old.get("content") == QUALIFY_PAGE, _status_of(old))
    entries = cli.call_tool("adamant_audit_logs", {}).get("total_entries")
    checks.add("audit_log_survives_reboot", type(entries) is int and entries > 1, entries)


def verify_live(
    region: str, *, admin_cidrs: list[str], vpc_id: str, subnet_id: str, ami_id: str | None = None, efi_sha256: str | None = None,
    instance_type: str = "t4g.nano", keep_running: bool = False, allow_local_build: bool = False,
) -> dict:
    """Start a temporary instance, claim it, check it over the pinned connection, reboot it, check again, terminate it."""
    networks = policy.admin_networks(admin_cidrs)
    check_network(region, vpc_id, subnet_id)
    chosen = choose_ami(region, ami_id, efi_sha256, current_efi(allow_local_build))
    policy.need(chosen, "no AMI of the current image registered by this checkout in this region: run register-ami, or give --ami-id and --efi-sha256")
    ami_id, efi_sha256 = chosen
    group = ensure_admin_group(region, vpc_id, networks)
    print(f"[QUALIFY 1/5] Starting {instance_type} from {ami_id}...", file=sys.stderr)
    instance_id = start_instance(region, ami_id, instance_type=instance_type, name="adamant-os-graviton-qualify", subnet_id=subnet_id, group=group)
    checks, terminated, ip = Checks(), False, ""
    try:
        with tempfile.TemporaryDirectory() as tmp:
            inst = wait_instance_running(region, instance_id)
            policy.check_instance(inst, ami_id=ami_id, groups=[group])
            ip = inst["PublicIpAddress"]
            print(f"[QUALIFY 2/5] Claiming {instance_id}...", file=sys.stderr)
            # The token of a machine that is about to be terminated needs no place in the operator's configuration.
            cli, claimed = claim_instance(region, instance_id, ip, token_out=None if keep_running else Path(tmp) / "owner")

            def agent(token: str) -> adamantctl.AdamantAgentClient:
                return adamantctl.AdamantAgentClient(cli.base, token=token, timeout=8.0, pin=claimed["pin"])

            print("[QUALIFY 3/5] Checking protocols, seals, services and snapshots...", file=sys.stderr)
            ports = {str(p): port_state(ip, p) for p in (22, 80, 443)}
            checks.add("no_ssh_port", ports["22"] != "open" and ports["443"] == "open", ports)
            qualify_before_reboot(cli, agent, checks)
            print("[QUALIFY 4/5] Rebooting through PSCI...", file=sys.stderr)
            before = cli.call_tool("adamant_status", {"full": True}).get("tls13_handshakes", 0)
            started = time.monotonic()
            power = cli.call_tool("adamant_system_power", {"action": "reboot"})
            time.sleep(2.5)
            after = wait_ready(cli, 90.0, handshakes_below=before)
            seconds = round(time.monotonic() - started, 2)
            checks.add("reboot_with_the_same_key_and_owner", power.get("ok") is True,
                       {"seconds": seconds, "handshakes_before": before, "handshakes_after": after.get("tls13_handshakes")})
            qualify_after_reboot(cli, checks)
            console = aws_json(["ec2", "get-console-output", "--instance-id", instance_id, "--latest"], region).get("Output") or ""
            private = (instance_id, ip, inst.get("PrivateIpAddress", ""))
            report = {
                "schema": 2,
                "qualified": not checks.failed(),
                "failed": checks.failed(),
                "verified_at_utc": datetime.now(timezone.utc).isoformat(),
                "platform": "AWS EC2 Graviton, ARM64 UEFI",
                "region": region,
                "instance_type": instance_type,
                "efi_sha256": efi_sha256,
                "checks": checks.results,
                "reboot_recovery_seconds": seconds,
                "status_after_reboot": {k: v for k, v in after.items() if k not in ("instance_id", "_is_error")},
                "console_excerpt": policy.redact(console, *private)[-1200:],
            }
    finally:
        if not keep_running:
            print(f"[QUALIFY 5/5] Terminating {instance_id}...", file=sys.stderr)
            terminate(region, instance_id)
            terminated = True
            forget_address(ip)
    report["temporary_instance_terminated"] = terminated
    out = OUT / "live_qualification.json"  # cloud/aws/ holds the records the paper cites; replacing one is a commit
    _atomic_write_bytes(out, (json.dumps(report, indent=2) + "\n").encode())
    if checks.failed():
        raise RuntimeError(f"not qualified; failed: {', '.join(checks.failed())}. The report is in {out}")
    return {**report, "instance_id": instance_id, "pin": claimed["pin"], "owner_token_file": claimed["owner_token_file"]} if keep_running else report


def launch_instance(
    region: str, *, admin_cidrs: list[str], vpc_id: str, subnet_id: str, ami_id: str | None = None, efi_sha256: str | None = None,
    instance_type: str = "t4g.nano", name: str = "adamant-os", public_web: bool = False, allow_local_build: bool = False, token_out: Path | None = None,
) -> dict:
    """Start an instance and make this operator its owner. Only then, and only with `public_web`, can the world reach it."""
    networks = policy.admin_networks(admin_cidrs)
    check_network(region, vpc_id, subnet_id)
    chosen = choose_ami(region, ami_id, efi_sha256, current_efi(allow_local_build))
    if chosen is None:
        made = register_ami(region, allow_local_build=allow_local_build)
        chosen = made["ami_id"], made["efi_sha256"]
    ami_id, efi_sha256 = chosen
    groups = [ensure_admin_group(region, vpc_id, networks)]
    print(f"[LAUNCH 1/3] Starting {instance_type} ({ami_id}) in {region}, reachable from {', '.join(networks)}...", file=sys.stderr)
    instance_id = start_instance(region, ami_id, instance_type=instance_type, name=name, subnet_id=subnet_id, group=groups[0])
    ip = ""
    try:
        inst = wait_instance_running(region, instance_id)
        policy.check_instance(inst, ami_id=ami_id, groups=groups)
        ip = inst["PublicIpAddress"]
        print("[LAUNCH 2/3] Waiting for the console, which EC2 can show minutes late, to claim the machine...", file=sys.stderr)
        cli, claimed = claim_instance(region, instance_id, ip, token_out=token_out)
        status = wait_ready(cli)
    except BaseException:
        print(f"[LAUNCH] {instance_id} has no owner we can vouch for; terminating it.", file=sys.stderr)
        try:
            terminate(region, instance_id)
        except RuntimeError as exc:
            print(f"[LAUNCH] {exc}\n[LAUNCH] {instance_id} MAY STILL RUN: terminate it by hand.", file=sys.stderr)
        forget_address(ip)
        raise
    if public_web:
        try:
            groups.append(ensure_group(region, vpc_id, policy.PUBLIC_GROUP, policy.public_rules(), "EXPERIMENTAL Adamant OS: ports 80 and 443 for everybody"))
            aws_json(["ec2", "modify-instance-attribute", "--instance-id", instance_id, "--groups", *groups], region)
            policy.check_instance(wait_instance_running(region, instance_id), ami_id=ami_id, groups=groups)
        except BaseException:
            print(f"[LAUNCH] {instance_id} runs on https://{ip}/ and is yours (owner token: {claimed['owner_token_file']}), but --public-web failed. "
                  "Look at its security groups.", file=sys.stderr)
            raise
    print(f"[LAUNCH 3/3] Adamant OS (EXPERIMENTAL, not for production) runs on https://{ip}/ and is yours.", file=sys.stderr)
    ctl = f"python3 tools/adamantctl.py --endpoint https://{ip} --token-file {shlex.quote(claimed['owner_token_file'])}"
    return {
        "ok": True,
        "stability": policy.STABILITY,
        "region": region,
        "ami_id": ami_id,
        "efi_sha256": efi_sha256,
        "instance_id": instance_id,
        "instance_type": instance_type,
        "public_ip": ip,
        "reachable_from": networks + (["everybody (ports 80 and 443)"] if public_web else []),
        "pin": claimed["pin"],
        "pin_store": claimed["pin_store"],
        "owner_token_file": claimed["owner_token_file"],
        "https_url": f"https://{ip}/",
        "mcp_url": f"https://{ip}/mcp",
        "acp_url": f"https://{ip}/_acp",
        "status": {k: status.get(k) for k in ("mmu_wx_active", "mmu_ptes_verified", "smp_cores", "crypto_post_ok", "nvme_ready")},
        "next_steps": {
            "status": f"{ctl} status",
            "seal_for_an_agent": f"{ctl} factotum mint_cap --ns-mask 1 --rights 11",
            "public_certificate": f"{ctl} acme-issue --domain <YOUR_DOMAIN>  (the CA must reach port 80: --public-web)",
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--region", type=policy.region, default="us-east-1")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_reg = sub.add_parser("register-ami", help="snapshot and AMI of the pinned release, or of a verified local build")
    p_reg.add_argument("--name-prefix", default="adamant-os-experimental-1.2-arm64")
    p_reg.add_argument("--reuse-snapshot-id", default=None, help="a snapshot of this account that holds exactly this image")
    p_launch = sub.add_parser("launch", help="start an instance and claim it (registers the AMI first if there is none)")
    p_launch.add_argument("--name", default="adamant-os")
    p_launch.add_argument("--public-web", action="store_true", help="open ports 80 and 443 to everybody once the machine has an owner")
    p_launch.add_argument("--token-out", type=Path, default=None, help="where to store the owner token (default: ~/.config/adamant/tokens/)")
    p_ver = sub.add_parser("verify-live", help="qualify a temporary instance and terminate it")
    for p in (p_reg, p_launch, p_ver):
        p.add_argument("--allow-local-build", action="store_true", help="use the image built in this checkout; it has to pass tools/release_gate.py")
    p_ver.add_argument("--keep-running", action="store_true")
    for p in (p_launch, p_ver):
        p.add_argument("--admin-cidr", action="append", required=True, metavar="CIDR", help="a network that may connect; repeat for more. Not the world")
        p.add_argument("--vpc-id", required=True)
        p.add_argument("--subnet-id", required=True)
        p.add_argument("--ami-id", default=None, help="default: the AMI this checkout registered")
        p.add_argument("--efi-sha256", default=None, help="the image the AMI must be made of; needed with an AMI this checkout did not register")
        p.add_argument("--instance-type", default="t4g.nano")

    a = ap.parse_args(argv)
    try:
        if a.cmd == "register-ami":
            result = register_ami(a.region, a.name_prefix, a.reuse_snapshot_id, allow_local_build=a.allow_local_build)
        else:
            where = {"admin_cidrs": a.admin_cidr, "vpc_id": a.vpc_id, "subnet_id": a.subnet_id, "ami_id": a.ami_id, "efi_sha256": a.efi_sha256, "instance_type": a.instance_type}
            if a.cmd == "launch":
                result = launch_instance(a.region, **where, name=a.name, public_web=a.public_web, allow_local_build=a.allow_local_build, token_out=a.token_out)
            else:
                result = verify_live(a.region, **where, keep_running=a.keep_running, allow_local_build=a.allow_local_build)
    except (RuntimeError, ValueError, OSError) as exc:
        print(f"deploy_ec2: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
