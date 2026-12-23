#!/usr/bin/env python3
"""Check, without AWS, the release image, its disk and the CloudFormation template against the AWS Marketplace AMI rules.

Every entry of the report is computed from the files named in it. The credential check looks for known forms of keys and
passwords; it cannot show that there is none. `--release` also runs tools/release_gate.py over the build.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "target/adamant"
TEMPLATE = ROOT / "cloud/aws/marketplace/cloudformation.yaml"
sys.path.insert(0, str(ROOT / "tools"))

import artifacts  # noqa: E402
import release_gate  # noqa: E402

# Forms of credentials that have been left in images. The TLS and seal keys are made on the machine at its first boot.
CREDENTIALS = {
    "private key": rb"-----BEGIN [A-Z ]*PRIVATE KEY-----",
    "AWS access key": rb"(?<![A-Z0-9])(?:AKIA|ASIA)[A-Z0-9]{16}(?![A-Z0-9])",
    "SSH public key": rb"ssh-(?:rsa|ed25519) AAAA[A-Za-z0-9+/]{40}",
    "password hash": rb"\$(?:1|2[aby]|5|6|y)\$[./A-Za-z0-9$=,]{20}",
    "bootstrap token": rb"\[BOOTSTRAP\] token=[A-Za-z0-9_-]{43}",
    "GitHub token": rb"(?<![A-Za-z0-9])gh[pousr]_[A-Za-z0-9]{36}",
}


def credentials_in(data: bytes) -> list[str]:
    return sorted(name for name, form in CREDENTIALS.items() if re.search(form, data))


def _ingress(template: str) -> list[tuple[int, int, str]]:
    """(from, to, source) of each ingress rule, in the block form this template uses."""
    rule = re.compile(r"- IpProtocol: tcp\n\s+FromPort: (\d+)\n\s+ToPort: (\d+)\n\s+CidrIp: (\S.*)\n")
    found = [(int(a), int(b), c.strip()) for a, b, c in rule.findall(template)]
    if len(found) != template.count("IpProtocol:"):
        raise RuntimeError("cloudformation.yaml holds an ingress rule in a form this check does not read")
    return found


def template_checks(template: str) -> dict[str, bool]:
    ingress = _ingress(template)
    cidr = re.search(r"^  AgentControlCidr:\n((?:    .*\n)+)", template, re.M)
    pattern = re.search(r'AllowedPattern: "(.*)"', cidr[1]) if cidr else None
    groups = dict(re.findall(r"^  (\w+):\n    Type: AWS::EC2::SecurityGroup\n((?:    .*\n|\n)+)", template, re.M))
    world = [name for name, body in groups.items() if "0.0.0.0/0" in body or "::/0" in body]
    return {
        "only_ports_80_and_443": bool(ingress) and all((a, b) in ((80, 80), (443, 443)) for a, b, _ in ingress),
        "operator_network_has_no_default": bool(cidr) and "Default:" not in cidr[1],
        "operator_network_refuses_the_world": bool(pattern) and not any(re.fullmatch(pattern[1], n) for n in ("0.0.0.0/0", "0.0.0.0/1", "::/0")),
        "world_access_only_on_request": all("Condition: OpenToEverybody" in groups[n] for n in world) and 'PublicWeb:\n    Type: String\n    Default: "no"' in template,
        "imdsv2_required": "HttpTokens: required" in template and "HttpTokens: optional" not in template,
        "marked_experimental": "EXPERIMENTAL" in template and template.count("Key: Stability") == template.count("Key: Project"),
        "instance_id_is_no_credential": "It is not a credential." in template and "claim --console -" in template,
    }


def verify_marketplace_compliance(*, release: bool = False, root: Path = ROOT) -> dict:
    out = root / "target/adamant"
    path, _ = artifacts.efi_path(out)
    efi = path.read_bytes()
    artifacts.require_release(efi, path.name)
    disk_path, kind = artifacts.disk_path(root / "target")
    if kind != artifacts.RELEASE:
        raise artifacts.ArtifactError(f"{disk_path.name} is a development disk image and cannot be released")
    manifest = json.loads((out / "build_manifest.json").read_text())
    disk = json.loads((out / "disk_manifest.json").read_text())
    efi_sha, raw = hashlib.sha256(efi).hexdigest(), disk_path.read_bytes()
    template = (root / TEMPLATE.relative_to(ROOT)).read_text()
    found = credentials_in(raw) + credentials_in(template.encode())
    problems = release_gate._statement_problems(manifest, efi)
    checks = {
        "manifest_describes_a_proven_release_of_this_image": not problems,
        "disk_was_made_from_this_image": disk.get("efi_sha256") == efi_sha and disk.get("disk_sha256") == hashlib.sha256(raw).hexdigest(),
        "fat32_esp_passed_fsck": disk.get("fsck_msdos_verified") is True,
        "no_known_form_of_credential_in_disk_or_template": not found,
        **template_checks(template),
    }
    failed = [n for n, ok in checks.items() if not ok]
    if failed:
        raise RuntimeError(f"AWS Marketplace check failed: {', '.join(failed)}{': ' if problems or found else ''}{'; '.join(problems + found)}")
    if release:
        release_gate.require_verified_build(out, local_build=True, root=root)
    return {"checks": checks, "efi_sha256": efi_sha, "disk_sha256": disk["disk_sha256"], "release_gate": "passed" if release else "not run"}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--release", action="store_true", help="require tools/release_gate.py to pass as well")
    try:
        print(json.dumps(verify_marketplace_compliance(release=ap.parse_args().release), indent=2))
    except (RuntimeError, ValueError, OSError, KeyError) as exc:
        print(f"verify_ami: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
