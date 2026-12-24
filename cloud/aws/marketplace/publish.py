#!/usr/bin/env python3
"""Generate or submit an AWS Marketplace Catalog API `StartChangeSet` payload for Adamant OS 1.1.

Without --submit it prints the payload. With --submit the build in target/ has to pass the Marketplace checks and
tools/release_gate.py, and the AMI and its snapshot have to be made from exactly that image.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "target/adamant"
REGION = "us-east-1"  # the Marketplace catalog reads AMIs from this region
sys.path[:0] = [str(ROOT / "cloud/aws"), str(ROOT / "cloud/aws/marketplace")]

import deploy_ec2  # noqa: E402
import verify_ami  # noqa: E402


def build_changeset(ami_id: str, role_arn: str, version_title: str = "1.1.0") -> dict:
    return {
        "Catalog": "AWSMarketplace",
        "ChangeSetName": f"AdamantOS-{version_title.replace('.', '-')}",
        "ChangeSet": [
            {
                "ChangeType": "CreateProduct",
                "Entity": {"Type": "AmiProduct@1.0"},
                "DetailsDocument": {
                    "ProductTitle": "Adamant OS 1.1 (Experimental) — Zero-Shell Bare-Metal Cloud OS (ARM64)",
                    "ShortDescription": (
                        "Experimental, not for production. Bare-metal ARM64 operating system without Linux or a shell, made of BAIFAI policy functions "
                        "and a larger part of handwritten assembly: TLS 1.3 web/API server, key-value database, and MCP/ACP agent control."
                    ),
                },
            },
            {
                "ChangeType": "AddDeliveryOptions",
                "Entity": {"Type": "AmiProduct@1.0", "Identifier": "$CreateProduct.Entity.Identifier"},
                "DetailsDocument": {
                    "Version": {"VersionTitle": version_title, "ReleaseNotes": "Experimental release, not for production. The compiled policy functions are checked in Lean 4; the assembly around them is not."},
                    "DeliveryOptions": [
                        {
                            "Details": {
                                "AmiDeliveryOptionDetails": {
                                    "AmiSource": {
                                        "AmiId": ami_id,
                                        "AccessRoleArn": role_arn,
                                        "UserName": "none-zero-shell-mcp-tls13",
                                        "OperatingSystemName": "OTHERLINUX",
                                        "OperatingSystemVersion": "Adamant-OS-1.1-experimental",
                                    },
                                    "UsageInstructions": (
                                        "Experimental: do not use for production workloads or sensitive data. "
                                        "There is no SSH and no shell. First make the machine yours: its serial console shows, "
                                        "once and until it has an owner, a one-time token and the SHA-256 of its TLS key. Run: "
                                        "aws ec2 get-console-output --instance-id <InstanceId> --latest --output json | "
                                        "python3 tools/adamantctl.py --endpoint https://<PublicIp> claim --console - "
                                        "(tools/adamantctl.py is in github.com/tommac/adamant). It checks that key, installs an "
                                        "owner token and stores it in a private file. The instance id is not a credential. Give "
                                        "each AI agent its own capability seal (adamantctl factotum mint_cap) for "
                                        "https://<PublicIp>/mcp, not the owner token."
                                    ),
                                    "RecommendedInstanceType": "t4g.nano",
                                    # Private networks only. The buyer adds the network they operate from; the world is their decision.
                                    "SecurityGroups": [
                                        {"FromPort": 443, "ToPort": 443, "IpProtocol": "tcp", "CidrIps": ["10.0.0.0/8"]},
                                        {"FromPort": 80, "ToPort": 80, "IpProtocol": "tcp", "CidrIps": ["10.0.0.0/8"]},
                                    ],
                                }
                            }
                        }
                    ],
                },
            },
        ],
    }


def submit(ami_id: str, role_arn: str) -> dict:
    """Start the change set, if the AMI is made from the release image in target/ and that image may be released."""
    if not re.fullmatch(r"arn:aws:iam::\d{12}:role/[\w+=,.@/-]+", role_arn):
        raise RuntimeError("--access-role-arn must name the ingestion role of your account")
    checked = verify_ami.verify_marketplace_compliance(release=True)
    deploy_ec2.require_lineage(REGION, ami_id, checked["efi_sha256"])
    change = json.dumps(build_changeset(ami_id, role_arn))
    return deploy_ec2.aws_json(["marketplace-catalog", "start-change-set", "--cli-input-json", change], REGION)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--ami-id", default=None, help="default: the AMI in target/adamant/ami.json")
    ap.add_argument("--access-role-arn", default="arn:aws:iam::ACCOUNT_ID:role/AWSMarketplaceAmiIngestion")
    ap.add_argument("--submit", action="store_true", help="Submit ChangeSet via aws marketplace-catalog")
    args = ap.parse_args(argv)
    try:
        ami_id = args.ami_id
        if not ami_id and (OUT / "ami.json").is_file():
            ami_id = json.loads((OUT / "ami.json").read_text())["ami_id"]
        if args.submit:
            if not ami_id:
                raise RuntimeError("--submit needs an AMI: --ami-id, or run deploy_ec2.py register-ami first")
            result = submit(ami_id, args.access_role_arn)
        else:
            result = build_changeset(ami_id or "ami-00000000000000000", args.access_role_arn)
    except (RuntimeError, ValueError, OSError, KeyError) as exc:
        print(f"publish: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
