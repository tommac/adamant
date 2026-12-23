#!/usr/bin/env python3
"""Generate or submit an AWS Marketplace Catalog API `StartChangeSet` payload for Adamant OS 1.0."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "target/adamant"


def build_changeset(ami_id: str, role_arn: str, version_title: str = "1.0.0") -> dict:
    return {
        "Catalog": "AWSMarketplace",
        "ChangeSetName": f"AdamantOS-{version_title.replace('.', '-')}",
        "ChangeSet": [
            {
                "ChangeType": "CreateProduct",
                "Entity": {"Type": "AmiProduct@1.0"},
                "DetailsDocument": {
                    "ProductTitle": "Adamant OS 1.0 (Experimental) — Zero-Shell Bare-Metal Cloud OS (ARM64)",
                    "ShortDescription": (
                        "Experimental, not for production. 100% pure BAIFAI bare-metal ARM64 operating system with native TLS 1.3 Beacon web/API "
                        "server, ACID KV database, Factotum enclave, and zero-shell MCP/ACP agent control."
                    ),
                },
            },
            {
                "ChangeType": "AddDeliveryOptions",
                "Entity": {"Type": "AmiProduct@1.0", "Identifier": "$CreateProduct.Entity.Identifier"},
                "DetailsDocument": {
                    "Version": {"VersionTitle": version_title, "ReleaseNotes": "Experimental release, not for production. Initial Lean-4 verified release."},
                    "DeliveryOptions": [
                        {
                            "Details": {
                                "AmiDeliveryOptionDetails": {
                                    "AmiSource": {
                                        "AmiId": ami_id,
                                        "AccessRoleArn": role_arn,
                                        "UserName": "none-zero-shell-mcp-tls13",
                                        "OperatingSystemName": "OTHERLINUX",
                                        "OperatingSystemVersion": "Adamant-OS-1.0-experimental",
                                    },
                                    "UsageInstructions": (
                                        "Experimental: do not use for production workloads or sensitive data. "
                                        "No SSH or human shell is installed. Point any MCP or ACP capable AI agent at "
                                        "https://<PublicIp>:443/mcp (or /.well-known/adamant.json) with Authorization: "
                                        "Bearer <InstanceId>, then mint attenuated Factotum capability seals."
                                    ),
                                    "RecommendedInstanceType": "t4g.nano",
                                    "SecurityGroups": [
                                        {"FromPort": 443, "ToPort": 443, "IpProtocol": "tcp", "CidrIps": ["0.0.0.0/0"]},
                                        {"FromPort": 80, "ToPort": 80, "IpProtocol": "tcp", "CidrIps": ["0.0.0.0/0"]},
                                    ],
                                }
                            }
                        }
                    ],
                },
            },
        ],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="AWS Marketplace Catalog API publisher for Adamant OS")
    ap.add_argument("--ami-id", default=None)
    ap.add_argument("--access-role-arn", default="arn:aws:iam::ACCOUNT_ID:role/AWSMarketplaceAmiIngestion")
    ap.add_argument("--submit", action="store_true", help="Submit ChangeSet via aws marketplace-catalog")
    args = ap.parse_args()

    ami_id = args.ami_id
    if not ami_id and (OUT / "ami.json").exists():
        ami_id = json.loads((OUT / "ami.json").read_text())["ami_id"]
    ami_id = ami_id or "ami-00000000000000000"

    cs = build_changeset(ami_id, args.access_role_arn)
    if args.submit:
        res = subprocess.run(
            ["aws", "--region", "us-east-1", "marketplace-catalog", "start-change-set", "--cli-input-json", json.dumps(cs)],
            capture_output=True,
            text=True,
            check=True,
        )
        print(res.stdout)
    else:
        print(json.dumps(cs, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
