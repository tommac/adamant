"""Rules for the AWS side, as pure functions over what the AWS CLI returns. Nothing here calls AWS.

Port 443 serves the public pages and the control interface alike, so who may connect is decided by the security groups:
one group for the operator's own networks, always, and a second one for the world, only when it is asked for and only after
the machine has an owner.
"""
from __future__ import annotations

import base64
import hashlib
import ipaddress
import re

PROJECT_TAG = "Adamant-OS"
MANAGED_BY = "adamant-os-aws"
STABILITY = "experimental"
ADMIN_GROUP = "adamant-os-admin"
PUBLIC_GROUP = "adamant-os-public-web"
WORLD = ("0.0.0.0/0", "::/0")
WIDEST = {4: 8, 6: 32}

Rule = tuple[str, int, int, str]


class PolicyError(RuntimeError):
    pass


def need(ok: object, message: str) -> None:
    if not ok:
        raise PolicyError(message)


def region(value: str) -> str:
    if not re.fullmatch(r"[a-z]{2}(?:-[a-z]+)+-\d", value):
        raise ValueError(f"{value!r} is not an AWS region")
    return value


def admin_networks(values: list[str] | None) -> list[str]:
    """The operator's networks in canonical form. There is no default, and no network so wide that it names nobody."""
    need(values, "--admin-cidr is required: the networks you operate the machine from, for example 203.0.113.7/32")
    out = set()
    for value in values or []:
        try:
            net = ipaddress.ip_network(value.strip(), strict=True)
        except (ValueError, AttributeError):
            raise PolicyError(f"--admin-cidr {value!r} is not a network in CIDR form (address bits outside the prefix must be zero)") from None
        need(net.prefixlen >= WIDEST[net.version], f"--admin-cidr {net} is open to the world; use /{WIDEST[net.version]} or narrower")
        out.add(str(net))
    return sorted(out)


def admin_rules(networks: list[str]) -> set[Rule]:
    rules: set[Rule] = set()
    for net in networks:
        rules |= {("tcp", 443, 443, net), ("tcp", 80, 80, net)}
        if ":" not in net:
            rules.add(("icmp", 8, -1, net))
    return rules


def public_rules() -> set[Rule]:
    return {("tcp", port, port, net) for port in (80, 443) for net in WORLD}


def admin_group_name(networks: list[str]) -> str:
    """One group per set of networks, so that an operator never inherits the rules of another."""
    return f"{ADMIN_GROUP}-{hashlib.sha256(' '.join(networks).encode()).hexdigest()[:10]}"


def ip_permissions(rules: set[Rule]) -> list[dict]:
    """The rules in the form `authorize-security-group-ingress --ip-permissions` takes."""
    out: dict[tuple[str, int, int], dict] = {}
    for proto, low, high, net in sorted(rules):
        entry = out.setdefault((proto, low, high), {"IpProtocol": proto, "FromPort": low, "ToPort": high})
        key, field = ("Ipv6Ranges", "CidrIpv6") if ":" in net else ("IpRanges", "CidrIp")
        entry.setdefault(key, []).append({field: net})
    return list(out.values())


def tags_of(obj: dict) -> dict[str, str]:
    pairs = [(t.get("Key"), t.get("Value")) for t in obj.get("Tags") or []]
    need(len({k for k, _ in pairs}) == len(pairs), "a tag appears twice")
    return dict(pairs)


def _rules_of(permissions: list[dict], where: str) -> set[Rule]:
    rules: set[Rule] = set()
    for p in permissions:
        for key in ("UserIdGroupPairs", "PrefixListIds"):
            need(not p.get(key), f"{where} has a rule whose source is {key}")
        sources = [r.get("CidrIp") for r in p.get("IpRanges") or []] + [r.get("CidrIpv6") for r in p.get("Ipv6Ranges") or []]
        need(sources and all(isinstance(s, str) for s in sources), f"{where} has a rule without a source")
        for s in sources:
            rules.add((str(p.get("IpProtocol")), p.get("FromPort", -1), p.get("ToPort", -1), str(ipaddress.ip_network(s, strict=False))))
    return rules


def check_group(group: dict, *, name: str, vpc_id: str, rules: set[Rule]) -> str:
    """The id of an existing group, if it is ours and holds exactly these rules. A tag alone says nothing about rules."""
    where = f"security group {group.get('GroupId')} ({name})"
    tags = tags_of(group)
    need(group.get("GroupName") == name and group.get("VpcId") == vpc_id, f"{where} is another group or in another VPC")
    need(tags.get("Project") == PROJECT_TAG and tags.get("ManagedBy") == MANAGED_BY, f"{where} was not made by this tool; it is not reused")
    have = _rules_of(group.get("IpPermissions") or [], where)
    extra, missing = sorted(have - rules, key=str), sorted(rules - have, key=str)
    need(not extra, f"{where} also admits {extra}; it is not reused. Remove these rules or the group")
    need(not missing, f"{where} lacks {missing}; it is not reused. Remove the group and run this again")
    return group["GroupId"]


def check_ids(vpc_id: str, subnet_id: str) -> None:
    need(re.fullmatch(r"vpc-[0-9a-f]{8,17}", vpc_id or ""), "--vpc-id is required (vpc-...): no VPC is chosen for you")
    need(re.fullmatch(r"subnet-[0-9a-f]{8,17}", subnet_id or ""), "--subnet-id is required (subnet-...): no subnet is chosen for you")


def check_subnet(subnets: list[dict], tables: list[dict], *, vpc_id: str, subnet_id: str) -> None:
    """The subnet the operator named is in the VPC the operator named and leads to the internet."""
    check_ids(vpc_id, subnet_id)
    found = [s for s in subnets if s.get("SubnetId") == subnet_id]
    need(len(found) == 1 and found[0].get("VpcId") == vpc_id, f"{subnet_id} is not in {vpc_id}")
    need(found[0].get("State") == "available", f"{subnet_id} is not available")

    def subnets_of(table: dict) -> list:
        return [a.get("SubnetId") for a in table.get("Associations") or []]

    own = [t for t in tables if t.get("VpcId") == vpc_id and subnet_id in subnets_of(t)]
    main = [t for t in tables if t.get("VpcId") == vpc_id and any(a.get("Main") for a in t.get("Associations") or [])]
    table = (own or main or [{}])[0]
    routed = any(str(r.get("GatewayId", "")).startswith("igw-") and r.get("State") == "active" for r in table.get("Routes") or [])
    need(routed, f"{subnet_id} has no active route to an internet gateway")


def content_sha256(blocks: dict[int, bytes]) -> str:
    """Digest of the volume a snapshot holds: the index and digest of each block that is not zero."""
    h = hashlib.sha256()
    for index, data in sorted(blocks.items()):
        h.update(f"{index}:{hashlib.sha256(data).hexdigest()}\n".encode())
    return h.hexdigest()


def block_checksum(data: bytes) -> str:
    return base64.b64encode(hashlib.sha256(data).digest()).decode("ascii")


def lineage_tags(name: str, efi_sha256: str, content: str) -> dict[str, str]:
    return {
        "Name": name, "Project": PROJECT_TAG, "ManagedBy": MANAGED_BY, "Stability": STABILITY,
        "EfiSha256": efi_sha256, "ContentSha256": content,
    }


def check_snapshot(snapshot: dict, *, efi_sha256: str, content: str) -> None:
    """The snapshot says it holds this image. That it does is checked block by block (deploy_ec2.verify_snapshot)."""
    where, tags = f"snapshot {snapshot.get('SnapshotId')}", tags_of(snapshot)
    need(snapshot.get("State") == "completed", f"{where} is not completed")
    need(snapshot.get("VolumeSize") == 1, f"{where} is not of a 1 GiB volume")
    want = {k: v for k, v in lineage_tags("", efi_sha256, content).items() if k != "Name"}
    wrong = sorted(k for k, v in want.items() if tags.get(k) != v)
    need(not wrong, f"{where} was not made from this image: tag {', '.join(wrong)} differs")


def check_image(image: dict, snapshot: dict, *, efi_sha256: str) -> None:
    """The AMI and the snapshot under it carry the same digests, and the digest is the one we expect."""
    where, tags, below = f"image {image.get('ImageId')}", tags_of(image), tags_of(snapshot)
    need(image.get("State") == "available", f"{where} is not available")
    need(image.get("Architecture") == "arm64" and image.get("BootMode") == "uefi", f"{where} is not an ARM64 UEFI image")
    need(image.get("ImdsSupport") == "v2.0", f"{where} does not require IMDSv2")
    need(image.get("Public") is not True, f"{where} is public")
    disks = [m.get("Ebs") or {} for m in image.get("BlockDeviceMappings") or []]
    need(len(disks) == 1 and disks[0].get("SnapshotId") == snapshot.get("SnapshotId"), f"{where} does not boot from one volume made of its snapshot")
    need(tags.get("Project") == PROJECT_TAG and tags.get("ManagedBy") == MANAGED_BY, f"{where} was not made by this tool")
    need(tags.get("EfiSha256") == efi_sha256, f"{where} is made from EFI {tags.get('EfiSha256')}, not from {efi_sha256}")
    content = tags.get("ContentSha256") or ""
    need(re.fullmatch(r"[0-9a-f]{64}", content), f"{where} does not say what its volume holds")
    check_snapshot(snapshot, efi_sha256=efi_sha256, content=content)


def check_instance(instance: dict, *, ami_id: str, groups: list[str]) -> None:
    """The instance runs the image we chose, behind our groups and no other."""
    where = f"instance {instance.get('InstanceId')}"
    need(instance.get("ImageId") == ami_id, f"{where} runs {instance.get('ImageId')}, not {ami_id}")
    have = sorted(g.get("GroupId") for g in instance.get("SecurityGroups") or [])
    need(have == sorted(groups), f"{where} is in the security groups {have}, not in {sorted(groups)}")
    need((instance.get("MetadataOptions") or {}).get("HttpTokens") == "required", f"{where} does not require IMDSv2")


def redact(text: str, *secrets: str) -> str:
    """Console text for a log or a report: without the one-time token and the given addresses and names."""
    text = re.sub(r"token=\S+", "token=<redacted>", text)
    text = re.sub(r"cap_[0-9a-f]{16}[0-9a-f_]*", "cap_<redacted>", text)
    for s in secrets:
        if s:
            text = text.replace(s, "<redacted>")
    return text
