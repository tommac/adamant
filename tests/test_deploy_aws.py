"""H-17, M-23, M-25, L-07, L-09: what cloud/aws/deploy_ec2.py does to an AWS account, against a fake one. No network."""
from __future__ import annotations

import base64
import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "cloud/aws"), str(ROOT / "tools")]
import adamantctl  # noqa: E402
import artifacts  # noqa: E402
import deploy_ec2 as deploy  # noqa: E402
import measure  # noqa: E402
import policy  # noqa: E402
import release_gate  # noqa: E402
import safe_run  # noqa: E402

VPC, SUBNET = "vpc-0123456789abcdef0", "subnet-0123456789abcdef0"
ADMIN = ["203.0.113.7/32"]
BOOTSTRAP, SPKI = "B" * 43, "5" * 64
CONSOLE = f"ADAMANT-OS/ARM64\r\n[BOOTSTRAP] token={BOOTSTRAP} spki-sha256={SPKI}\r\n[PORTAL] LIVE TLS13=:443\r\n"


def options(args: list[str]) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    key = ""
    for a in args:
        if a.startswith("--"):
            key = a[2:]
            out[key] = []
        else:
            out.setdefault(key, []).append(a)
    return out


class FakeAws:
    """An account that keeps what it is told and answers as the CLI does. `calls` holds every argument list."""

    def __init__(self) -> None:
        self.calls: list[list[str]] = []
        self.groups: dict[str, dict] = {}
        self.snapshots: dict[str, dict] = {}
        self.blocks: dict[str, dict[int, bytes]] = {}
        self.images: dict[str, dict] = {}
        self.instances: dict[str, dict] = {}
        self.subnets = [{"SubnetId": SUBNET, "VpcId": VPC, "State": "available"}]
        self.tables = [{"VpcId": VPC, "Associations": [{"Main": True}], "Routes": [{"GatewayId": "igw-1", "State": "active"}]}]
        self.console = CONSOLE
        self.tamper = lambda what, value: value

    def __call__(self, args: list[str], region: str):
        self.calls.append(list(args))
        reply = getattr(self, args[1].replace("-", "_"))(options(args[2:]), args)
        return self.tamper(args[1], copy.deepcopy(reply))

    def names(self) -> list[str]:
        return [c[1] for c in self.calls]

    @staticmethod
    def _tags(o) -> list[dict]:
        return json.loads(o["tag-specifications"][0])[0]["Tags"]

    def describe_subnets(self, o, _):
        return {"Subnets": [s for s in self.subnets if s["SubnetId"] in o["subnet-ids"]]}

    def describe_route_tables(self, o, _):
        return {"RouteTables": self.tables}

    def describe_security_groups(self, o, _):
        want = dict(f.removeprefix("Name=").split(",Values=") for f in o["filters"])
        return {"SecurityGroups": [g for g in self.groups.values() if g["VpcId"] == want["vpc-id"] and g["GroupName"] == want["group-name"]]}

    def create_security_group(self, o, _):
        gid = f"sg-{len(self.groups):08x}"
        self.groups[gid] = {"GroupId": gid, "GroupName": o["group-name"][0], "VpcId": o["vpc-id"][0], "Tags": self._tags(o), "IpPermissions": []}
        return {"GroupId": gid}

    def authorize_security_group_ingress(self, o, _):
        self.groups[o["group-id"][0]]["IpPermissions"] += json.loads(o["ip-permissions"][0])
        return {}

    def delete_security_group(self, o, _):
        used = [i for i in self.instances.values() if i["State"]["Name"] != "terminated" for g in i["SecurityGroups"] if g["GroupId"] == o["group-id"][0]]
        assert not used, "DependencyViolation"
        del self.groups[o["group-id"][0]]
        return {}

    def start_snapshot(self, o, _):
        sid = f"snap-{len(self.snapshots):08x}"
        tags = [dict(p.split("=", 1) for p in t.split(",", 1)) for t in o["tags"]]
        self.snapshots[sid] = {"SnapshotId": sid, "State": "pending", "VolumeSize": 1, "Tags": tags}
        self.blocks[sid] = {}
        return {"SnapshotId": sid}

    def put_snapshot_block(self, o, _):
        data = Path(o["block-data"][0]).read_bytes()
        assert base64.b64decode(o["checksum"][0]) == hashlib.sha256(data).digest()
        self.blocks[o["snapshot-id"][0]][int(o["block-index"][0])] = data
        return {}

    def complete_snapshot(self, o, _):
        self.snapshots[o["snapshot-id"][0]]["State"] = "completed"
        return {}

    def describe_snapshots(self, o, _):
        assert o["owner-ids"] == ["self"]
        return {"Snapshots": [self.snapshots[s] for s in o["snapshot-ids"] if s in self.snapshots]}

    def list_snapshot_blocks(self, o, _):
        held = sorted(self.blocks[o["snapshot-id"][0]])
        start = int(o["next-token"][0]) if "next-token" in o else 0
        page = {"BlockSize": 524288, "Blocks": [{"BlockIndex": i, "BlockToken": f"t{i}"} for i in held[start : start + 2]]}
        return {**page, **({"NextToken": str(start + 2)} if start + 2 < len(held) else {})}

    def get_snapshot_block(self, o, args):
        Path(args[-1]).write_bytes(self.blocks[o["snapshot-id"][0]][int(o["block-index"][0])])
        return {}

    def register_image(self, o, _):
        iid = f"ami-{len(self.images):08x}"
        self.images[iid] = {
            "ImageId": iid, "State": "available", "Architecture": o["architecture"][0], "BootMode": o["boot-mode"][0], "Public": False,
            "ImdsSupport": o["imds-support"][0], "BlockDeviceMappings": json.loads(o["block-device-mappings"][0]), "Tags": self._tags(o),
        }
        return {"ImageId": iid}

    def describe_images(self, o, _):
        return {"Images": [self.images[i] for i in o["image-ids"] if i in self.images]}

    def run_instances(self, o, _):
        iid = f"i-{len(self.instances):017x}"
        self.instances[iid] = {
            "InstanceId": iid, "ImageId": o["image-id"][0], "State": {"Name": "running"}, "PublicIpAddress": "198.51.100.9", "PrivateIpAddress": "10.0.0.4",
            "SecurityGroups": [{"GroupId": g} for g in o["security-group-ids"]],
            "MetadataOptions": {"HttpTokens": "required" if "HttpTokens=required" in o["metadata-options"][0] else "optional"},
        }
        return {"Instances": [self.instances[iid]]}

    def describe_instances(self, o, _):
        return {"Reservations": [{"Instances": [self.instances[i] for i in o["instance-ids"]]}]}

    def modify_instance_attribute(self, o, _):
        self.instances[o["instance-id"][0]]["SecurityGroups"] = [{"GroupId": g} for g in o["groups"]]
        return {}

    def get_console_output(self, o, _):
        return {"Output": self.console}

    def terminate_instances(self, o, _):
        for i in o["instance-ids"]:
            self.instances[i]["State"]["Name"] = "terminated"
        return {}


class Base(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.out = self.tmp / "out"
        self.out.mkdir()
        self.efi = b"MZ" + bytes(62) + b"the release image [BOOTSTRAP] token="
        self.sha = hashlib.sha256(self.efi).hexdigest()
        self.aws = FakeAws()
        self.gate = mock.Mock()
        env = {k: v for k, v in os.environ.items() if k != "ADAMANT_TOKEN"} | {"XDG_CONFIG_HOME": str(self.tmp / "config")}
        for patch in (
            mock.patch.object(deploy, "OUT", self.out), mock.patch.object(deploy, "aws_json", self.aws),
            mock.patch.object(deploy, "PINNED_EFI_SHA256", self.sha), mock.patch.object(deploy.release_gate, "require_verified_build", self.gate),
            mock.patch.object(deploy.time, "sleep"), mock.patch.object(deploy.urllib.request, "urlopen", side_effect=AssertionError("network")),
            mock.patch.object(deploy.disk, "build_ebs_1gib_blocks", lambda efi, lic: {0: b"mbr", 7: efi, 2047: b"gpt"}),
            mock.patch.dict(os.environ, env, clear=True),
        ):
            patch.start()
            self.addCleanup(patch.stop)
        self.write(self.efi)

    def write(self, efi: bytes, name: str = "BOOTAA64.EFI") -> None:
        (self.out / name).write_bytes(efi)
        manifest = {"program_id": "p", "pe_efi": {"efi_sha256": hashlib.sha256(efi).hexdigest()}, "purity": {"c_bytes": 0, "rust_bytes": 0}}
        (self.out / "build_manifest.json").write_text(json.dumps(manifest))

    def quiet(self, fn, *args, **kw):
        with contextlib.redirect_stderr(io.StringIO()):
            return fn(*args, **kw)

    def refused(self, pattern: str, fn, *args, **kw) -> None:
        with self.assertRaisesRegex((RuntimeError, ValueError), pattern):
            self.quiet(fn, *args, **kw)


class Register(Base):
    def test_the_pinned_release_becomes_a_tagged_and_checked_image(self) -> None:
        rec = self.quiet(deploy.register_ami, "us-east-1")
        self.gate.assert_called_once_with(self.out, local_build=False, rerun=False)
        for thing in (self.aws.images[rec["ami_id"]], self.aws.snapshots[rec["snapshot_id"]]):
            tags = policy.tags_of(thing)
            self.assertEqual((tags["EfiSha256"], tags["ContentSha256"]), (self.sha, rec["snapshot_content_sha256"]))
        self.assertEqual(json.loads((self.out / "ami.json").read_text()), rec)
        self.assertIsNone(rec["program_id"])  # the manifest of a download is not pinned, so nothing is claimed from it
        self.assertFalse({"ssh_port_exposed", "c_bytes", "rust_bytes", "go_bytes"} & set(rec))

    def test_a_local_build_needs_the_flag_and_a_gate_that_runs_the_suites(self) -> None:
        self.write(b"MZ" + bytes(62) + b"built here [BOOTSTRAP] token=")
        self.refused("pinned", deploy.register_ami, "us-east-1")
        self.gate.side_effect = release_gate.UnverifiedBuild("not proven")
        self.refused("not proven", deploy.register_ami, "us-east-1", allow_local_build=True)
        self.gate.assert_called_once_with(self.out, local_build=True, rerun=True)
        self.assertEqual(self.aws.calls, [])

    def test_an_image_that_takes_the_instance_id_as_root_token_is_not_registered(self) -> None:
        old = b"MZ" + bytes(62) + b"version 1.0.1"
        self.write(old)
        with mock.patch.object(deploy, "PINNED_EFI_SHA256", hashlib.sha256(old).hexdigest()):
            self.refused("never prints a .BOOTSTRAP. line", deploy.register_ami, "us-east-1")
        self.assertEqual(self.aws.calls, [])

    def test_a_development_build_is_refused_whatever_its_name(self) -> None:
        dev = bytearray(self.efi)
        dev[artifacts.MARK_AT : artifacts.MARK_AT + 20] = artifacts.MARK[artifacts.DEVELOPMENT]
        self.write(bytes(dev))
        self.refused("development build", deploy.register_ami, "us-east-1", allow_local_build=True)
        self.write(self.efi)
        (self.out / "BOOTAA64.DEV.EFI").write_bytes(bytes(dev))
        self.refused("development build", deploy.register_ami, "us-east-1", allow_local_build=True)
        self.assertEqual(self.aws.calls, [])

    def test_a_snapshot_is_reused_only_with_the_tags_and_the_blocks_of_this_image(self) -> None:
        snap = self.quiet(deploy.register_ami, "us-east-1")["snapshot_id"]
        again = self.quiet(deploy.register_ami, "us-east-1", reuse_snapshot_id=snap)
        self.assertEqual((again["snapshot_id"], self.aws.names().count("start-snapshot")), (snap, 1))
        good_tags, good_blocks = self.aws.snapshots[snap]["Tags"], self.aws.blocks[snap]
        images = len(self.aws.images)

        def tags(**change):
            return [{"Key": t["Key"], "Value": change.get(t["Key"], t["Value"])} for t in good_tags]

        for bad in (tags(EfiSha256="0" * 64), tags(ContentSha256="0" * 64), tags(ManagedBy="someone"), tags(Project="other"), []):
            with self.subTest(tags=bad):
                self.aws.snapshots[snap]["Tags"] = bad
                self.refused("was not made from this image", deploy.register_ami, "us-east-1", reuse_snapshot_id=snap)
        self.aws.snapshots[snap]["Tags"] = good_tags
        for bad in ({**good_blocks, 7: b"another EFI"}, {**good_blocks, 9: b"more"}, {0: b"mbr", 7: self.efi}):
            with self.subTest(blocks=sorted(bad)):
                self.aws.blocks[snap] = bad
                self.refused("of this image|than this image", deploy.register_ami, "us-east-1", reuse_snapshot_id=snap)
        self.aws.blocks[snap] = good_blocks
        self.refused("not one of this account", deploy.register_ami, "us-east-1", reuse_snapshot_id="snap-0badbadbad")
        for change in ({"State": "pending"}, {"VolumeSize": 8}):
            with self.subTest(change=change), mock.patch.dict(self.aws.snapshots[snap], change):
                self.refused("not completed|1 GiB", deploy.register_ami, "us-east-1", reuse_snapshot_id=snap)
        self.assertEqual(len(self.aws.images), images)

    def test_an_upload_that_aws_does_not_hold_as_sent_is_not_registered(self) -> None:
        def lose(what, value):
            if what == "complete-snapshot":
                next(iter(self.aws.blocks.values()))[7] = b"damaged"
            return value

        self.aws.tamper = lose
        self.refused("block 7", deploy.register_ami, "us-east-1")
        self.assertNotIn("register-image", self.aws.names())

    def test_a_snapshot_that_ebs_direct_does_not_know_yet_is_asked_for_again(self) -> None:
        real, waits = self.aws.list_snapshot_blocks, []

        def late(o, args):
            waits.append(1)
            if len(waits) < 4:
                raise RuntimeError("aws ebs list-snapshot-blocks failed: ResourceNotFoundException Reason: SNAPSHOT_NOT_FOUND")
            return real(o, args)

        self.aws.list_snapshot_blocks = late
        self.assertTrue(self.quiet(deploy.register_ami, "us-east-1")["ami_id"])
        self.assertGreater(len(waits), 4)

        def refused(o, args):
            raise RuntimeError("aws ebs list-snapshot-blocks failed: AccessDeniedException")

        self.aws.list_snapshot_blocks = refused
        with self.assertRaisesRegex(RuntimeError, "AccessDenied"):
            self.quiet(deploy.register_ami, "us-east-1")

    def test_an_image_is_used_only_if_it_and_its_snapshot_name_this_efi(self) -> None:
        rec = self.quiet(deploy.register_ami, "us-east-1")
        image, snap = self.aws.images[rec["ami_id"]], self.aws.snapshots[rec["snapshot_id"]]
        deploy.require_lineage("us-east-1", rec["ami_id"], self.sha)
        self.refused("is made from EFI", deploy.require_lineage, "us-east-1", rec["ami_id"], "0" * 64)
        self.refused("not an AMI id", deploy.require_lineage, "us-east-1", "--owners", self.sha)
        self.refused("not one of this account", deploy.require_lineage, "us-east-1", "ami-0badbadbad", self.sha)
        disk = image["BlockDeviceMappings"][0]
        for thing, change in (
            (image, {"Architecture": "x86_64"}), (image, {"BootMode": "legacy-bios"}), (image, {"ImdsSupport": None}), (image, {"Public": True}),
            (image, {"State": "pending"}), (image, {"BlockDeviceMappings": [disk, disk]}), (image, {"Tags": []}), (snap, {"Tags": []}),
        ):
            with self.subTest(change=change), mock.patch.dict(thing, change):
                self.refused("image|snapshot", deploy.require_lineage, "us-east-1", rec["ami_id"], self.sha)

    def test_the_ami_on_record_is_checked_too(self) -> None:
        rec = self.quiet(deploy.register_ami, "us-east-1")
        self.assertEqual(deploy.choose_ami("us-east-1", None, None), (rec["ami_id"], self.sha))
        self.assertIsNone(deploy.choose_ami("eu-west-1", None, None))
        self.refused("--efi-sha256 is required", deploy.choose_ami, "us-east-1", "ami-0badbadbad", None)
        (self.out / "ami.json").write_text(json.dumps({**rec, "efi_sha256": "0" * 64}))
        self.refused("is made from EFI", deploy.choose_ami, "us-east-1", None, None)


class Groups(Base):
    NETS = policy.admin_networks(ADMIN)

    def test_the_world_is_no_operator_network(self) -> None:
        for bad in (["0.0.0.0/0"], ["::/0"], ["0.0.0.0/1", "128.0.0.0/1"], ["10.0.0.0/7"], ["2000::/3"], ["203.0.113.7/24"], ["all"], [""], [], None, ADMIN + ["::/0"]):
            with self.subTest(cidr=bad):
                self.refused("admin-cidr", policy.admin_networks, bad)
        self.assertEqual(policy.admin_networks(["2001:db8::/48", " 10.0.0.0/8"]), ["10.0.0.0/8", "2001:db8::/48"])

    def test_the_command_line_has_no_default_network_vpc_or_subnet(self) -> None:
        full = {"--admin-cidr": ADMIN[0], "--vpc-id": VPC, "--subnet-id": SUBNET}
        for cmd in ("launch", "verify-live"):
            for missing in full:
                argv = [cmd, *(x for k, v in full.items() if k != missing for x in (k, v))]
                with self.subTest(argv=argv), contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
                    deploy.main(argv)
                self.assertIn(missing, err.getvalue())
            with self.subTest(cmd=cmd, world=True), contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(deploy.main([cmd, "--admin-cidr", "0.0.0.0/0", "--vpc-id", VPC, "--subnet-id", SUBNET]), 1)
        self.assertEqual(self.aws.calls, [])

    def test_a_region_is_a_region(self) -> None:
        self.assertEqual([policy.region(r) for r in ("us-east-1", "us-gov-west-1")], ["us-east-1", "us-gov-west-1"])
        for bad in ("", "us-east-1; id", "--profile", "us-east-1\n", "US-EAST-1"):
            with self.subTest(region=bad), self.assertRaises(ValueError):
                policy.region(bad)

    def test_a_new_group_holds_exactly_the_operator_rules_and_is_reused(self) -> None:
        gid = deploy.ensure_admin_group("us-east-1", VPC, self.NETS)
        self.assertEqual(policy._rules_of(self.aws.groups[gid]["IpPermissions"], ""), policy.admin_rules(self.NETS))
        self.assertNotIn("0.0.0.0/0", json.dumps(self.aws.groups))
        self.assertEqual(deploy.ensure_admin_group("us-east-1", VPC, self.NETS), gid)
        self.assertEqual(self.aws.names().count("create-security-group"), 1)
        self.assertNotEqual(deploy.ensure_admin_group("us-east-1", VPC, ["198.51.100.0/24"]), gid)

    def test_a_reused_group_is_checked_rule_by_rule(self) -> None:
        gid = deploy.ensure_admin_group("us-east-1", VPC, self.NETS)
        good = copy.deepcopy(self.aws.groups[gid])
        extra = (
            {"IpProtocol": "tcp", "FromPort": 22, "ToPort": 22, "IpRanges": [{"CidrIp": ADMIN[0]}]},
            {"IpProtocol": "tcp", "FromPort": 443, "ToPort": 443, "IpRanges": [{"CidrIp": "0.0.0.0/0"}]},
            {"IpProtocol": "tcp", "FromPort": 443, "ToPort": 443, "Ipv6Ranges": [{"CidrIpv6": "::/0"}]},
            {"IpProtocol": "-1", "IpRanges": [{"CidrIp": ADMIN[0]}]},
            {"IpProtocol": "tcp", "FromPort": 443, "ToPort": 443, "UserIdGroupPairs": [{"GroupId": "sg-1"}]},
            {"IpProtocol": "tcp", "FromPort": 443, "ToPort": 443, "PrefixListIds": [{"PrefixListId": "pl-1"}]},
        )
        for rule in extra:
            with self.subTest(rule=rule):
                self.aws.groups[gid] = {**good, "IpPermissions": good["IpPermissions"] + [rule]}
                self.refused("also admits|has a rule", deploy.ensure_admin_group, "us-east-1", VPC, self.NETS)
        self.aws.groups[gid] = {**good, "IpPermissions": good["IpPermissions"][1:]}
        self.refused("lacks", deploy.ensure_admin_group, "us-east-1", VPC, self.NETS)
        self.aws.groups[gid] = {**good, "Tags": [{"Key": "Project", "Value": policy.PROJECT_TAG}]}
        self.refused("not made by this tool", deploy.ensure_admin_group, "us-east-1", VPC, self.NETS)
        self.aws.groups = {gid: good, "sg-2": {**good, "GroupId": "sg-2"}}
        self.refused("2 security groups", deploy.ensure_admin_group, "us-east-1", VPC, self.NETS)
        self.assertEqual(self.aws.names().count("authorize-security-group-ingress"), 1)

    def test_the_named_subnet_must_be_in_the_named_vpc_and_public(self) -> None:
        deploy.check_network("us-east-1", VPC, SUBNET)
        self.refused("not in vpc-", deploy.check_network, "us-east-1", "vpc-00000000", SUBNET)
        self.refused("--vpc-id is required", deploy.check_network, "us-east-1", "", SUBNET)
        self.refused("--subnet-id is required", deploy.check_network, "us-east-1", VPC, "")
        self.aws.tables[0]["Routes"][0]["State"] = "blackhole"
        self.refused("internet gateway", deploy.check_network, "us-east-1", VPC, SUBNET)
        self.aws.tables[0]["Routes"][0]["State"] = "active"
        self.aws.tables.append({"VpcId": VPC, "Associations": [{"SubnetId": SUBNET}], "Routes": []})  # its own table wins over the main one
        self.refused("internet gateway", deploy.check_network, "us-east-1", VPC, SUBNET)


class Launch(Base):
    def setUp(self) -> None:
        super().setUp()
        self.quiet(deploy.register_ami, "us-east-1")
        self.aws.calls.clear()
        self.owner = "owner-" + "x" * 40
        self.claimed: list[list[str]] = []

        def claim(endpoint, console, *, store, token_out=None, **_):
            token, spki = adamantctl.parse_bootstrap(console)
            self.assertEqual((endpoint, token, spki), ("https://198.51.100.9", BOOTSTRAP, SPKI))
            self.claimed.append([g["GroupId"] for i in self.aws.instances.values() for g in i["SecurityGroups"]])
            path = token_out or self.tmp / "token"
            path.write_text(self.owner)
            store.set("198.51.100.9:443", spki)
            return {"pin": f"sha256:{spki}", "pin_store": str(store.path), "owner_token_file": str(path)}, self.owner

        self.status = {"os": "Adamant-OS", "mmu_wx_active": True}
        for patch in (
            mock.patch.object(deploy.adamantctl, "claim", side_effect=claim), mock.patch.object(deploy.socket, "create_connection"),
            mock.patch.object(deploy.adamantctl.AdamantAgentClient, "call_tool", lambda *_: self.status),
        ):
            patch.start()
            self.addCleanup(patch.stop)

    def launch(self, **kw) -> dict:
        return self.quiet(deploy.launch_instance, "us-east-1", **{"admin_cidrs": ADMIN, "vpc_id": VPC, "subnet_id": SUBNET, **kw})

    def groups_of(self, instance: str) -> list[str]:
        return [self.aws.groups[g["GroupId"]]["GroupName"] for g in self.aws.instances[instance]["SecurityGroups"]]

    def test_the_machine_is_claimed_before_anybody_else_can_reach_it(self) -> None:
        got = self.launch(public_web=True)
        self.assertEqual(len(self.claimed), 1)
        self.assertEqual([self.aws.groups[g]["GroupName"] for g in self.claimed[0]], [policy.admin_group_name(ADMIN)])
        self.assertEqual(self.groups_of(got["instance_id"]), [policy.admin_group_name(ADMIN), policy.PUBLIC_GROUP])
        private = self.launch()
        self.assertEqual(self.groups_of(private["instance_id"]), [policy.admin_group_name(ADMIN)])
        self.assertEqual(private["reachable_from"], ADMIN)

    def test_no_credential_is_printed_returned_or_put_on_a_command_line(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(deploy.main(["launch", "--admin-cidr", ADMIN[0], "--vpc-id", VPC, "--subnet-id", SUBNET]), 0)
        seen = out.getvalue() + err.getvalue() + json.dumps(self.aws.calls)
        for secret in (self.owner, BOOTSTRAP):
            self.assertNotIn(secret, seen)
        report = json.loads(out.getvalue())
        self.assertEqual(report["pin"], f"sha256:{SPKI}")
        self.assertNotIn("bootstrap_admin_token", report)
        for line in report["next_steps"].values():
            self.assertNotIn("ADAMANT_TOKEN", line)
            self.assertNotIn(report["instance_id"], line)

    def test_a_machine_nobody_could_claim_is_terminated_and_never_public(self) -> None:
        for name, target, what in (
            ("claim", deploy.adamantctl, adamantctl.AdamantSecurityError("refused")), ("wait_ready", deploy, RuntimeError("timed out")),
            ("wait_for_bootstrap", deploy, RuntimeError("no line")), ("wait_ready", deploy, KeyboardInterrupt()),
        ):
            with self.subTest(fails=name), mock.patch.object(target, name, side_effect=what), self.assertRaises(type(what)):
                self.launch(public_web=True)
            self.assertEqual({i["State"]["Name"] for i in self.aws.instances.values()}, {"terminated"})
        self.assertNotIn("modify-instance-attribute", self.aws.names())
        self.assertEqual(adamantctl.PinStore().load(), {})  # AWS hands the address on

    def test_an_instance_that_is_not_the_one_asked_for_is_not_claimed(self) -> None:
        for change in ({"ImageId": "ami-other"}, {"SecurityGroups": [{"GroupId": "sg-default"}]}, {"MetadataOptions": {"HttpTokens": "optional"}}):
            def swap(what, value, change=change):
                if what == "describe-instances":
                    value["Reservations"][0]["Instances"][0].update(change)
                return value

            self.aws.tamper = swap
            with self.subTest(change=change):
                self.refused("instance i-", self.launch)
        self.assertEqual(self.claimed, [])

    def test_a_console_without_the_line_ends_in_a_refusal(self) -> None:
        self.aws.console = "ADAMANT-OS/ARM64\r\n[PORTAL] LIVE\r\n"
        with mock.patch.object(deploy.time, "monotonic", side_effect=iter(range(0, 10**6, 100))):
            self.refused("did not offer itself", self.launch)

    def test_the_wrong_key_after_the_claim_is_not_retried(self) -> None:
        calls = []

        def answer(*_):
            calls.append(1)
            raise adamantctl.AdamantSecurityError("pin mismatch")

        with mock.patch.object(deploy.adamantctl.AdamantAgentClient, "call_tool", answer):
            self.refused("pin mismatch", self.launch)
        self.assertEqual(len(calls), 1)

    def test_an_ami_made_from_another_image_is_not_started(self) -> None:
        old = json.loads((self.out / "ami.json").read_text())
        built = b"MZ" + bytes(62) + b"built today [BOOTSTRAP] token="
        for flag in (True, False):  # a new local build, then a new pin with that release in target/
            self.write(built)
            (self.out / "ami.json").write_text(json.dumps(old))
            pin = self.sha if flag else hashlib.sha256(built).hexdigest()
            with self.subTest(allow_local_build=flag), mock.patch.object(deploy, "PINNED_EFI_SHA256", pin):
                got = self.launch(allow_local_build=flag)
                self.assertEqual(got["efi_sha256"], hashlib.sha256(built).hexdigest())
                self.assertNotEqual(got["ami_id"], old["ami_id"])
        (self.out / "ami.json").write_text(json.dumps(old))
        with mock.patch.object(deploy, "PINNED_EFI_SHA256", "0" * 64):
            self.refused("is not the image pinned", self.launch)
        self.assertEqual(self.launch(ami_id=old["ami_id"], efi_sha256=self.sha)["ami_id"], old["ami_id"])  # named on purpose

    def test_a_claimed_machine_that_cannot_be_opened_is_named(self) -> None:
        def refuse(what, value):
            if what == "modify-instance-attribute":
                raise RuntimeError("aws ec2 modify-instance-attribute failed: refused")
            return value

        self.aws.tamper = refuse
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(deploy.main(["launch", "--public-web", "--admin-cidr", ADMIN[0], "--vpc-id", VPC, "--subnet-id", SUBNET]), 1)
        (instance,) = self.aws.instances
        for what in (instance, "https://198.51.100.9/", str(self.tmp / "token"), "refused"):
            self.assertIn(what, err.getvalue())
        self.assertNotIn(self.owner, err.getvalue())
        self.assertEqual(self.aws.instances[instance]["State"]["Name"], "running")

    def test_aws_may_not_know_a_new_instance_at_once(self) -> None:
        late = iter([True, True])

        def unknown(what, value):
            if what == "describe-instances" and next(late, False):
                raise RuntimeError("aws ec2 describe-instances failed: (InvalidInstanceID.NotFound)")
            return value

        self.aws.tamper = unknown
        self.assertTrue(self.launch()["ok"])

    def test_a_failed_clean_up_does_not_hide_the_reason(self) -> None:
        def broken(what, value):
            if what == "terminate-instances":
                raise RuntimeError("aws ec2 terminate-instances failed: throttled")
            return value

        self.aws.tamper = broken
        with mock.patch.object(deploy.adamantctl, "claim", side_effect=adamantctl.AdamantSecurityError("wrong key")):
            with contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaisesRegex(adamantctl.AdamantSecurityError, "wrong key"):
                deploy.launch_instance("us-east-1", admin_cidrs=ADMIN, vpc_id=VPC, subnet_id=SUBNET)
        self.assertIn("MAY STILL RUN", err.getvalue())
        self.assertEqual(adamantctl.PinStore().load(), {})

    def measured(self, client_run) -> int:
        argv = ["measure.py", "--ami-id", json.loads((self.out / "ami.json").read_text())["ami_id"], "--efi-sha256", self.sha, "--admin-cidr", ADMIN[0],
                "--vpc-id", VPC, "--subnet-id", SUBNET, "--machines", "2", "--reboots", "1", "--requests", "2", "--out", str(self.tmp / "m.json")]
        with mock.patch.object(sys, "argv", argv), mock.patch.object(measure.Client, "run", client_run), mock.patch.object(measure.Client, "prepare"), \
                mock.patch.object(measure.d.safe_run, "run"), contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return measure.main()

    def nothing_is_left(self) -> None:
        self.assertEqual({i["State"]["Name"] for i in self.aws.instances.values()}, {"terminated"})
        self.assertEqual([g["GroupName"] for g in self.aws.groups.values() if "measure" in g["GroupName"] or "10.0.0.4/32" in str(g["IpPermissions"])], [])
        self.assertEqual(adamantctl.PinStore().load(), {})

    def test_measure_uses_the_pinned_owner_connection_and_cleans_up(self) -> None:
        jobs = []

        def run(client, command, data=b"", timeout=0):
            jobs.append(json.loads(data))
            n = len(jobs)
            kind = {"samples_ms": [[1.0, 2.0, 3.0 * n], [1.0, 2.0, 5.0 * n]], "failures": [[1, "connect", "TimeoutError", 5000.0]] if n == 2 else []}
            return json.dumps({"client": {}, "latency": {"k": kind}, "machine_before": {}, "machine_after": {},
                               "reboot": {"trials_seconds": [2.0 * n], "failures": []}}).encode()

        self.assertEqual(self.measured(run), 0)
        self.assertEqual([(j["ip"], j["pin"], j["token"]) for j in jobs], [("10.0.0.4", f"sha256:{SPKI}", self.owner)] * 2)
        self.nothing_is_left()
        text = (self.tmp / "m.json").read_text()
        self.assertNotIn(self.owner, text)
        report = json.loads(text)
        self.assertEqual(report["latency_ms"]["k"]["n"], 4)
        self.assertEqual(report["latency_ms"]["k"]["median"], 8.5)  # of 6, 8, 9 and 13
        self.assertEqual(report["latency_ms"]["k"]["median_of_each_machine"], [7.0, 11.0])
        self.assertEqual(report["latency_ms"]["k"]["failures"], [[1, 1, "connect", "TimeoutError", 5000.0]])
        self.assertEqual(report["reboot_recovery_seconds"]["median"], 3.0)

    def test_measure_cleans_up_after_a_failure(self) -> None:
        def run(client, command, data=b"", timeout=0):
            raise RuntimeError("the client is gone")

        with self.assertRaisesRegex(RuntimeError, "the client is gone"):
            self.measured(run)
        self.nothing_is_left()

    def test_measure_leaves_no_group_when_the_client_does_not_start(self) -> None:
        with mock.patch.object(measure.d, "wait_instance_running", side_effect=RuntimeError("no such luck")), self.assertRaisesRegex(RuntimeError, "no such luck"):
            self.measured(None)
        self.nothing_is_left()


class GoodMachine:
    """Answers as an owned machine should. `lie` changes one kind of answer."""

    pin_sha256, base, host = SPKI, "https://198.51.100.9", "198.51.100.9"

    def __init__(self, token: str, world: dict):
        self.token, self.w = token, world

    def tls_info(self):
        return {"tls_version": self.w.get("tls", "TLSv1.3"), "spki_sha256": self.w.get("spki", SPKI)}

    def metrics(self):
        return "adamant_tls13_handshakes_total 4\n"

    def acp_frame(self, opcode, **_):
        if opcode == 3:
            self.w["kv_staged"] = True
        return {"ok": True, "status": 200}

    def _request(self, method, path, body=None, *_):
        w = self.w
        if path.startswith("/api/inventory"):
            w["stock"] -= int(path.split("=")[1])
            return 200, {}, json.dumps({"result": w["stock"]}).encode()
        return 200, {"strict-transport-security": "max-age=31536000"}, w["files"].get("/index.html" if path == "/" else path, "").encode()

    def publish(self):
        self.w["files"].update(self.w["drafts"])
        self.w["drafts"].clear()

    def call_tool(self, name, args=None):
        w, args, name = self.w, args or {}, name.removeprefix("adamant_")
        denied = {"ok": False, "status": 404, "_is_error": True}
        if self.token != "owner" and (self.token != "cap_web" or w["revoked"]):
            return {"ok": False, "rpc_error": {"code": -32001}}
        if self.token == "cap_web" and name in ("kv_scan", "system_power"):
            return denied
        if name == "commit":  # like snapshot_restore, it answers with the status, which has no "ok"
            w["kv_staged"] = False
            self.publish()
            return {"os": "Adamant-OS", "durable": True, "_is_error": False}
        if name == "status":
            return {"os": "Adamant-OS", "mmu_wx_active": True, "crypto_post_ok": True, "nvme_ready": True, "tls13_handshakes": 1 if w["rebooted"] else 9,
                    "service_handlers": [f"{i:064x}" for i in range(7)], "instance_id": "i-secret"}
        if name == "factotum":
            op = args["op"]
            if op == "mint_cap":
                return {"ok": True, "token": "cap_web"}
            if op == "revoke_all":
                w["revoked"] = True
            if op == "export_private_key":
                return {"ok": False, "status": 403, "_is_error": True}
            return {"ok": True, "ed25519_pub": "00" * 32, "domain": "ADAMANT-ATTEST-v1", "signature": "00" * 64}
        if name == "put_file" and args["commit"] and self.token == "cap_web" and w["kv_staged"]:
            return {"ok": False, "error": "uncommitted_changes_outside_scope", "status": 403, "_is_error": True}
        if name == "put_file":
            w["drafts"][args["path"]] = args["content"]
            if args["commit"]:
                self.publish()
            return {"ok": True, "committed": args["commit"]}
        if name == "rollback":
            n = len(w["drafts"])
            w["drafts"].clear()
            return {"ok": True, "rolled_back": True, "dropped": n}
        if name == "service_deploy":
            return {"ok": args["module_sha256"] == f"{6:064x}"}
        if name == "snapshot_create":
            w["snap"] = dict(w["files"])
        if name == "snapshot_restore":
            w["files"] = dict(w["snap"])
            return {"os": "Adamant-OS", "durable": True, "_is_error": False}
        if name == "ns_walk":
            return {"ok": False, "status": 405, "_is_error": True} if args.get("op") == "write" else {"ok": True, "content": w["snap"]["/index.html"]}
        if name == "system_power":  # commits first, so a draft that was left behind would be published
            self.publish()
            w["rebooted"] = True
        return {"ok": True, "total_entries": 12}


class BadMachine(GoodMachine):
    """Refuses nothing, keeps nothing, and answers every question with something else."""

    def tls_info(self):
        return {"tls_version": "TLSv1.2", "spki_sha256": "0" * 64}

    def metrics(self):
        return ""

    def acp_frame(self, opcode, **_):
        return {"ok": False, "status": 500}

    def _request(self, *_):
        return 200, {}, b'{"result":0}'

    def call_tool(self, name, args=None):
        if name == "adamant_factotum" and args["op"] == "mint_cap":
            return {"token": "cap_x"}
        if name in ("adamant_put_file", "adamant_service_deploy", "adamant_snapshot_create", "adamant_snapshot_restore"):
            return {"ok": False}
        if name == "adamant_status":
            return {"os": "Adamant-OS", "service_handlers": ["00"] * 7}
        return {"ok": True}


class Qualify(Base):
    def world(self, **change) -> dict:
        return {"files": {}, "drafts": {}, "stock": 500, "revoked": False, "rebooted": False, "snap": {}, "kv_staged": False, **change}

    def run_checks(self, machine, world) -> deploy.Checks:
        checks, cli = deploy.Checks(), machine("owner", world)
        with mock.patch.object(deploy, "verify_ed25519_openssl", return_value=True):
            deploy.qualify_before_reboot(cli, lambda token: machine(token, world), checks)
        deploy.qualify_after_reboot(cli, checks)
        return checks

    def test_a_good_machine_passes_and_every_check_can_fail(self) -> None:
        good = self.run_checks(GoodMachine, self.world())
        self.assertEqual(good.failed(), [], good.results)
        bad = self.run_checks(BadMachine, self.world())
        self.assertEqual(sorted(bad.failed()), sorted(good.results), "a check that cannot fail attests nothing")

    def test_an_attestation_without_its_label_or_with_a_wrong_signature_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            key, pub, msg = (Path(tmp) / n for n in ("key", "pub", "msg"))
            ssl = adamantctl._find_openssl()
            safe_run.run([ssl, "genpkey", "-algorithm", "ed25519", "-out", str(key)], timeout=30, check=True)
            safe_run.run([ssl, "pkey", "-in", str(key), "-pubout", "-outform", "DER", "-out", str(pub)], timeout=30, check=True)

            def sign(data: bytes) -> str:
                msg.write_bytes(data)
                return safe_run.run([ssl, "pkeyutl", "-sign", "-inkey", str(key), "-rawin", "-in", str(msg)], timeout=30, check=True).stdout.hex()

            raw, chal = pub.read_bytes()[-32:], b"challenge"
            label = {"domain": "ADAMANT-ATTEST-v1"}
            framed = sign(b"ADAMANT-ATTEST-v1\0" + len(chal).to_bytes(4, "little") + chal)
            self.assertTrue(deploy.attestation_ok(raw, chal, {**label, "signature": framed}))
            self.assertFalse(deploy.attestation_ok(raw, b"other", {**label, "signature": framed}))
            self.assertFalse(deploy.attestation_ok(raw, chal, {"signature": framed}))
            self.assertFalse(deploy.attestation_ok(raw, chal, {**label, "signature": sign(chal)}))

    def live(self, machine, world=None) -> tuple[dict | None, dict]:
        self.quiet(deploy.register_ami, "us-east-1")
        world = world or self.world()
        self.aws.console = CONSOLE + "addr=198.51.100.9 cap_0011223344556677_" + "ab" * 16 + "\r\n"

        def claim(region, iid, ip, token_out=None):
            adamantctl.PinStore().set(f"{ip}:443", SPKI)
            return machine("owner", world), {"pin": f"sha256:{SPKI}", "owner_token_file": str(token_out)}

        result = None
        with mock.patch.object(deploy, "claim_instance", claim), mock.patch.object(deploy, "verify_ed25519_openssl", return_value=True), \
                mock.patch.object(deploy, "port_state", lambda ip, port: world.get(port, "open" if port != 22 else "no answer")), \
                mock.patch.object(deploy.adamantctl, "AdamantAgentClient", lambda base, token, **_: machine(token, world)), \
                mock.patch.object(deploy.time, "monotonic", side_effect=iter(range(0, 10**6, 10))):
            try:
                result = self.quiet(deploy.verify_live, "us-east-1", admin_cidrs=ADMIN, vpc_id=VPC, subnet_id=SUBNET)
            except RuntimeError as exc:
                self.error = str(exc)
        path = self.out / "live_qualification.json"
        return result, json.loads(path.read_text()) if path.exists() else {}

    def test_the_report_holds_observations_and_no_secret(self) -> None:
        result, saved = self.live(GoodMachine)
        self.assertTrue(result and result["qualified"] and saved == result)
        self.assertEqual(saved["efi_sha256"], self.sha)
        self.assertTrue(all(set(c) == {"passed", "observed"} for c in saved["checks"].values()))
        for secret in (BOOTSTRAP, "198.51.100.9", "i-0000", "i-secret", "ab" * 16):
            self.assertNotIn(secret, json.dumps(saved))
        self.assertEqual({i["State"]["Name"] for i in self.aws.instances.values()}, {"terminated"})
        self.assertEqual(adamantctl.PinStore().load(), {})

    def test_an_image_from_before_the_last_rebuild_is_not_the_one_qualified(self) -> None:
        self.quiet(deploy.register_ami, "us-east-1")
        rebuilt = self.out / "BOOTAA64.EFI"
        rebuilt.write_bytes(rebuilt.read_bytes() + b"another build")
        where = {"admin_cidrs": ADMIN, "vpc_id": VPC, "subnet_id": SUBNET}
        self.refused("run register-ami", deploy.verify_live, "us-east-1", **where, allow_local_build=True)
        with mock.patch.object(deploy, "PINNED_EFI_SHA256", "0" * 64):
            self.refused("run register-ami", deploy.verify_live, "us-east-1", **where)
        self.assertEqual(self.aws.instances, {}, "an instance was started")

    def test_an_open_ssh_port_fails_the_qualification(self) -> None:
        result, saved = self.live(GoodMachine, self.world(**{}) | {22: "open"})
        self.assertIsNone(result)
        self.assertEqual((saved["qualified"], saved["failed"]), (False, ["no_ssh_port"]))
        self.assertIn("no_ssh_port", self.error)

    def test_a_machine_that_never_restarts_is_not_qualified_and_is_terminated(self) -> None:
        result, saved = self.live(BadMachine)
        self.assertEqual((result, saved), (None, {}))
        self.assertIn("has not restarted", self.error)
        self.assertEqual({i["State"]["Name"] for i in self.aws.instances.values()}, {"terminated"})


class Child(unittest.TestCase):
    """The real aws_json with a program called aws that misbehaves."""

    def aws(self, script: str, timeout: float = 20.0):
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "aws"
            exe.write_text("#!/bin/sh\n" + script)
            exe.chmod(0o755)
            with mock.patch.dict(os.environ, {"PATH": f"{tmp}:/usr/bin:/bin", "ADAMANT_TOKEN": "owner-secret"}), mock.patch.object(deploy, "AWS_TIMEOUT", timeout):
                return deploy.aws_json(["ec2", "run-instances", "--user-data", "argument-secret"], "us-east-1")

    def test_a_failure_names_the_call_and_no_argument(self) -> None:
        with self.assertRaises(RuntimeError) as caught:
            self.aws("echo 'UnauthorizedOperation token=console-secret' >&2; exit 254")
        text = str(caught.exception)
        self.assertIn("ec2 run-instances", text)
        self.assertIn("UnauthorizedOperation", text)
        self.assertNotIn("argument-secret", text)
        self.assertNotIn("console-secret", text)

    def test_a_call_that_hangs_ends(self) -> None:
        with self.assertRaises(safe_run.ChildTimeout):
            self.aws("sleep 60", 0.3)

    def test_the_owner_token_is_not_in_the_environment_of_the_cli(self) -> None:
        self.assertEqual(self.aws('printf \'{"t":"%s"}\' "$ADAMANT_TOKEN"'), {"t": ""})


if __name__ == "__main__":
    unittest.main()
