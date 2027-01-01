"""Repository fixture checks only. BAIFAI makes the comparison. No target code or promotion rights."""
import copy
import hashlib
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
EV = ROOT / "evolution"
POLICY = "3b181a4ad9f1c7ca4a2cff6f772af5704ed844bd74ec90956b2a5dee476b5683"
BASE_IMAGE = "360ecd44e0f28a41eb00236b26c4cefe99e615ec75c31142e9f55821dbbc4a04"
IDS = {"identity-after-reboot", "revocation-after-restore", "sibling-privacy",
       "journal-and-acknowledgment", "allocation-conservation", "stale-writer-after-handoff",
       "pending-reservation-after-revocation", "changed-argument", "receiver-deduplication",
       "uncertain-order-on-lost-ack", "shared-order", "sibling-branch-invisibility",
       "reject-stale-adoption", "atomic-recovery", "inventory-handoff"}


class EvolutionTests(unittest.TestCase):
    def setUp(self):
        self.ledger = json.loads((EV / "ledger.json").read_text())

    def check_fixture(self, data):
        self.assertEqual(data["schema"], "adamant.evolution/1")
        self.assertEqual(data["authority"], "unsigned_planning_only")
        self.assertEqual(data["baseline"]["efi_sha256"], BASE_IMAGE)
        policy = data["policy"]
        self.assertEqual(policy["repository"], "tommac/baifai")
        self.assertEqual(policy["sha256"], POLICY)
        self.assertEqual(policy["additional_checks"], "evolution/os_review.bfc")
        self.assertEqual(policy["wrapper_sha256"], hashlib.sha256((EV / "os_review.bfc").read_bytes()).hexdigest())
        self.assertEqual(policy["max_open_needs"], 3)
        self.assertLessEqual(len(data["needs"]), 3)
        issues = data["needs"] + data["closed"]
        self.assertEqual(len({n["id"] for n in issues}), len(issues))
        known = {e["id"] for e in json.loads((EV / "feedback.json").read_text())["entries"]}
        for n in issues:
            for field in ("id", "metric", "scope", "evidence", "bound_reason", "change"):
                self.assertTrue(n[field].strip())
            self.assertIn(n["harm"], (1, 2, 3))
            self.assertIs(type(n["lower_is_better"]), bool)
            self.assertIs(type(n["bound"]), int)
            self.assertGreaterEqual(n["bound"], 0)
            self.assertIs(type(n["noise_ppm"]), int)
            self.assertTrue(0 <= n["noise_ppm"] < 1000000)
            if "language" in n.get("waits_on", {}):
                self.assertIn(n["waits_on"]["language"], known)
        by_id = {n["id"]: n for n in issues}
        for name in ("task-recovery", "native-origin"):
            self.assertIn(name, by_id)
            self.assertEqual(by_id[name]["bound"], 0)
            self.assertIs(by_id[name]["lower_is_better"], True)
        self.assertEqual(by_id["native-origin"]["metric"], "non_baifai_executable_bytes")
        groups = by_id["task-recovery"]["required_cases"]
        cases = [case for stage in ("M1", "M2", "M3", "M4") for case in groups[stage]]
        self.assertEqual(len(cases), len(set(cases)))
        self.assertTrue(IDS.issubset(cases))
        ids = set()
        for i, entry in enumerate(data["generations"], 1):
            self.assertEqual(entry["n"], i)
            self.assertIn(entry["need"], by_id)
            self.assertTrue(entry["reason"].strip())
            self.assertIn(entry["decision"], ("reject", "inconclusive", "accept", "rollback"))
            for field in ("parent", "candidate", "policy", "workload", "evidence"):
                self.assertRegex(entry[field], r"^[0-9a-f]{64}\Z")
            self.assertNotIn(entry["evidence"], ids)
            ids.add(entry["evidence"])
            if entry["decision"] == "accept":
                self.assertIs(entry["independent_replay"], True)
                self.assertIs(entry["rollback_tested"], True)
                self.assertIn(entry["result"], ("need_met", "improved_need_still_open"))
        for closed in data["closed"]:
            self.assertTrue(any(e["n"] == closed["generation"] and e["need"] == closed["id"]
                                and e["decision"] == "accept" and e["result"] == "need_met"
                                for e in data["generations"]))

    def test_ledger(self):
        self.check_fixture(self.ledger)

    def test_bad_pin_and_changed_authority(self):
        for key, value in (("sha256", "0" * 64), ("max_open_needs", 4)):
            changed = copy.deepcopy(self.ledger)
            changed["policy"][key] = value
            with self.assertRaises(AssertionError):
                self.check_fixture(changed)
        self.ledger["authority"] = "approved"
        with self.assertRaises(AssertionError):
            self.check_fixture(self.ledger)

    def test_lost_control(self):
        issues = self.ledger["needs"] + self.ledger["closed"]
        item = next(n for n in issues if n["id"] == "task-recovery")
        item["required_cases"]["M2"].remove("pending-reservation-after-revocation")
        with self.assertRaises(AssertionError):
            self.check_fixture(self.ledger)

    def test_missing_independent_replay(self):
        history = self.ledger["generations"]
        history.append(dict(n=len(history)+1, need="task-recovery", reason="fixture", decision="accept",
                            parent="1"*64, candidate="2"*64, policy="3"*64, workload="4"*64, evidence="5"*64,
                            independent_replay=False, rollback_tested=True, result="need_met"))
        with self.assertRaises(AssertionError):
            self.check_fixture(self.ledger)


if __name__ == "__main__":
    unittest.main()
