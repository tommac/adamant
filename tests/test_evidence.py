#!/usr/bin/env python3
"""Corrupted, stale, swapped and missing proof evidence against proof/evidence.py and proof/bfc.py (standard library only).

A small module is encoded here from the format description, so no BAIFAI host is needed.

    python3 tests/test_evidence.py
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import struct
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "proof"))

import bfc  # noqa: E402
import evidence  # noqa: E402

COMPILER = "c" * 64
SOURCE = """; a policy in the kernel's style
fn low_byte 1:
  (bits $0 0 8)

fn admit 3:
  (let ((ok (== (@low_byte $0) 7))
        (big (> $1 -5)))
    (sel ok (sel big 200 403) (putbits $2 8 4 1)))

fn answer 0: 42

test admits:
  (do (assert (== (@admit 7 0 0) 200))
      (assert (== (@admit 7 -9 0) 403)))
"""


def uleb(n: int) -> bytes:
    out = bytearray()
    while True:
        out.append(n & 127 | (128 if n > 127 else 0))
        n >>= 7
        if not n:
            return bytes(out)


def sleb(n: int) -> bytes:
    out = bytearray()
    while True:
        b, n = n & 127, n >> 7
        done = (n == 0 and not b & 64) or (n == -1 and b & 64)
        out.append(b | (0 if done else 128))
        if done:
            return bytes(out)


def operand(v: object) -> bytes:
    if type(v) is bool:
        return bytes((2 if v else 1,))
    if type(v) is int:
        return b"\3" + sleb(v)
    return (b"\4" if v[0] == "$" else b"\7") + uleb(int(v[1:]))


CODE = {name: code for code, name in evidence.OPCODES.items()} | {"add": 0x10, "div": 0x13}


class Module:
    """nodes: {id: node}, certificates: [(id, dict)]; `encode` writes whatever is in them, right or wrong."""

    def __init__(self, source: str = SOURCE):
        functions, _ = bfc.lower(source)
        self.nodes: dict[str, dict] = {}
        self.aliases: dict[str, str] = {}
        pending = dict(functions)
        while pending:
            for name, fn in list(pending.items()):
                rows = fn["body"]["b"][0]["i"]
                if all(r[2][1:] in self.aliases for r in rows if r[1] == "call"):
                    node = {
                        "in": fn["in"], "out": "i64", "ret": fn["body"]["b"][0]["t"][1],
                        "rows": [[r[0], "call", "#" + self.aliases[r[2][1:]], *r[3:]] if r[1] == "call" else r for r in rows],
                    }
                    ident = evidence.node_id(node)
                    self.nodes[ident], self.aliases[name] = node, ident
                    del pending[name]
        self.certificates = [(i, {"solver": "native-dbm-zone", "status": "proven", "tier": 1}) for i in sorted(self.nodes)]
        self.flags = 6

    def payload(self) -> bytes:
        names = sorted(self.aliases)
        out = [struct.pack("<I", 2), uleb(9), b"anonymous", b"\2\1\2", uleb(len(names))]
        out += [uleb(len(n)) + n.encode() for n in names]
        out += [b"\0", uleb(len(self.nodes))]
        for ident, fn in sorted(self.nodes.items()):
            body = [b"\0", uleb(len(fn["in"])), b"\1" * len(fn["in"]), b"\1", b"\0\0\0\0\0\1\1\0\0", uleb(len(fn["rows"]))]
            for dst, op, *args in fn["rows"]:
                if op == "call":
                    body += [uleb(dst), b"\x60\0", bytes.fromhex(args[0][1:]), uleb(len(args) - 1), *map(operand, args[1:])]
                else:
                    body += [uleb(dst), bytes((CODE[op],)), *map(operand, args)]
            body += [b"\0", operand(fn["ret"]), b"\0"]
            raw = b"".join(body)
            out += [bytes.fromhex(ident), struct.pack("<I", len(raw)), raw]
        out += [uleb(len(names)), *(uleb(i) + bytes.fromhex(self.aliases[n]) for i, n in enumerate(names))]
        return b"".join(out)

    def encode(self) -> bytes:
        certs = [uleb(len(self.certificates))]
        for ident, cert in self.certificates:
            raw = cert if isinstance(cert, bytes) else json.dumps(cert).encode()
            certs += [bytes.fromhex(ident), uleb(len(raw)), raw]
        return wrap(self.payload() + b"".join(certs), self.flags)

    def report(self) -> dict:
        n, pid = len(self.nodes), evidence.program_id(list(self.nodes), self.aliases)
        guest = wrap(self.payload(), 0)
        names = {i: a for a, i in self.aliases.items()}
        return {
            "aliases": n, "cache": {"hits": 0, "invalidated": 0, "misses": n}, "diagnostics": [], "holes": [], "nodes": n,
            "guest": {
                "bf_bytes": len(guest), "sha256": hashlib.sha256(guest).hexdigest(), "compiler_sha256": COMPILER, "cross_checked": True,
                "nodes": n, "partial": False, "program_id": pid, "success": True,
            },
            "program_id": pid, "status": "complete", "success": True, "total_proven": True,
            "verification": [{"alias": names[i], "certificate": c, "node_id": i, "smt2_available": True} for i, c in self.certificates],
        }


def wrap(payload: bytes, flags: int) -> bytes:
    return b"BAIFAI\0\2" + struct.pack("<HHI", flags, 0, len(payload)) + hashlib.sha256(payload).digest() + payload


class Evidence(unittest.TestCase):
    def setUp(self):
        self.m = Module()
        self.report = self.m.report()

    def check(self, source: str = SOURCE, data: bytes | None = None, report: object = None, cacheless: bool = False):
        raw = report if isinstance(report, (str, bytes)) else json.dumps(self.report if report is None else report)
        return evidence.check(source, self.m.encode() if data is None else data, raw, guest_compiler_sha256=COMPILER, cacheless=cacheless)

    def refused(self, why: str, **kw) -> None:
        with self.assertRaisesRegex(evidence.EvidenceError, why):
            self.check(**kw)

    def test_good_evidence_is_accepted_and_bound(self):
        ir, record = self.check()
        self.assertEqual({d["bind"] for d in ir["declarations"]}, {"low_byte", "admit", "answer"})
        for source in (SOURCE, "\n\n".join(reversed(SOURCE.strip().split("\n\n"))) + "\n"):       # both lowerings go by the source, whatever order the module has
            self.assertEqual([d["bind"] for d in self.check(source=source)[0]["declarations"]], list(evidence.bfc.lower(source)[0]))
        self.assertEqual(record["functions"], 3)
        self.assertEqual(record["source_sha256"], hashlib.sha256(SOURCE.encode()).hexdigest())
        self.assertEqual(record["module_sha256"], hashlib.sha256(self.m.encode()).hexdigest())

    # -- certificates --------------------------------------------------------------------------------
    def test_a_missing_certificate(self):
        del self.m.certificates[1]
        self.refused("not every function has a certificate")

    def test_a_certificate_for_another_function(self):
        self.m.certificates[2] = ("f" * 64, self.m.certificates[2][1])
        self.refused("not every function has a certificate")

    def test_a_repeated_certificate(self):
        self.m.certificates[1] = self.m.certificates[0]
        self.refused("one is repeated")

    def test_certificates_that_do_not_say_proven(self):
        good = self.m.certificates[0][1]
        for change, why in (
            ({"status": "refuted"}, "not proven"), ({"status": "unknown"}, "not proven"), ({"status": True}, "not proven"),
            ({"tier": 2}, "tier"), ({"tier": True}, "tier"), ({"tier": "1"}, "tier"),
            ({"solver": "native-adversary"}, "unknown solver"), ({"solver": "native-adversary+tactic.tuple_bound_sampling"}, "unknown solver"),
            ({"solver": ""}, "unknown solver"), ({"solver": None}, "unknown solver"), ({"note": "trust me"}, "unexpected certificate fields"),
        ):
            with self.subTest(change=change):
                self.m.certificates[0] = (self.m.certificates[0][0], {**good, **change})
                self.report = self.m.report()
                self.refused(why)
        self.m.certificates[0] = (self.m.certificates[0][0], {"status": "proven"})
        self.refused("unexpected certificate fields")

    def test_malformed_certificate_json(self):
        for raw in (b"", b"proven", b"[]", b"\xff", b'{"status":"refuted","status":"proven","tier":1,"solver":"native-dbm-zone"}', b'{"tier":NaN}'):
            with self.subTest(raw=raw):
                self.m.certificates[0] = (self.m.certificates[0][0], raw)
                self.refused("malformed JSON|expected a JSON object|repeats a key|in JSON")

    # -- the module -------------------------------------------------------------------------------------
    def test_a_changed_function_under_an_old_id(self):
        ident = self.m.aliases["admit"]
        node = copy.deepcopy(self.m.nodes[ident])
        node["rows"][-1][2:] = [node["rows"][-1][2], 200, 200]
        self.m.nodes[ident] = node
        self.refused("does not have the content its id names")

    def test_swapped_names(self):
        a = self.m.aliases
        a["admit"], a["answer"] = a["answer"], a["admit"]
        self.report = self.m.report()
        self.refused("not what the source text says|bad call")

    def test_operations_that_can_trap(self):
        for op in ("add", "div"):
            m = Module()
            ident = m.aliases.pop("low_byte")
            node = m.nodes.pop(ident)
            node["rows"][0][1] = op
            with self.subTest(op=op), self.assertRaisesRegex((evidence.EvidenceError, KeyError), "not a total operation|add|div"):
                m.aliases["low_byte"] = "0" * 64
                m.nodes["0" * 64] = node
                evidence.read_module(m.encode())

    def test_partial_or_unproven_flags(self):
        for flags in (0, 2, 4, 7, 14):
            self.m.flags = flags
            self.refused("partial, or is not marked as proven")

    def test_truncated_extended_and_corrupted_files(self):
        data = self.m.encode()
        for bad in (b"", data[:40], data[:-1], data + b"\0", data[:60] + bytes((data[60] ^ 1,)) + data[61:]):
            self.refused("not a BAIFAI v2 module|own digest is wrong", data=bad)
        self.refused("bytes after the certificates", data=wrap(data[48:] + b"\0", 6))
        for cut in range(4, len(data) - 48, 7):
            with self.assertRaises(evidence.EvidenceError):
                evidence.read_module(wrap(data[48 : 48 + cut], 6))

    def test_every_single_byte_change_is_noticed(self):
        payload = self.m.encode()[48:]
        for i in range(len(payload)):
            changed = wrap(payload[:i] + bytes((payload[i] ^ 0x41,)) + payload[i + 1 :], 6)
            with self.subTest(byte=i), self.assertRaises(evidence.EvidenceError):
                self.check(data=changed)

    # -- the report -------------------------------------------------------------------------------------
    def test_a_stale_report(self):
        old = Module(SOURCE.replace("-5", "-6")).report()
        self.refused("program id", report=old)

    def test_a_proof_from_the_cache(self):
        self.report["cache"] = {"hits": 3, "invalidated": 0, "misses": 0}
        self.refused("came from a cache")
        self.report["cache"] = {"hits": 1, "invalidated": 0, "misses": 2}
        self.refused("came from a cache")
        del self.report["cache"]
        self.refused("came from a cache")

    def test_a_host_without_a_proof_cache_states_none(self):
        """Only a listed host that keeps no cache may leave it out; a cache that is stated must still be empty."""
        del self.report["cache"]
        self.check(cacheless=True)
        self.report["cache"] = {"hits": 1, "invalidated": 0, "misses": 2}
        with self.assertRaisesRegex(evidence.EvidenceError, "came from a cache"):
            self.check(cacheless=True)

    def test_booleans_are_not_enough(self):
        for path, value, why in (
            (("success",), False, "success"), (("total_proven",), 1, "total_proven"), (("total_proven",), "true", "total_proven"),
            (("guest", "cross_checked"), False, "cross_checked"), (("guest", "partial"), True, "partial"), (("status",), "partial", "partial"),
            (("holes",), ["x"], "holes"), (("nodes",), 2, "counts"), (("nodes",), True, "counts"), (("guest", "sha256"), "0" * 64, "digest"),
            (("guest", "compiler_sha256"), "0" * 64, "another guest compiler"), (("verification",), [], "one certificate per function"),
        ):
            with self.subTest(path=path, value=value):
                report = copy.deepcopy(self.report)
                at = report
                for key in path[:-1]:
                    at = at[key]
                at[path[-1]] = value
                self.refused(why, report=report)

    def test_certificates_of_the_report_and_the_module_must_agree(self):
        v = self.report["verification"]
        v[0]["certificate"] = {**v[0]["certificate"], "solver": "native-total-ssa-composition"}
        self.refused("different certificates")
        self.report = self.m.report()
        v = self.report["verification"]
        v[0]["alias"], v[1]["alias"] = v[1]["alias"], v[0]["alias"]
        self.refused("belongs to another function")
        self.report = self.m.report()
        self.report["verification"][0] = self.report["verification"][1]
        self.refused("repeated function")

    def test_malformed_reports(self):
        for raw in ("", "{", "[]", '{"success":true,"success":true}', "null"):
            self.refused("malformed JSON|expected a JSON object|repeats a key", report=raw)

    # -- the source --------------------------------------------------------------------------------------
    def test_source_and_module_must_say_the_same(self):
        for old, new in (("== (@low", "!= (@low"), ("-5", "-6"), ("0 8)", "0 9)"), ("$2 8 4 1", "$2 8 4 0"), ("ok (sel big 200 403)", "ok (sel big 403 200)")):
            with self.subTest(new=new):
                self.assertIn(old, SOURCE)
                self.refused("not what the source text says", source=SOURCE.replace(old, new, 1))
        self.refused("different functions", source=SOURCE + "\nfn extra 0: 1\n")


class FrontEnd(unittest.TestCase):
    def test_unsupported_source_is_an_error(self):
        for text in (
            "fn f 5: 1", "fn F 1: 1", "fn f 1: (+ $0 1)", "fn f 1: (/ $0 2)", "fn f 1: $1", "fn f 0: x", "fn f 0: (sel 1 2 3)", "fn f 0: true",
            "fn f 0: (== 1 1)", "fn f 0: 9223372036854775808", "fn f 0: (bits 1 60 5)", "fn f 0: (@g)", "fn f 0: (1", "fn f 0: 1)", "fn f 0: 1 2",
            "fn f 0: 1\nfn f 0: 2", "type T = i64", "fn f 1 io: 1", "x\nfn f 0: 1", 'fn f 0: "s"', "test t: (do 1)",
        ):
            with self.subTest(text=text), self.assertRaises(bfc.SourceError):
                bfc.lower(text)

    def test_a_failing_assertion_is_reported(self):
        functions, tests = bfc.lower(SOURCE)
        self.assertEqual(bfc.run_tests(functions, tests), ["admits"])
        functions, tests = bfc.lower(SOURCE.replace("0) 200", "0) 201"))
        with self.assertRaisesRegex(bfc.SourceError, "test admits: assertion"):
            bfc.run_tests(functions, tests)

    def test_checked_arithmetic_only_in_tests_and_overflow_fails(self):
        for op, a, b, want in (("+", 2, 3, 5), ("-", 2, 3, -1), ("*", -2, 3, -6)):
            functions, tests = bfc.lower(f"test t: (assert (== ({op} {a} {b}) {want}))")
            self.assertEqual(bfc.run_tests(functions, tests), ["t"])
            with self.assertRaisesRegex(bfc.SourceError, "unsupported form"):
                bfc.lower(f"fn f 2: ({op} $0 $1)")
        top = (1 << 63) - 1
        for text in (f"(+ {top} 1)", f"(- {-top - 1} 1)", f"(* {top} 2)"):
            functions, tests = bfc.lower(f"test t: (assert (!= {text} 7))")
            with self.assertRaisesRegex(bfc.SourceError, "overflow"):
                bfc.run_tests(functions, tests)

    def test_arithmetic_wraps_and_compares_as_signed(self):
        functions, _ = bfc.lower(
            "fn w 2: (w+ $0 $1)\nfn s 2: (>> $0 $1)\nfn u 2: (>>> $0 $1)\nfn l 2: (<< $0 $1)\nfn n 2: (b2i (newer $0 $1 32))\nfn c 1: (clamp $0 -2 9)\nfn b 1: (bits $0 0 64)"
        )
        top = 1 << 63
        for name, args, want in (
            ("w", (top - 1, 1), -top), ("s", (-8, 1), -4), ("s", (-8, 65), -4), ("u", (-1, 1), top - 1), ("l", (1, 63), -top), ("l", (1, 64), 1),
            ("n", (1, 0xFFFFFFFF), 1), ("n", (0, 1 << 31), 0), ("c", (-3,), -2), ("c", (10,), 9), ("c", (5,), 5), ("b", (-1,), -1),
        ):
            self.assertEqual(bfc.call(functions, name, *args), want, (name, args))


if __name__ == "__main__":
    unittest.main(verbosity=2)
