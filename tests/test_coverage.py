#!/usr/bin/env python3
"""Tests for proof/coverage.py on the image in target/, and for the encoder of the self-reassembly records.

    python3 tests/test_coverage.py
"""
from __future__ import annotations

import json
from pathlib import Path
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "proof")]

import coverage  # noqa: E402
import validate  # noqa: E402

OUT = ROOT / "target/adamant"


class Decoding(unittest.TestCase):
    def test_branch_targets(self):
        for word, want in (
            (0x14000001, 0x1004), (0x17FFFFFF, 0xFFC), (0x94000002, 0x1008), (0x54000040, 0x1008), (0xB4000040, 0x1008),
            (0x35FFFFE1, 0xFFC), (0x36000040, 0x1008), (0xB7FFFFE1, 0xFFC), (0xD65F03C0, None), (0xD63F0180, None), (0xAA0003E9, None),
        ):
            self.assertEqual(coverage.branch_target(word, 0x1000), want, hex(word))

    def test_formed_addresses(self):
        # adrp x12, +0x2000 ; add x12, x12, #0x84      adr x3, +8
        words = [0xD000000C, 0x9102118C, 0x10000043]
        self.assertEqual(coverage.addresses_formed(words, 0x1000), [(0x1000, 0x3084), (0x1008, 0x1010)])

    def test_unknown_records_are_refused(self):
        for record in (0, 23 << 26, 63 << 26, 8 << 26 | 1, 1 << 26 | 4096, 12 << 26 | 14):
            with self.assertRaises(coverage.CoverageError):
                coverage.encode_record(record, 0)


class ThisImage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            cls.elf, cls.image = (OUT / "adamant.elf").read_bytes(), (OUT / "adamant.bin").read_bytes()
            cls.module = json.loads((OUT / "adamant.bf2.json").read_text())
        except OSError:
            raise unittest.SkipTest("nothing built in target/ (tools/build.py)") from None
        cls.record = coverage.compute(cls.elf, cls.image, cls.module, lean_checked=True)
        _, symbols = coverage.read_elf(cls.elf)
        cls.at = {name: addr for addr, _, name in symbols}
        cls.first = validate.linked_text(cls.elf, cls.image)[2]

    def patched(self, edits: dict[int, int]) -> tuple[bytes, bytes]:
        """ELF and image with other words at these addresses."""
        elf, image = bytearray(self.elf), bytearray(self.image)
        for addr, word in edits.items():
            at = addr - coverage.BASE
            where = self.elf.index(self.image[max(0, at - 64) : at + 64]) + min(at, 64)
            struct.pack_into("<I", elf, where, word)
            struct.pack_into("<I", image, at, word)
        return bytes(elf), bytes(image)

    def refused(self, edits: dict[int, int], why: str) -> None:
        with self.assertRaisesRegex(ValueError, why):
            coverage.compute(*self.patched(edits), self.module, lean_checked=True)

    def test_every_byte_is_counted_once(self):
        r = self.record
        text = r["sections"][".text"]
        self.assertEqual(sum(f["bytes"] for f in r["functions"]), text["bytes"])
        self.assertEqual(sum(f["bytes"] for f in r["functions"] if f["status"] == "proven"), text["proven_bytes"])
        self.assertEqual(text["proven_bytes"] + text["trusted_bytes"], text["bytes"])
        self.assertEqual(sum(d["bytes"] for d in r["data"]), r["sections"][".rodata"]["bytes"])
        self.assertEqual(r["sections"][".rodata"]["proven_bytes"], 0)
        self.assertGreater(text["trusted_bytes"], 0, "the assembly is not proven")
        self.assertEqual({f["status"] for f in r["functions"]}, {"proven", "trusted", "compiled"})
        e = r["executable"]
        self.assertEqual(sum(f["bytes"] for f in r["functions"] if f["status"] == "compiled"), e["supervisor_bytes"])
        self.assertEqual(e["proven_bytes"] + e["assembly_bytes"] + e["supervisor_bytes"], text["bytes"])
        self.assertGreater(e["supervisor_bytes"], 0, "compiled, and not proven")

    def test_nothing_is_proven_without_lean(self):
        r = coverage.compute(self.elf, self.image, self.module, lean_checked=False)
        self.assertEqual((r["executable"]["proven_bytes"], r["executable"]["proven_permille"]), (0, 0))
        self.assertNotIn("proven", {f["status"] for f in r["functions"]})

    def test_the_assembly_enters_proven_code_at_its_start_only(self):
        here, target = coverage.BASE + 0x400, self.first
        branch = lambda to: 0x14000000 | (to - here) // 4 & 0x3FFFFFF  # noqa: E731
        self.refused({here: branch(target + 8)}, "enters a proven function in the middle")
        self.refused({here: branch(coverage.BASE - 0x1000)}, "leaves the text")
        page = lambda to: (((to >> 12) - (here >> 12)) & 3) << 29 | (((to >> 12) - (here >> 12)) >> 2 & 0x7FFFF) << 5  # noqa: E731
        inside = target + 12
        self.refused({here: 0x9000000C | page(inside), here + 4: 0x9100018C | (inside & 0xFFF) << 10}, "forms an address inside a proven function")

    def test_changed_proven_code_or_record(self):
        word = struct.unpack_from("<I", self.image, self.first - coverage.BASE + 40)[0]
        self.refused({self.first + 40: word ^ 1 << 16}, "")
        ops = self.at["ops_begin"]
        records = [struct.unpack_from("<I", self.image, ops - coverage.BASE + 4 * i)[0] for i in range(40)]
        i = next(i for i, r in enumerate(records) if r >> 26 in (3, 4))
        self.refused({ops + 4 * i: records[i] ^ 1}, f"self-reassembly record {i} gives")

    def test_bytes_between_the_sections(self):
        end = coverage.BASE + self.record["sections"][".text"]["bytes"]
        image = bytearray(self.image)
        image[end - coverage.BASE + 4] = 0x1F
        with self.assertRaisesRegex(ValueError, "padding after .text|differ|gap"):
            coverage.compute(self.elf, bytes(image), self.module, lean_checked=True)

    def test_it_agrees_with_the_source_level_audit(self):
        import audit_reachability

        source, r = audit_reachability.audit(), self.record["baifai_functions"]
        self.assertEqual((source["functions"], source["called_directly"], source["called_by_program"], source["reachable"]),
                         (r["total"], r["called_from_assembly"], r["called_by_program"], r["reachable"]))
        self.assertEqual(source["never_called"], r["never_called"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
