"""tools/cow_format.py: the same layout as hal/arm64/state.inc, correct primitives, and a checker that refuses."""
import json
from pathlib import Path
import re
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import cow_format as cf  # noqa: E402
import default_fs  # noqa: E402

KEYS = cf.derive_keys(bytes(range(32)))


def equates() -> dict[str, int]:
    out: dict[str, int] = {}
    for name, expr in re.findall(r"^\.equ\s+(\w+),\s*([^/\n]+)", (ROOT / "hal/arm64/state.inc").read_text(), re.M):
        try:
            out[name] = int(eval(expr, {"__builtins__": {}}, out))
        except (NameError, SyntaxError):
            pass
    return out


class CowFormat(unittest.TestCase):
    def test_constants_match_the_kernel(self):
        e = equates()
        for name in ("INODE_OFF", "INODE_MAX", "INODE_STRIDE", "KV_OFF", "KV_MAX", "KV_STRIDE", "SVC_OFF", "SVC_MAX", "SVC_STRIDE", "AUDIT_OFF", "AUDIT_MAX", "AUDIT_STRIDE",
                     "AUDIT_MSG_MAX", "TLS_OFF", "TLS_MAX_LIST", "AUDBASE_OFF", "SNAPREG_OFF", "SEAL_OFF", "SEAL_BYTES", "DATA_OFF", "ARENA_CAP", "FILE_MAX", "KV_VAL_MAX", "SCHEMA",
                     "BANK_FACTORY", "BANK_RING_A", "BANK_RING_B", "BANK_SNAP0"):
            self.assertEqual(getattr(cf, name), e["COW_" + name], name)
        self.assertEqual((cf.HDR, cf.RING_A_LBA, cf.RING_B_LBA, cf.SNAP0_LBA, cf.END_LBA), tuple(e[n] for n in ("COW_HDR_BYTES", "NVME_RING_A_LBA", "NVME_RING_B_LBA", "NVME_SNAP0_LBA", "NVME_COW_END_LBA")))
        self.assertEqual((cf.BAD_MAC, cf.ROLLBACK, cf.BAD_DIGEST, cf.BAD_STRUCTURE, cf.BAD_LAYOUT, cf.IO_ERROR), tuple(e["STR_" + n] for n in ("BAD_MAC", "ROLLBACK", "BAD_DIGEST", "BAD_STRUCTURE", "BAD_LAYOUT", "IO_ERROR")))
        at = {"meta": "META", "arena_bytes": "ARENA", "generation": "GEN", "schema": "SCHEMA", "bank": "BANK", "svc_count": "SVC", "kv_reserved": "KVRES", "image_sha256": "IMAGE", "audit_count": "AUDCNT",
              "fw_deny_ip": "FWIP", "slot_a": "SLOTA", "slot_b": "SLOTB", "fw_deny_mask": "FWMASK", "digest": "DIGEST", "audit_head": "AUDHEAD", "mac": "MAC"}
        for field, name in at.items():
            probe = cf.pack_header(**{field: b"\xff" * 32 if field in ("image_sha256", "digest", "audit_head", "mac") else 0xFF})
            plain = cf.pack_header()
            first = next(i for i in range(cf.HDR) if probe[i] != plain[i])
            self.assertEqual(first, e["COWH_" + name], field)

    def test_chacha20_poly1305_rfc_8439(self):
        key, nonce, aad = bytes(range(0x80, 0xA0)), bytes.fromhex("070000004041424344454647"), bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
        text = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
        ct = cf._chacha(key, 1, nonce, text)
        self.assertEqual(ct[:16].hex(), "d31a8d34648e60db7b86afbc53ef7ec2")
        pad = lambda b: b + b"\0" * (-len(b) % 16)
        tag = cf._poly1305(cf._chacha(key, 0, nonce, bytes(32)), pad(aad) + pad(ct) + struct.pack("<QQ", len(aad), len(ct)))
        self.assertEqual(tag.hex(), "1ae10b594f09e26a7e902ecbd0600691")

    def test_factory_volume(self):
        vol = default_fs.build_factory_cow_bytes()
        cf.check_structure(vol, cf.BANK_FACTORY)
        self.assertEqual(cf.parse_header(vol)["digest"], cf.payload_digest(vol))
        with self.assertRaises(cf.FormatError):
            cf.check(vol, cf.BANK_RING_A, KEYS)

    def test_a_signed_volume_is_accepted_only_as_what_it_is(self):
        vol = bytearray(cf.build_portable(cf.Spec({"/a": (1, b"x" * 9, 0)}, {"k": (2, b"v")}, generation=7, kv_reserved=9), cf.BANK_SNAP0, KEYS))
        self.assertEqual(cf.check(vol, cf.BANK_SNAP0, KEYS, 7)["generation"], 7)
        self.assertEqual((cf.files(vol), cf.kvs(vol)), ({"/a": b"x" * 9}, {"k": (2, b"v")}))
        for reason, args in ((cf.ROLLBACK, (cf.BANK_SNAP0, KEYS, 8)), (cf.BAD_MAC, (cf.BANK_SNAP0 + 1, KEYS)), (cf.BAD_MAC, (cf.BANK_SNAP0, cf.derive_keys(bytes(32))))):
            with self.assertRaises(cf.FormatError) as e:
                cf.check(vol, *args)
            self.assertEqual(e.exception.reason, reason)
        for at, reason in ((0x18, cf.BAD_MAC), (cf.DATA_OFF, cf.BAD_DIGEST)):
            bad = bytearray(vol)
            bad[at] ^= 1
            with self.assertRaises(cf.FormatError) as e:
                cf.check(bad, cf.BANK_SNAP0, KEYS)
            self.assertEqual(e.exception.reason, reason)

    def test_vectors_are_stable(self):
        want = json.loads((ROOT / "tests/cow_format_vectors.json").read_text())
        self.assertEqual(cf.vectors(), want)


if __name__ == "__main__":
    unittest.main()
