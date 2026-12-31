"""Every place that states the version of the system states the same one. The texts of the image are written by hand."""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import artifacts  # noqa: E402

VERSION = json.loads((ROOT / "toolchain/lock.json").read_text())["os_version"]
SHORT = VERSION.rsplit(".", 1)[0]
# "Adamant OS 1.1", "Adamant-OS/1.1", "ADAMANT-OS/1.1", and the version field that follows the name in a JSON text.
STATED = re.compile(r"adamant[- ]os[ /-](\d+(?:\.\d+)+)|adamant[- ]os(?:-beacon)?\\*\",\s*\\*\"version\\*\":\s*\\*\"(\d+(?:\.\d+)+)", re.I)
PLACES = (
    "metal/uefi.bfc", "metal/boot.bfc", "bare/text.bfc", "tools/default_fs.py", "tools/build.py", "tools/adamantctl.py",
    "bare/machine.bfc", "wasm/ui.bfc", "wasm/tab.bfc", "wasm/text.bfc", "wasm/site.bfc", "cloud/aws/deploy_ec2.py", "cloud/aws/marketplace/publish.py",
    "cloud/aws/marketplace/cloudformation.yaml", "README.md", "TLDR.md", "docs/ARCHITECTURE.md", "docs/SECURITY.md", "docs/AI_AGENT_PROTOCOL.md",
)


def stated(text: str) -> list[str]:
    return [a or b for a, b in STATED.findall(text)]


def texts(source: str) -> str:
    """The bytes written as b"hex" in a BAIFAI source: how metal/ has its texts."""
    return "\n".join(bytes.fromhex(m).decode("latin-1") for m in re.findall(r'\bb"((?:[0-9a-f]{2})+)"', source))


class Version(unittest.TestCase):
    def test_all_places_agree(self) -> None:
        for rel in PLACES:
            text = (ROOT / rel).read_text(encoding="utf-8")
            found = stated(text)
            if rel.startswith("metal/"):            # what it says itself, and not only the comment beside it
                self.assertTrue(stated(texts(text)), f"{rel} does not say a version any more")
                found += stated(texts(text))
            self.assertTrue(found, f"{rel} does not state a version any more")
            self.assertEqual(sorted(set(found) - {VERSION, SHORT}), [], rel)

    def test_the_built_image_states_no_other_version(self) -> None:
        try:
            efi = artifacts.efi_path()[0].read_bytes()
        except (artifacts.ArtifactError, OSError):
            self.skipTest("nothing built here yet")
        # The image also carries its own sources, whose first lines are such comments: // in assembly, ; in BAIFAI.
        text = "\n".join(line for line in efi.decode("latin-1").split("\n") if not line.startswith(("//", "; ")))
        found = stated(text)
        self.assertGreaterEqual(len(found), 6)
        self.assertEqual(sorted(set(found) - {VERSION, SHORT}), [])
        self.assertTrue(f"[ADAMANT-UEFI] Booting Adamant OS {SHORT} ".encode() in efi)      # to the console of the firmware, as 16-bit characters

    def test_the_records_about_the_release_name_it(self) -> None:
        self.assertEqual(json.loads((ROOT / "server.json").read_text())["version"], VERSION)
        self.assertEqual(re.findall(r'^version: "(.*)"$', (ROOT / "CITATION.cff").read_text(), re.M), [VERSION])

    def test_the_pattern_finds_each_form(self) -> None:
        forms = 'ADAMANT-OS/1.0 ARM64', 'Adamant OS 1.0 &mdash;', '"Adamant-OS-1.0-experimental"', '(Adamant-OS/1.0; BAIFAI', '{\\"os\\":\\"Adamant-OS\\",\\"version\\":\\"1.0\\"', '"os": "Adamant OS",\n  "version": "1.0"', '"name":"adamant-os-beacon","version":"1.0"'
        for form in forms:
            self.assertEqual(stated(form), ["1.0"], form)
        self.assertEqual(stated(texts('fn a()->Bytes:b"4164616d616e74204f5320312e3000"')), ["1.0"])


if __name__ == "__main__":
    unittest.main()
