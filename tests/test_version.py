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
    "hal/arm64/boot.S", "bare/text.bfc", "tools/default_fs.py", "tools/build.py", "tools/adamantctl.py",
    "bare/machine.bfc", "wasm/ui.bfc", "wasm/tab.bfc", "wasm/text.bfc", "wasm/site.bfc", "cloud/aws/deploy_ec2.py", "cloud/aws/marketplace/publish.py",
    "cloud/aws/marketplace/cloudformation.yaml", "README.md", "TLDR.md", "docs/ARCHITECTURE.md", "docs/SECURITY.md", "docs/AI_AGENT_PROTOCOL.md",
)


def stated(text: str) -> list[str]:
    return [a or b for a, b in STATED.findall(text)]


def utf16_source(text: str) -> str:
    """The UEFI console takes UTF-16. In assembly such a text is a list of characters: .short 'A','d',..."""
    return "".join("".join(re.findall(r"'(.)'", line)) for line in text.splitlines() if line.lstrip().startswith(".short '"))


def utf16_image(raw: bytes) -> str:
    return "\n".join(m.group().decode("utf-16le") for m in re.finditer(rb"(?:[\x20-\x7e]\0){6,}", raw))


class Version(unittest.TestCase):
    def test_all_places_agree(self) -> None:
        for rel in PLACES:
            # The first lines of an assembly file are a comment on where the file came from.
            lines = [line for line in (ROOT / rel).read_text(encoding="utf-8").splitlines() if not line.startswith("//")]
            found = stated("\n".join(lines))
            if rel.endswith(".S"):
                found += stated(utf16_source("\n".join(lines)))
            self.assertTrue(found, f"{rel} does not state a version any more")
            self.assertEqual(sorted(set(found) - {VERSION, SHORT}), [], rel)

    def test_the_built_image_states_no_other_version(self) -> None:
        try:
            efi = artifacts.efi_path()[0].read_bytes()
        except (artifacts.ArtifactError, OSError):
            self.skipTest("nothing built here yet")
        # The image also carries its own sources, whose first lines are such comments: // in assembly, ; in BAIFAI.
        text = "\n".join(line for line in efi.decode("latin-1").split("\n") if not line.startswith(("//", "; ")))
        for found, least in ((stated(text), 6), (stated(utf16_image(efi)), 1)):
            self.assertGreaterEqual(len(found), least)
            self.assertEqual(sorted(set(found) - {VERSION, SHORT}), [])

    def test_the_records_about_the_release_name_it(self) -> None:
        self.assertEqual(json.loads((ROOT / "server.json").read_text())["version"], VERSION)
        self.assertEqual(re.findall(r'^version: "(.*)"$', (ROOT / "CITATION.cff").read_text(), re.M), [VERSION])

    def test_the_pattern_finds_each_form(self) -> None:
        forms = 'ADAMANT-OS/1.0 ARM64', 'Adamant OS 1.0 &mdash;', '"Adamant-OS-1.0-experimental"', '(Adamant-OS/1.0; BAIFAI', '{\\"os\\":\\"Adamant-OS\\",\\"version\\":\\"1.0\\"', '"os": "Adamant OS",\n  "version": "1.0"', '"name":"adamant-os-beacon","version":"1.0"'
        for form in forms:
            self.assertEqual(stated(form), ["1.0"], form)
        self.assertEqual(stated(utf16_source("  .short 'A','d','a','m','a','n','t',' '\n  .short 'O','S',' ','1','.','0',13,10,0")), ["1.0"])
        self.assertEqual(stated(utf16_image(b"\1" + "Adamant OS 1.0 (".encode("utf-16le"))), ["1.0"])


if __name__ == "__main__":
    unittest.main()
