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
STATED = re.compile(r"adamant[- ]os[ /](\d+(?:\.\d+)+)|adamant[- ]os(?:-beacon)?\\*\",\s*\\*\"version\\*\":\s*\\*\"(\d+(?:\.\d+)+)", re.I)
PLACES = (
    "hal/arm64/boot.S", "hal/arm64/services_http_mcp.S", "tools/default_fs.py", "tools/build.py", "tools/adamantctl.py",
    "wasm/hal.bfc", "wasm/tab.bfc", "wasm/text.bfc", "wasm/site.bfc", "cloud/aws/deploy_ec2.py", "cloud/aws/marketplace/publish.py",
    "cloud/aws/marketplace/cloudformation.yaml", "README.md", "TLDR.md", "docs/ARCHITECTURE.md", "docs/SECURITY.md", "docs/AI_AGENT_PROTOCOL.md",
)


def stated(text: str) -> list[str]:
    return [a or b for a, b in STATED.findall(text)]


class Version(unittest.TestCase):
    def test_all_places_agree(self) -> None:
        for rel in PLACES:
            # The first lines of an assembly file are a comment on where the file came from.
            lines = [line for line in (ROOT / rel).read_text(encoding="utf-8").splitlines() if not line.startswith("//")]
            found = stated("\n".join(lines))
            self.assertTrue(found, f"{rel} does not state a version any more")
            self.assertEqual(sorted(set(found) - {VERSION, SHORT}), [], rel)

    def test_the_built_image_states_no_other_version(self) -> None:
        try:
            efi = artifacts.efi_path()[0].read_bytes()
        except (artifacts.ArtifactError, OSError):
            self.skipTest("nothing built here yet")
        found = stated(efi.decode("latin-1"))
        self.assertGreaterEqual(len(found), 6)
        self.assertEqual(sorted(set(found) - {VERSION, SHORT}), [])

    def test_the_pattern_finds_each_form(self) -> None:
        forms = 'ADAMANT-OS/1.0 ARM64', 'Adamant OS 1.0 &mdash;', '(Adamant-OS/1.0; BAIFAI', '{\\"os\\":\\"Adamant-OS\\",\\"version\\":\\"1.0\\"', '"os": "Adamant OS",\n  "version": "1.0"', '"name":"adamant-os-beacon","version":"1.0"'
        for form in forms:
            self.assertEqual(stated(form), ["1.0"], form)


if __name__ == "__main__":
    unittest.main()
