#!/usr/bin/env python3
"""The checks of `deploy_ec2.py verify-live`, made with the real client over loopback, against the built image in the emulator.

The models in test_deploy_aws.py say what a machine should answer. This test asks the machine."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tests/security"), str(ROOT / "tools"), str(ROOT / "cloud/aws")]
import adamantctl  # noqa: E402
import artifacts  # noqa: E402
import deploy_ec2 as deploy  # noqa: E402


class VerifyLive(unittest.TestCase):
    def test_the_built_image_passes_every_check(self) -> None:
        try:
            artifacts.efi_path()
        except artifacts.ArtifactError:
            self.skipTest("nothing built here yet")
        if importlib.util.find_spec("unicorn") is None:
            self.skipTest("unicorn is not installed")
        from harness import Machine
        from test_client import console_of, operator

        m, checks = Machine(), deploy.Checks()
        with tempfile.TemporaryDirectory() as tmp:
            store = adamantctl.PinStore(Path(tmp) / "pins.json")

            def client(op, token: str) -> adamantctl.AdamantAgentClient:
                return adamantctl.AdamantAgentClient(f"https://127.0.0.1:{op.wire.port}", token=token, timeout=120.0, pin=pin)

            with operator(m) as op:
                report, owner = adamantctl.claim(f"https://127.0.0.1:{op.wire.port}", console_of(m), store=store, token_out=Path(tmp) / "owner")
                pin = report["pin"]
                deploy.qualify_before_reboot(client(op, owner), lambda token: client(op, token), checks)
            m.reboot()
            with operator(m) as op:
                deploy.qualify_after_reboot(client(op, owner), checks)
        self.assertEqual(checks.failed(), [], checks.results)


if __name__ == "__main__":
    unittest.main(verbosity=2)
