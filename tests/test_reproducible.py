"""H-14 (5): two clean builds in different directories give the same bytes."""
from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import check_reproducible  # noqa: E402
import toolchain  # noqa: E402


def run(*args: str) -> tuple[int, dict]:
    with mock.patch.object(sys, "argv", ["check_reproducible.py", *args]), contextlib.redirect_stdout(io.StringIO()) as out:
        code = check_reproducible.main()
    return code, json.loads(out.getvalue())


class Reproducible(unittest.TestCase):
    def test_two_places_give_one_image(self) -> None:
        """A development build, because it is quick. `make verify` compares two release builds and the one in target/."""
        try:
            for name in toolchain.TOOLS[:4]:
                toolchain.find(name)
        except toolchain.ToolchainError as exc:
            self.skipTest(f"no listed toolchain here: {exc}")
        code, report = run("--skip-lean")
        self.assertEqual((code, report["reproducible"], len(report["builds"])), (0, True, 2), report)

    def test_any_difference_fails(self) -> None:
        same = {"efi": "1", "disk": "2", "manifest": "3"}
        for key in same:
            with self.subTest(differs=key):
                builds = iter([same, {**same, key: "x"}])
                with mock.patch.object(check_reproducible, "build_copy", lambda *_: next(builds)):
                    code, report = run("--skip-lean")
                self.assertEqual((code, report["reproducible"]), (1, False))


if __name__ == "__main__":
    unittest.main()
