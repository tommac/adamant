"""The paper is that of the commit it describes, and is checked in a copy of that commit's tree."""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import paper_tree  # noqa: E402


def git(root: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false",
                           "-c", "core.hooksPath=/dev/null", *args], check=True, capture_output=True, text=True).stdout.strip()


class PaperTree(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        git(self.root, "init", "-q")
        (self.root / "paper").mkdir()
        for name, text in (("paper/a.tex", "a\n"), ("paper/b.bib", "b\n"), ("other.py", "x = 1\n")):
            (self.root / name).write_text(text)
        git(self.root, "add", "-A")
        git(self.root, "commit", "-q", "-m", "paper")
        self.commit = git(self.root, "rev-parse", "HEAD")

    def changed(self) -> list[str]:
        return paper_tree.changed(self.root, self.commit)

    def test_the_paper_here_is_that_of_its_commit(self) -> None:
        self.assertEqual(paper_tree.changed(), [])
        self.assertRegex(paper_tree.COMMIT, r"\A[0-9a-f]{40}\Z")

    def test_a_changed_new_or_missing_file_of_the_paper_is_named(self) -> None:
        self.assertEqual(self.changed(), [])
        (self.root / "other.py").write_text("x = 2\n")
        self.assertEqual(self.changed(), [], "only paper/ counts")
        (self.root / "paper/a.tex").write_text("a, changed\n")
        (self.root / "paper/c.tex").write_text("new\n")
        (self.root / "paper/b.bib").unlink()
        self.assertEqual(self.changed(), ["paper/a.tex", "paper/b.bib", "paper/c.tex"])
        git(self.root, "add", "-A")
        git(self.root, "commit", "-q", "-m", "change")
        self.assertEqual(self.changed(), ["paper/a.tex", "paper/b.bib", "paper/c.tex"], "a later commit is no excuse")

    def test_the_copy_is_the_tree_of_the_commit(self) -> None:
        (self.root / "other.py").write_text("x = 2\n")
        with tempfile.TemporaryDirectory() as to:
            paper_tree.tree(Path(to), self.root, self.commit)
            self.assertEqual(sorted(p.relative_to(to).as_posix() for p in Path(to).rglob("*") if p.is_file()), ["other.py", "paper/a.tex", "paper/b.bib"])
            self.assertEqual((Path(to) / "other.py").read_text(), "x = 1\n")

    def test_a_clone_without_the_commit_says_so(self) -> None:
        with self.assertRaisesRegex(paper_tree.PaperError, "fetch-depth: 0"):
            paper_tree.changed(self.root, "0" * 40)


if __name__ == "__main__":
    unittest.main(verbosity=2)
