"""lean_projects.py on a scratch git repository: which projects a change touches."""
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOL = pathlib.Path(__file__).resolve().parent.parent / "lean_projects.py"


class Projects(unittest.TestCase):
    def setUp(self):
        self.dir = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        for f in ("a/lakefile.toml", "a/A.lean", "b/lakefile.lean", "b/B.lean", "docs/x.md", "tools/t.py", "notaproject/N.lean"):
            (self.dir / f).parent.mkdir(parents=True, exist_ok=True)
            (self.dir / f).write_text('name = "a"\n' if f == "a/lakefile.toml" else "x\n")
        self.git("init", "-q", "-b", "main")
        self.git("add", ".")
        self.commit("base")
        self.base = self.git("rev-parse", "HEAD").strip()

    def git(self, *args):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args], cwd=self.dir,
                              capture_output=True, text=True, check=True).stdout

    def commit(self, msg):
        self.git("commit", "-q", "-m", msg)

    def change(self, *files):
        for f in files:
            p = self.dir / f
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(p.read_text() + "y\n" if p.exists() else "y\n")
        self.git("add", ".")
        self.commit("change")

    def picked(self, base=True):
        r = subprocess.run([sys.executable, str(TOOL), "--root", self.dir, *(["--base", self.base] if base else [])],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        return json.loads(r.stdout)

    def test_nothing_to_build(self):
        self.change("docs/x.md", "tools/t.py")  # the case the shell version died on
        self.assertEqual(self.picked(), [])

    def test_one_project(self):
        self.change("b/B.lean", "docs/x.md")
        self.assertEqual(self.picked(), ["b"])

    def test_the_build_machinery_changed(self):
        self.change(".github/workflows/lean.yml")
        self.assertEqual(self.picked(), ["a", "b"])

    def test_a_file_moved_out_of_a_project(self):
        self.git("mv", "a/A.lean", "docs/A.lean")  # git's default rename detection names only docs/A.lean
        self.commit("move")
        self.assertEqual(self.picked(), ["a"])

    def test_a_non_ascii_name(self):
        self.change("a/α.lean")  # quoted as "a/\316\261.lean" by git's default core.quotepath
        self.assertEqual(self.picked(), ["a"])

    def test_a_project_requiring_a_changed_one(self):
        (self.dir / "b" / "lakefile.lean").unlink()
        (self.dir / "b" / "lakefile.toml").write_text('name = "b"\n[[require]]\nname = "a"\npath = "../a"\n')
        self.git("add", "-A")
        self.commit("b requires a")
        self.base = self.git("rev-parse", "HEAD").strip()
        self.change("a/A.lean")
        self.assertEqual(self.picked(), ["a", "b"])

    def test_merge_checkout_against_its_first_parent(self):
        # a pull request's merge checkout: main moved on (touching b) after the PR branched (touching a)
        self.git("checkout", "-q", "-b", "pr")
        self.change("a/A.lean")
        self.git("checkout", "-q", "main")
        self.change("b/B.lean")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "pr")
        self.base = "HEAD^1"
        self.assertEqual(self.picked(), ["a"])  # not b: main's own change is not the PR's

    def test_a_broken_lakefile_does_not_stop_the_selection(self):
        (self.dir / "a" / "lakefile.toml").write_text("not = [toml\n")
        self.git("add", "-A")
        self.commit("break a")
        self.assertEqual(self.picked(), ["a"])

    def test_empty_base_is_an_error(self):
        r = subprocess.run([sys.executable, str(TOOL), "--root", self.dir, "--base", ""], capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("--base is empty", r.stderr)

    def test_no_base_means_all(self):
        self.assertEqual(self.picked(base=False), ["a", "b"])  # a lakefile.toml or lakefile.lean makes a project


if __name__ == "__main__":
    unittest.main()
