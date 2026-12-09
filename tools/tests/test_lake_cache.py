"""What docs/dep-cache.md says about Lake's artifact cache, checked on the fixtures' toolchain: a copy at another path compiles
nothing, a falsified module is rejected although its good output is cached, an edit rebuilds only the module and its
importers, and without LAKE_RESTORE_ARTIFACTS the modules cannot be imported.

Needs elan: skipped locally without it, a failure in CI (CI=true).
"""
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import unittest

FIXTURES = pathlib.Path(__file__).resolve().parent / "fixtures"
FILES = {
    "lakefile.toml": 'name = "p"\ndefaultTargets = ["Lib"]\n[[lean_lib]]\nname = "Lib"\n',
    "Lib.lean": "import Lib.B\n",
    # kernel-decided, so flipping `true` to `false` makes this module itself fail, not only an importer
    "Lib/A.lean": "def f (n : Nat) : Nat := n * n\ntheorem fa : (List.range 30).all (fun n => f n % 4 != 3) = true := by decide +kernel\n",
    "Lib/B.lean": "import Lib.A\ntheorem fb : f 3 = 9 := rfl\n",
    "Use.lean": "import Lib.B\n#check fb\n",
}


class LakeCache(unittest.TestCase):
    def setUp(self):
        if not shutil.which("lake"):
            if os.environ.get("CI") == "true":
                raise AssertionError("elan is required in CI")
            raise unittest.SkipTest("no elan")
        self.dir = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        self.env = os.environ | {"LAKE_CACHE_DIR": str(self.dir / "cache"), "LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true"}

    def project(self, name):
        p = self.dir / name
        (p / "Lib").mkdir(parents=True)
        shutil.copy(FIXTURES / "lean-toolchain", p)
        for f, text in FILES.items():
            (p / f).write_text(text)
        return p

    def build(self, p, env=None):
        """(exit code, modules compiled)"""
        r = subprocess.run(["lake", "build"], cwd=p, env=env or self.env, capture_output=True, text=True)
        return r.returncode, re.findall(r"\] Built (\S+) \(", r.stdout + r.stderr)

    def use(self, p, env=None):
        return subprocess.run(["lake", "env", "lean", "Use.lean"], cwd=p, env=env or self.env, capture_output=True, text=True)

    def test_cache(self):
        self.assertEqual(self.build(self.project("a")), (0, ["Lib.A", "Lib.B", "Lib"]))

        b = self.project("b")  # the same sources at another path
        self.assertEqual(self.build(b), (0, []))
        self.assertIn("fb : f 3 = 9", self.use(b).stdout)

        a_src = (b / "Lib/A.lean").read_text()
        (b / "Lib/A.lean").write_text(a_src.replace("= true := by decide", "= false := by decide"))
        rc, _ = self.build(b)
        self.assertNotEqual(rc, 0)  # rejected, although A's good output is in the cache
        (b / "Lib/A.lean").write_text(a_src)
        self.assertEqual(self.build(b), (0, []))  # reverted: restored, not compiled

        with open(b / "Lib/B.lean", "a") as f:
            f.write("theorem fb2 : f 2 = 4 := rfl\n")
        self.assertEqual(self.build(b), (0, ["Lib.B", "Lib"]))  # the edited module and its importer only

    def test_without_restore_the_modules_cannot_be_imported(self):
        self.build(self.project("a"))
        c = self.project("c")
        env = {k: v for k, v in self.env.items() if k != "LAKE_RESTORE_ARTIFACTS"}
        self.assertEqual(self.build(c, env), (0, []))
        self.assertFalse(list((c / ".lake/build/lib/lean/Lib").glob("*.olean")))
        r = self.use(c, env)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("B.olean", r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
