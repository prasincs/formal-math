"""lake_buildtime.py: Lake's time format, import headers, the longest chain, the cost of an edit, and a real timed build.

The build test needs elan: skipped locally without it, a failure in CI (CI=true).
"""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = pathlib.Path(__file__).resolve().parent.parent
FIXTURES = pathlib.Path(__file__).resolve().parent / "fixtures"
sys.path.insert(0, str(TOOLS))
import lake_buildtime as lb  # noqa: E402


class Parse(unittest.TestCase):
    def test_lake_time_formats(self):
        log = ["✔ [1/9] Built A.B (12s)", "⚠ [2/9] Built C (2.3s)", "✖ [3/9] Building D (236ms)", "✔ [4/9] Replayed E",
               "✔ [5/9] Ran F:c.o (1.2s)", "✔ [6/9] (Optional) Built G (40ms)", "trace: Built X (1s)", "✔ [7/9] Built H"]
        got = lb.parse([(5.0, line) for line in log])
        self.assertEqual(got, {"A.B": (12, 5.0), "C": (2.3, 5.0), "D": (0.236, 5.0), "G": (0.04, 5.0)})

    def test_import_header(self):
        d = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, d)
        (d / "M.lean").write_text("/- licence\n  import Not.This -/\nmodule\n-- note\npublic import A.B\nimport C D -- two\n"
                                  "meta import E\n\nimport F\ntheorem t : True := trivial\nimport G\n")
        self.assertEqual(lb.imports(d / "M.lean"), ["A.B", "C", "D", "E", "F"])


class Graph(unittest.TestCase):
    # D imports B and C, B imports A, C imports A; E is unrelated; Ext has no source here
    G = {"A": [], "B": ["A"], "C": ["A"], "D": ["B", "C"], "E": []}
    COST = {"A": 5.0, "B": 1.0, "C": 3.0, "D": 2.0, "E": 9.0}

    def test_longest_chain(self):
        self.assertEqual(lb.longest(self.G, self.COST), (10.0, ["A", "C", "D"]))

    def test_cost_of_an_edit(self):
        self.assertEqual(lb.downstream(self.G, "B"), {"B", "D"})
        self.assertEqual(lb.downstream(self.G, "A"), {"A", "B", "C", "D"})
        self.assertEqual(lb.longest(self.G, self.COST, "A"), (10.0, ["A", "C", "D"]))
        self.assertEqual(lb.longest(self.G, self.COST, "E"), (9.0, ["E"]))

    def test_concurrency(self):
        built = {"A": (10.0, 10.0), "B": (10.0, 15.0), "C": (5.0, 20.0)}  # A 0–10, B 5–15, C 15–20
        peak, buckets = lb.concurrency(built)
        self.assertEqual(peak, 2)
        self.assertEqual(buckets, [1.5, 1.0, 0.0])


class Arguments(unittest.TestCase):
    def test_the_command_after_dashes_is_not_parsed(self):
        d = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, d)
        r = subprocess.run([sys.executable, str(TOOLS / "lake_buildtime.py"), d, "--", "echo", "--from", "X"], text=True, capture_output=True)
        self.assertIn("--from X", r.stdout)  # echo ran with them
        self.assertIn("nothing was compiled", r.stderr)


class Build(unittest.TestCase):
    def test_timed_build(self):
        if not shutil.which("lake"):
            if os.environ.get("CI") == "true":
                raise AssertionError("elan is required in CI")
            raise unittest.SkipTest("no elan")
        d = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, d)
        (d / "Lib").mkdir()
        shutil.copy(FIXTURES / "lean-toolchain", d)
        (d / "lakefile.toml").write_text('name = "p"\ndefaultTargets = ["Lib"]\n[[lean_lib]]\nname = "Lib"\n')
        shutil.copy(FIXTURES / "Slow.lean", d / "Lib/Slow.lean")  # about a second of kernel work
        (d / "Lib/B.lean").write_text("import Lib.Slow\ntheorem b : collatz 10 7 = 10 := by decide\n")
        (d / "Lib/Side.lean").write_text("theorem side : True := trivial\n")
        (d / "Lib.lean").write_text("import Lib.B\nimport Lib.Side\n")
        r = subprocess.run([sys.executable, str(TOOLS / "lake_buildtime.py"), d, "--from", "Lib.B", "--json", d / "t.json",
                            "--", "lake", "build"], text=True, capture_output=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        t = json.loads((d / "t.json").read_text())
        self.assertEqual(set(t["modules"]), {"Lib.Slow", "Lib.B", "Lib.Side", "Lib"})
        self.assertEqual(t["chain"], ["Lib.Slow", "Lib.B", "Lib"])  # Slow is the heaviest, and the chain runs through it
        self.assertLessEqual(t["chain_s"], t["total_s"])
        self.assertLessEqual(t["chain_s"], t["wall_s"] + 1)  # Lake rounds; a chain cannot take longer than the build
        self.assertEqual((t["from"]["rebuild"], t["from"]["path"]), (["Lib", "Lib.B"], ["Lib.B", "Lib"]))
        self.assertGreaterEqual(t["peak"], 1)
        r = subprocess.run([sys.executable, str(TOOLS / "lake_buildtime.py"), d, "--", "lake", "build"], text=True, capture_output=True)
        self.assertNotEqual(r.returncode, 0)  # up to date: nothing to time, said so
        self.assertIn("nothing was compiled", r.stderr)


if __name__ == "__main__":
    unittest.main()
