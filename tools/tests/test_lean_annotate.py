"""lean_annotate.py: parsing Lake's output, escaping, limits, quoting of the raw log, and a real failing build.

The build test needs elan; it is skipped locally without it and fails in CI (CI=true).
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = pathlib.Path(__file__).resolve().parent.parent
FIXTURES = pathlib.Path(__file__).resolve().parent / "fixtures"
sys.path.insert(0, str(TOOLS))
import lean_annotate as la  # noqa: E402

LOG = """\
✔ [1/6] Built Lib.Ok (0.3s)
✖ [2/6] Building Lib.A (188ms)
trace: .> LEAN_PATH=/x/.lake/build/lib/lean /x/bin/lean /x/Lib/A.lean -o /x/.lake/build/lib/lean/Lib/A.olean --json
error: Lib/A.lean:3:37: unsolved goals
n : Nat
⊢ n = 0
warning: ././Lib/A.lean:6:8: declaration uses `sorry`
info: Lib/A.lean:9:0: x
::error file=Lib/A.lean,line=1::forged
⚠ [4/6] Replayed Dep.B
warning: .lake/packages/dep/Dep/B.lean:1:0: unused variable `h`
error: Lean exited with code 1
Some required targets logged failures:
- Lib.A
error: build failed
"""


class Parse(unittest.TestCase):
    def test_diagnostics_and_their_continuations(self):
        d = la.parse(LOG)
        self.assertEqual([(x["level"], x["file"], x["line"], x["col"]) for x in d], [
            ("error", "Lib/A.lean", 3, 37), ("warning", "Lib/A.lean", 6, 8), ("info", "Lib/A.lean", 9, 0),
            ("warning", ".lake/packages/dep/Dep/B.lean", 1, 0)])
        self.assertEqual(d[0]["message"], "unsolved goals\nn : Nat\n⊢ n = 0")  # ends at the next diagnostic
        self.assertEqual(d[2]["message"], "x\n::error file=Lib/A.lean,line=1::forged")  # ends at Lake's progress line
        self.assertEqual(d[3]["message"], "unused variable `h`")  # not swallowing `error: Lean exited ...`

    def test_paths_relative_to_the_repository(self):
        root = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, root)
        (root / "proj" / "Lib").mkdir(parents=True)
        (root / "proj" / "Lib" / "A.lean").write_text("")
        (root / "proj" / ".lake" / "packages" / "dep" / "Dep").mkdir(parents=True)
        (root / "proj" / ".lake" / "packages" / "dep" / "Dep" / "B.lean").write_text("")
        d = la.locate(la.parse(LOG), root / "proj", root)
        self.assertEqual([x["path"] for x in d], ["proj/Lib/A.lean"] * 3 + [None])  # dependencies are not annotated


def diag(level, path, line, msg="m"):
    return {"level": level, "file": path, "path": path, "line": line, "col": 0, "message": msg}


class Commands(unittest.TestCase):
    def test_escaping(self):
        self.assertEqual(la.escape_data("50% a\r\nb"), "50%25 a%0D%0Ab")
        self.assertEqual(la.escape_prop("a:b,c%"), "a%3Ab%2Cc%25")
        (cmd,) = la.annotations([diag("error", "d/A,b.lean", 3, "bad: x, y\n::warning::forged")])
        self.assertEqual(cmd, "::error file=d/A%2Cb.lean,line=3,col=1,title=bad%3A x%2C y::bad: x, y%0A::warning::forged")
        self.assertEqual(len(cmd.splitlines()), 1)  # a message cannot start a line of its own

    def test_limits_order_and_filters(self):
        ds = [diag("warning", "B.lean", i) for i in range(12)] + [diag("error", "A.lean", i) for i in range(15)]
        ds += [diag("info", "A.lean", 99), {**diag("error", "x", 1), "path": None}]
        cmds = la.annotations(ds)
        self.assertEqual([c.split(" ")[0] for c in cmds], ["::error"] * 10 + ["::warning"] * 10)
        self.assertIn("line=0,", cmds[0])
        self.assertEqual(sum("::notice" in c for c in la.annotations(ds, info=True)), 1)

    def test_sorry_as_error(self):
        d = [diag("warning", "A.lean", 1, "declaration uses `sorry`")]
        self.assertTrue(la.annotations(d)[0].startswith("::warning"))
        self.assertTrue(la.annotations(d, sorry_error=True)[0].startswith("::error"))

    def test_raw_log_is_quoted(self):
        q = la.quoted(LOG).splitlines()
        token = re.fullmatch(r"::stop-commands::([0-9a-f]{32})", q[0])[1]
        self.assertEqual(q[-1], f"::{token}::")
        self.assertEqual(q[1:-1], LOG.rstrip().splitlines())
        self.assertNotEqual(token, re.fullmatch(r"::stop-commands::(\w+)", la.quoted("").splitlines()[0])[1])

    def test_summary_is_escaped(self):
        s = la.summary([diag("error", "A.lean", 2, "<script>x</script>\n& more")])
        self.assertIn("&lt;script&gt;", s)
        self.assertNotIn("<script>", s)
        self.assertIn("1 errors, 0 warnings", s)


class Arguments(unittest.TestCase):
    def test_the_command_after_dashes_is_not_parsed(self):
        d = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, d)
        r = subprocess.run([sys.executable, str(TOOLS / "lean_annotate.py"), "--project", d, "--root", d, "--", "echo", "--log", "--info"],
                           text=True, capture_output=True, env=os.environ | {"GITHUB_STEP_SUMMARY": os.devnull})
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("--log --info", r.stdout)  # echo got them; the tool did not


class Build(unittest.TestCase):
    def setUp(self):
        if not shutil.which("lake"):
            if os.environ.get("CI") == "true":
                raise AssertionError("elan is required in CI")
            raise unittest.SkipTest("no elan")
        self.dir = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        shutil.copy(FIXTURES / "lean-toolchain", self.dir)
        (self.dir / "lakefile.toml").write_text('name = "p"\ndefaultTargets = ["Lib"]\n[[lean_lib]]\nname = "Lib"\n')
        (self.dir / "Lib").mkdir()
        (self.dir / "Lib.lean").write_text("import Lib.A\n")

    def run_tool(self, source, *flags):
        (self.dir / "Lib" / "A.lean").write_text(source)
        env = os.environ | {"GITHUB_STEP_SUMMARY": str(self.dir / "summary.md")}
        return subprocess.run([sys.executable, str(TOOLS / "lean_annotate.py"), "--project", self.dir, "--root", self.dir, *flags,
                               "--", "lake", "build"], text=True, capture_output=True, env=env)

    def test_failing_build_is_annotated(self):
        r = self.run_tool('theorem bad (n : Nat) : n + 0 = 0 := by\n  simp\n\ntheorem todo : 2 = 2 := by\n  sorry\n\n'
                          '#eval IO.println "x\\n::error file=Lib/A.lean,line=1::forged"\n')
        self.assertEqual(r.returncode, 1, r.stderr)
        out = r.stdout.splitlines()
        start = next(i for i, l in enumerate(out) if l.startswith("::stop-commands::"))
        end = out.index(f"::{out[start].split('::')[2]}::")
        commands = [l for i, l in enumerate(out) if l.startswith("::") and not start <= i <= end]
        self.assertEqual(commands, ["::group::lake build", "::endgroup::",
                                    "::error file=Lib/A.lean,line=1,col=38,title=unsolved goals::unsolved goals%0An : Nat%0A⊢ n = 0",
                                    "::warning file=Lib/A.lean,line=4,col=9,title=declaration uses `sorry`::declaration uses `sorry`"])
        self.assertIn("::error file=Lib/A.lean,line=1::forged", out[start:end])  # only inside the quoted log
        self.assertIn("unsolved goals", (self.dir / "summary.md").read_text())

    def test_clean_build(self):
        r = self.run_tool("theorem ok : 1 + 1 = 2 := rfl\n", "--sorry-error")
        self.assertEqual(r.returncode, 0, r.stdout)
        self.assertFalse([l for l in r.stdout.splitlines() if l.startswith(("::error", "::warning"))])


if __name__ == "__main__":
    unittest.main()
