"""Smoke tests: each tool on a tiny Lean file, asserting on its real output.

    python3 -m unittest discover -s tools/tests -v        (needs elan, which fetches the fixtures' lean-toolchain)

The perf test runs only with `perf` on PATH or LEAN_PERF_IMAGE set to an image built from tools/perf/Containerfile;
`.github/workflows/tools.yml` runs it that way on every change to tools/.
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
import lean_profile  # noqa: E402
import lean_perf  # noqa: E402
import lean_timeline  # noqa: E402
import lean_twin  # noqa: E402


def tool(name, *args, cwd):
    return subprocess.run([sys.executable, str(TOOLS / name), *map(str, args)], cwd=cwd, text=True, capture_output=True)


class Fixture(unittest.TestCase):
    def setUp(self):
        self.dir = pathlib.Path(tempfile.mkdtemp())
        shutil.copytree(FIXTURES, self.dir, dirs_exist_ok=True)
        self.addCleanup(shutil.rmtree, self.dir)

    def lean(self, file):
        return subprocess.run(["lean", file], cwd=self.dir, text=True, capture_output=True)


class Profile(Fixture):
    def test_ranks_kernel_heavy_theorem_first(self):
        r = tool("lean_profile.py", self.dir, "Slow.lean", 1, "--json", self.dir / "out.json", cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr)
        first = r.stdout.splitlines()[1].split()
        ms, kernel, line, decl = float(first[0]), float(first[1]), int(first[2]), first[3]
        self.assertEqual((decl, line), ("collatz_small", 7))  # a command starts at its docstring
        rows = {r["decl"]: r for r in __import__("json").loads((self.dir / "out.json").read_text())["rows"]}
        self.assertEqual((rows["collatz_small"]["line"], rows["collatz_small"]["end_line"]), (7, 8))
        self.assertGreater(kernel, 0.8 * ms)  # decide +kernel: nearly all of it is the kernel
        self.assertIn("by_simp", r.stdout)
        decls = [line.split()[3] for line in r.stdout.splitlines()[1:] if re.match(r"\s+\d+\.\d+\s+\d+\.\d+\s+\d+\s", line)]
        self.assertEqual(decls.count("wrapped"), 1)  # `set_option .. in`: the wrapper message is not counted again
        self.assertEqual(len(decls), len(set(decls)))
        totals = dict((m[2], float(m[1])) for m in re.finditer(r"^\s+(\d+\.\d+)  ([a-z ]+?)(?:  \(kernel\))?$", r.stdout, re.M))
        self.assertGreater(totals["type checking"], 0.8 * kernel)  # the category total agrees with the attribution
        self.assertIn("import", totals)

    def test_empty_table_fails(self):
        r = tool("lean_profile.py", self.dir, "Slow.lean", 10**6, cwd=self.dir)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("no [Elab.command] spans", r.stderr)

    def test_lean_error_fails(self):
        (self.dir / "Bad.lean").write_text("theorem bad : 1 = 2 := rfl\n")
        r = tool("lean_profile.py", self.dir, "Bad.lean", cwd=self.dir)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("Bad.lean:1", r.stderr)

    def test_aux_names_belong_to_their_declaration(self):
        for aux, want in [("X._proof_1_k", "X"), ("A.b.match_2", "A.b"), ("f._unsafe_rec", "f"), ("g.eq_1", "g"), ("_example", "_example"),
                          ("Nat.add_comm", "Nat.add_comm")]:
            self.assertEqual(lean_profile.owner(aux), want)

    def test_kernel_spans_nested_in_kernel_spans_count_once(self):
        data = ("[Elab.command] [1.000000] ✅️ theorem t : True := x\n  [Kernel] [0.500000] ✅️ typechecking declarations [t._proof_1]\n"
                "    [Kernel] [0.400000] ✅️ typechecking declarations [t._proof_1_k]\n  [Kernel] [0.100000] ✅️ typechecking declarations [t]")
        row = lean_profile.parse_command({"data": data, "pos": {"line": 3}})
        self.assertEqual(row, {"ms": 1000.0, "kernel_ms": 600.0, "line": 3, "end_line": 3, "decl": "t"})


class Twin(Fixture):
    EVALS = {"sumK [1,2,3,4]": "10", "choose true 7 (shiftN 1 3)": "7", "choose false 7 (shiftN 1 3)": "8", "mix ⟨5, 2⟩": "7",
             "mix ⟨2, 5⟩": "9", "shiftN 3 10": "3072"}

    def test_twin_agrees_with_kernel(self):
        out = self.dir / "twin"
        args = [x for e in self.EVALS for x in ("--eval", e)]
        r = tool("lean_twin.py", "KernelCPS.lean", out, *args, "--check", cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr + r.stdout)
        self.assertEqual(dict(line.split(" = ") for line in r.stdout.splitlines()), self.EVALS)
        self.assertIn("kernel agrees on all 6 values", r.stderr)
        twin = (out / "Twin.lean").read_text()
        self.assertNotRegex(twin, re.compile(r"\.rec\b|motive := fun _ => \(?Nat|^theorem|^example|^#eval|noncomputable", re.M))
        self.assertIn("@[macro_inline] def Pair.twinRec", twin)
        # the check is not vacuous: the kernel rejects a wrong value
        check = (out / "Check.lean").read_text().replace("= (3072) :=", "= (3073) :=")
        (self.dir / "Wrong.lean").write_text(check)
        self.assertNotEqual(self.lean("Wrong.lean").returncode, 0)

    def test_native_twin_runs_where_interpreter_aborts(self):
        n = 3_000_000
        (self.dir / "Deep.lean").write_text((self.dir / "KernelCPS.lean").read_text() + f"\n#eval sumC (List.replicate {n} 1) id\n")
        interp = subprocess.run(["lean", "--tstack=4000000", "Deep.lean"], cwd=self.dir, text=True, capture_output=True)
        self.assertIn("deep recursion was detected at 'interpreter'", interp.stdout + interp.stderr)
        r = tool("lean_twin.py", "KernelCPS.lean", self.dir / "twin", "--eval", f"sumC (List.replicate {n} 1) id", "--eval",
                 f"sumK (List.replicate {n} 1)", cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual([line.split(" = ")[1] for line in r.stdout.splitlines()], [str(n), str(n)])

    def test_motive_is_dropped_with_balanced_parens(self):
        used = set()
        out = lean_twin.rewrite("Foo.Bar.rec (motive := fun (x : (A × B)) => (C x)) (f (g y)) t", used)
        self.assertEqual(out, "Foo.Bar.twinRec (f (g y)) t")
        self.assertEqual(used, {"Foo.Bar"})
        self.assertEqual(lean_twin.rewrite("x.recOn Nat.rec_aux", set()), "x.recOn Nat.rec_aux")

    def test_non_core_import_is_refused(self):
        with self.assertRaises(SystemExit) as e:
            lean_twin.make_twin("import Mathlib\ndef x := 1\n")
        self.assertIn("Mathlib", str(e.exception))


class Timeline(Fixture):
    def test_nested_lines_sit_inside_their_block(self):
        out = self.dir / "t.json"
        r = tool("lean_timeline.py", self.dir, "Nested.lean", "nested", "--threshold", 0, "--out", out, cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr)
        d = __import__("json").loads(out.read_text())
        self.assertEqual((d["decl"], d["line"], d["end_line"]), ("nested", 1, 7))  # from the docstring to the last tactic
        rows = {x["n"]: x for x in d["rows"]}
        self.assertEqual([n for n in rows if "t" in rows[n]], [3, 4, 5, 6, 7])
        self.assertEqual((rows[4]["parent_line"], rows[6]["parent_line"], rows[3]["parent_line"]), (3, 5, None))
        for child, parent in ((4, 3), (6, 5)):
            (a, b), (x, y) = rows[child]["t"], rows[parent]["t"]
            self.assertTrue(x <= a < b <= y, (rows[child]["t"], rows[parent]["t"]))
            self.assertEqual(rows[parent]["kids"], [rows[child]["t"]])
            self.assertAlmostEqual(lean_timeline.own(rows[parent])[0], (y - x) - (b - a), places=6)
        starts = [rows[n]["t"][0] for n in (3, 4, 5, 6, 7)]
        self.assertEqual(starts, sorted(starts))  # synchronous: lines run in source order
        self.assertIn("case", [e["k"] for e in rows[3]["exp"]])  # `have … := by` expands to `refine` and `case`
        self.assertTrue(d["header"][1] <= d["value"][0] and d["after"] == [d["value"][1], d["total"]])
        self.assertIn("5 of 7 lines matched a span", r.stdout)

    def test_unknown_declaration_fails(self):
        r = tool("lean_timeline.py", self.dir, "Nested.lean", "missing", cwd=self.dir)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("no declarations of missing", r.stderr)


class TimelineMatching(unittest.TestCase):
    def test_line_keys(self):
        same = lean_timeline.same
        self.assertTrue(same("have h : b = a :=\n  by\n  rw [h]", "  have h : b = a := by"))
        self.assertTrue(same("rw [map_zero]", "  | zero => rw [map_zero]; exact N.zero_mem"))
        self.assertTrue(same("rw [h]", "    rw [h]; rfl"))
        self.assertTrue(same("show b = a", "  · show b = a"))
        self.assertFalse(same("rw [h]", "rw [h']"))
        self.assertFalse(same("(", "  (by"))

    def test_declaration_lines(self):
        src = "namespace N\n\n/-- doc\n  more -/\n@[simp]\ntheorem foo : True := by\n  trivial\n\n  -- end\ntheorem bar : True := trivial\nend N\n"
        self.assertEqual(lean_timeline.decl_lines(src, "N.foo"), (3, 9))
        self.assertEqual(lean_timeline.decl_lines(src, "bar"), (10, 10))
        with self.assertRaises(SystemExit):
            lean_timeline.decl_lines(src, "baz")


class Options(unittest.TestCase):
    """Which `-D` flags the tools pass to Lean: from lakefile.toml, from --opt, and refusing to guess otherwise."""
    def project(self, **files):
        d = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, d)
        for name, text in files.items():
            (d / name.replace("_", ".")).write_text(text)
        return d

    def test_package_options_then_extra(self):
        d = self.project(lakefile_toml='name = "p"\n[leanOptions]\nautoImplicit = false\nmaxHeartbeats = 400000\n')
        self.assertEqual(lean_profile.lean_options(d, ["-DmaxHeartbeats=0"]), ["-DautoImplicit=false", "-DmaxHeartbeats=400000", "-DmaxHeartbeats=0"])
        self.assertEqual(lean_profile.lean_options(d, ["-Dx=1"], no_lakefile=True), ["-Dx=1"])

    def test_lean_lakefile_is_not_guessed(self):
        d = self.project(lakefile_lean="import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n")
        with self.assertRaises(SystemExit) as e:
            lean_profile.lean_options(d, ["-DautoImplicit=false"])
        self.assertIn("lakefile.lean is a program", str(e.exception))
        self.assertEqual(lean_profile.lean_options(d, ["-DautoImplicit=false"], no_lakefile=True), ["-DautoImplicit=false"])

    def test_library_options_are_not_guessed(self):
        d = self.project(lakefile_toml='name = "p"\n[[lean_lib]]\nname = "L"\nleanOptions = { autoImplicit = false }\n')
        with self.assertRaises(SystemExit) as e:
            lean_profile.lean_options(d)
        self.assertIn("lean_lib L", str(e.exception))

    def test_option_syntax(self):
        self.assertEqual(lean_profile.option("pp.all=true"), "-Dpp.all=true")
        for bad in ("-o=x", "x", "a b=1", "x=", "x=1 2", "x=1\n-o"):
            with self.assertRaises(__import__("argparse").ArgumentTypeError, msg=bad):
                lean_profile.option(bad)

    def test_cli_refuses_a_lean_lakefile_before_running_lean(self):
        d = self.project(lakefile_lean="import Lake\nopen Lake DSL\npackage p\n", **{"A_lean": "theorem t : True := trivial\n"})
        for name, args in (("lean_profile.py", []), ("lean_timeline.py", ["t"])):
            r = tool(name, d, "A.lean", *args, cwd=d)
            self.assertNotEqual(r.returncode, 0, name)
            self.assertIn("--no-lakefile-options", r.stderr, name)
        r = tool("lean_profile.py", d, "A.lean", "--opt=-o=1", cwd=d)
        self.assertIn("expected NAME=VALUE", r.stderr)


class PerfReport(unittest.TestCase):
    def test_template_arguments_elided(self):
        self.assertEqual(lean_perf.short("std::__1::__hash_table<std::__1::pair<a, b<c>>, d>::find<lean::expr>"), "std::__1::__hash_table<…>::find<…>")
        self.assertEqual(lean_perf.short("f[abi:ne220104]<int>"), "f<…>")


@unittest.skipUnless(shutil.which("perf") or os.environ.get("LEAN_PERF_IMAGE"), "needs perf on PATH or LEAN_PERF_IMAGE")
class Perf(Fixture):
    def test_kernel_symbols_in_report(self):
        image = os.environ.get("LEAN_PERF_IMAGE")
        r = tool("lean_perf.py", self.dir, "Slow.lean", "--out", self.dir / "perf", *(["--container", image] if image else []), cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr)
        self_part = r.stdout.split("inclusive")[0]
        rows = re.findall(r"^\s+(\d+\.\d+)  (\S+)\s+(.+)$", self_part, re.M)
        self.assertTrue(rows, r.stdout)
        self.assertTrue(any("libleanshared" in dso and "lean::" in sym for _, dso, sym in rows), r.stdout)
        inclusive = re.findall(r"^\s+(\d+\.\d+)  ", r.stdout.split("inclusive")[1], re.M)
        # call chains are unwound: callers (main, the frontend) cover most samples, far above any single leaf
        self.assertGreater(max(map(float, inclusive)), 50.0, r.stdout)
        self.assertGreater(max(map(float, inclusive)), 2 * max(float(p) for p, _, _ in rows), r.stdout)


if __name__ == "__main__":
    unittest.main()
