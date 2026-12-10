"""Smoke tests: each tool on a tiny Lean file, asserting on its real output.

    python3 -m unittest discover -s tools/tests -v        (needs elan, which fetches the fixtures' lean-toolchain)

The perf test runs only with `perf` on PATH or LEAN_PERF_IMAGE set to an image built from tools/perf/Containerfile;
`.github/workflows/tools.yml` runs it that way on every change to tools/.
"""
import json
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
        r = tool("lean_profile.py", self.dir, "Slow.lean", 10**6, "--json", self.dir / "out.json", cwd=self.dir)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("no [Elab.command] spans", r.stderr)
        self.assertIn("type checking", r.stdout)  # the totals are still printed
        out = __import__("json").loads((self.dir / "out.json").read_text())
        self.assertEqual(out["rows"], [])
        self.assertIn("type checking", out["totals"])

    def test_errors_keep_the_finished_rows(self):
        (self.dir / "Err.lean").write_text(
            (self.dir / "Slow.lean").read_text() + "\nset_option maxHeartbeats 1 in\ntheorem hb (a b : Nat) : a + b = b + a := by simp [Nat.add_comm]\n"
            "theorem bad : 1 = 2 := rfl\n")
        r = tool("lean_profile.py", self.dir, "Err.lean", 1, cwd=self.dir)
        self.assertEqual(r.returncode, 1)
        self.assertIn("collatz_small", r.stdout)  # finished before the errors: still reported
        self.assertIn("lean failed (", r.stderr)
        self.assertIn("--opt maxHeartbeats=0", r.stderr)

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
        self.assertEqual({k: row[k] for k in ("ms", "kernel_ms", "line", "end_line", "decl")},
                         {"ms": 1000.0, "kernel_ms": 600.0, "line": 3, "end_line": 3, "decl": "t"})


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

    def test_an_ignored_recursive_result_is_not_computed(self):
        # st (2^40) f calls f once in the kernel; computing the ignored results would call it 2^40 times
        evals = {"st (2^40) (fun k => k == 2^40)": "true", "st 0 (fun k => k == 0)": "true", "headOr 7 [3, 1, 2]": "3",
                 "headOr 7 []": "7", "total [3, 1, 2]": "6"}
        out = self.dir / "twin"
        r = tool("lean_twin.py", "IgnoredRec.lean", out, *[x for e in evals for x in ("--eval", e)], "--check", cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr + r.stdout)
        self.assertEqual(dict(line.split(" = ") for line in r.stdout.splitlines()), evals)
        self.assertIn("kernel agrees on all 5 values", r.stderr)
        twin = (out / "Twin.lean").read_text()
        self.assertIn("Nat.twinCases (f 0) (fun m => f (m + 1)) n", twin)
        self.assertIn("List.twinCases d (fun x _ => x) l", twin)
        self.assertIn("List.twinRec 0 (fun x _ r => x + r) l", twin)  # the result is used: still a recursion

    def test_a_definition_after_a_module_comment_is_its_own_block(self):
        # a docstring match must stop at its first -/, or a theorem followed by a /-! ... -/ comment swallows the next def
        src = "/-- doc -/\ntheorem t : True := by\n  trivial\n\n/-! ## section -/\n\n/-- check -/\ndef f : Nat := 1\n"
        heads = [lean_twin.head(b).split()[0] for b in lean_twin.blocks(src)]
        self.assertEqual(heads, ["theorem", "def"])
        self.assertIn("def f : Nat := 1", lean_twin.make_twin(src))

    def test_lazy_cases_rewrite(self):
        self.assertEqual(lean_twin.lazy_cases("Nat.twinRec (f (g 0)) (fun m _ => h m) n"), "Nat.twinCases (f (g 0)) (fun m => h m) n")
        self.assertEqual(lean_twin.lazy_cases("Nat.twinRec z (fun m acc => acc + m) n"), "Nat.twinRec z (fun m acc => acc + m) n")
        self.assertEqual(lean_twin.lazy_cases("My.Nat.twinRec z (fun m _ => m) n"), "My.Nat.twinRec z (fun m _ => m) n")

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


class ProfileParsing(unittest.TestCase):
    """lean_profile.py against a fake `lake` that replays canned Lean output: truncated JSON, a kernel span that includes
    waiting, a command reported twice, a private name and one Lean could not print."""
    FAKE = r'''#!/usr/bin/env python3
import json, sys
def cmd(line, end, head, body=""):
    print(json.dumps({"kind": "trace", "severity": "information", "pos": {"line": line, "column": 0}, "endPos": {"line": end, "column": 0},
                      "fileName": "F.lean", "data": head + body}))
cmd(1, 3, "[Elab.command] [120.0] ✅️ theorem waits : True := by", "\n  [Kernel] [110.0] ✅️ typechecking declarations [waits]")
cmd(5, 6, "[Elab.command] [2.0] ✅️ private def f := 1", "\n  [Elab.definition.value] [1.0] ✅️ _private.F.0.Ns.f")
cmd(5, 6, "[Elab.command] [1.5] ✅️ private def f := 1", "\n  [Elab.definition.value] [1.0] ✅️ _private.F.0.Ns.f")
cmd(8, 8, "[Elab.command] [3.0] ✅️ #eval failed to pretty print term (use 'set_option pp.rawOnError true' for details)")
print('{"kind": "trace", "data": "[Elab.command] [9.0] trunc')
sys.stderr.write("cumulative profiling times:\n\ttype checking 24s\n\tblocked (unaccounted) 108s\n")
'''

    def setUp(self):
        self.dir = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        (self.dir / "bin").mkdir()
        lake = self.dir / "bin" / "lake"
        lake.write_text(self.FAKE)
        lake.chmod(0o755)
        (self.dir / "F.lean").write_text("")

    def test_waiting_names_twins_and_truncation(self):
        env = os.environ | {"PATH": f"{self.dir / 'bin'}:{os.environ['PATH']}"}
        r = subprocess.run([sys.executable, str(TOOLS / "lean_profile.py"), str(self.dir), "F.lean", "1", "--json", str(self.dir / "o.json")],
                           cwd=self.dir, env=env, text=True, capture_output=True)
        self.assertEqual(r.returncode, 1, r.stderr)  # the truncated line makes the table possibly incomplete: a failure
        rows = __import__("json").loads((self.dir / "o.json").read_text())["rows"]
        self.assertEqual([(x["line"], x["name"]) for x in rows], [(1, "waits"), (8, "(line 8)"), (5, "Ns.f (private)")])
        self.assertEqual(rows[2]["ms"], 2000.0)  # of the two reports of one command, the longer
        self.assertRegex(r.stdout, r"110000\.0\* +1  waits")  # 110 s of kernel span against 24 s of kernel time: flagged
        self.assertIn("Lean counts 108000.0 ms as blocked", r.stdout)
        self.assertIn("1 lines of Lean's output were not valid JSON", r.stderr)

    def test_names(self):
        row = lambda d: {"decl": d, "line": 7}
        self.assertEqual(lean_profile.display_name(row("_private.A.B.0.Ns.f")), "Ns.f (private)")
        self.assertEqual(lean_profile.display_name(row("Ns.f")), "Ns.f")
        self.assertEqual(lean_profile.display_name(row("failed to pretty print term (use ...)")), "(line 7)")
        self.assertEqual(lean_profile.suspicious([{"kernel_ms": 30.0}], {}), set())  # no totals: nothing to compare with

    def test_a_command_reported_twice_counts_once(self):
        # as Lean reports some commands of orbit-closure/Bridge.lean: a short name without kernel time, the full name with it
        rows = [{"line": 74, "end_line": 78, "ms": 159.0, "kernel_ms": 0.0, "decl": "Exp.add"},
                {"line": 74, "end_line": 78, "ms": 158.6, "kernel_ms": 12.0, "decl": "MS.Exp.add"},
                {"line": 80, "end_line": 101, "ms": 391.0, "kernel_ms": 21.0, "decl": "MS.Exp.mul"}]
        merged = sorted(lean_profile.merge_twins(rows), key=lambda r: r["line"])
        self.assertEqual([(r["decl"], r["ms"], r["kernel_ms"]) for r in merged], [("MS.Exp.add", 159.0, 12.0), ("MS.Exp.mul", 391.0, 21.0)])


class ReviewFindings(unittest.TestCase):
    """Breaking inputs from an adversarial review of the large-project fixes, each now handled."""

    def fake_lake(self, script):
        d = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, d)
        (d / "bin").mkdir()
        (d / "bin" / "lake").write_text("#!/usr/bin/env python3\nimport json, sys\n" + script)
        (d / "bin" / "lake").chmod(0o755)
        (d / "F.lean").write_text("")
        return d

    def profile(self, d, *args, env=None):
        env = (env or os.environ) | {"PATH": f"{d / 'bin'}:{os.environ['PATH']}"}
        return subprocess.run([sys.executable, str(TOOLS / "lean_profile.py"), str(d), "F.lean", "1", "--json", str(d / "o.json"), *args],
                              cwd=d, env=env, capture_output=True)

    CMD = ('''def cmd(line, col, ms, name, kernel=0.0):
    body = f"\\n  [Kernel] [{kernel}] x typechecking declarations [{name}]" if kernel else ""
    print(json.dumps({"kind": "trace", "pos": {"line": line, "column": col}, "endPos": {"line": line, "column": col + 9},
                      "data": f"[Elab.command] [{ms}] x def {name} := 1" + body}))
''')

    def test_two_commands_on_one_line_stay_two_rows(self):
        d = self.fake_lake(self.CMD + 'cmd(10, 0, 0.5, "Foo.a", 0.005)\ncmd(10, 20, 0.2, "b", 0.18)\n')
        r = self.profile(d)
        rows = json.loads((d / "o.json").read_text())["rows"]
        self.assertEqual(sorted((x["decl"], x["ms"], x["kernel_ms"]) for x in rows), [("Foo.a", 500.0, 5.0), ("b", 200.0, 180.0)], r.stderr)

    def test_stderr_that_is_not_utf8_under_a_c_locale(self):
        d = self.fake_lake(self.CMD + 'cmd(1, 0, 0.3, "μ")\nsys.stderr.buffer.write(b"\\xff\\tsimp 2ms \\xe2\\x9c\\x85\\n")\n')
        r = self.profile(d, env=os.environ | {"LC_ALL": "C", "LANG": "C", "PYTHONUTF8": "0"})
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads((d / "o.json").read_text(encoding="utf-8"))["rows"][0]["decl"], "μ")  # not mangled

    def test_a_message_without_position_and_truncated_output(self):
        d = self.fake_lake(self.CMD + 'cmd(1, 0, 0.3, "a")\nprint(json.dumps({"severity": "error", "data": "no pos"}))\nprint(\'{"kind": "trace", "data": "[Elab\')\n')
        r = self.profile(d)
        self.assertEqual(r.returncode, 1)
        self.assertIn(b"F.lean:?: no pos", r.stderr)  # reported, not a crash
        self.assertIn(b"may be incomplete", r.stderr)

    def test_truncated_output_alone_is_a_failure(self):
        d = self.fake_lake(self.CMD + 'cmd(1, 0, 0.3, "a")\nprint(\'{"kind": "tra\')\n')
        self.assertEqual(self.profile(d).returncode, 1)  # an incomplete table is not a success

    def test_waiting_split_over_rows_and_rows_not_shown(self):
        # 20 s of real kernel time in `a`, 18 s of waiting in `b`: no single span exceeds the file's 20 s, the sum does
        d = self.fake_lake(self.CMD + 'cmd(1, 0, 21, "a", 20)\ncmd(3, 0, 18.1, "b", 18.005)\n'
                           'sys.stderr.write("\\ttype checking 20s\\n\\tblocked (unaccounted) 18s\\n")\n')
        out = self.profile(d).stdout.decode()
        self.assertIn("kernel spans add up to 38005.0 ms, more than the file's kernel time (20000.0 ms)", out)
        d = self.fake_lake(self.CMD + 'cmd(1, 0, 50, "big")\ncmd(3, 0, 30, "waits", 30)\nsys.stderr.write("\\ttype checking 1s\\n")\n')
        out = self.profile(d, "--top", "1").stdout.decode()
        self.assertNotIn("* kernel span", out)  # the flagged row is not shown: no orphaned footnote

    def test_names(self):
        n = lambda d: lean_profile.display_name({"decl": d, "line": 4})
        self.assertEqual(n("_private.Mod.«2025».0.Ns.f"), "Ns.f (private)")
        self.assertEqual(n("_private.«a.b».0.«c.0.d»"), "«c.0.d» (private)")
        self.assertEqual(lean_profile.better_name("f", "failed to pretty print term (use 'set_option pp.rawOnError true')"), "f")
        self.assertEqual(lean_profile.better_name("Ns.f", "_private.Mod.0.Ns.f"), "Ns.f")
        msg = {"pos": {"line": 2, "column": 0}, "data": "[Elab.command] [0.1] x #eval 1\n  [Elab.definition.value] [0.1] x failed to pretty print term"}
        self.assertNotEqual(lean_profile.parse_command(msg)["decl"], "failed")


class Unmatched(unittest.TestCase):
    """lean_timeline.unmatched on synthetic span trees."""
    def tree(self, spec):
        """spec: [(name, t0, t1, parent index)], index 0 the command."""
        nodes = [{"name": n, "t0": a, "t1": b, "parent": p, "kids": []} for n, a, b, p in spec]
        for i, x in enumerate(nodes):
            if x["parent"] is not None:
                nodes[x["parent"]]["kids"].append(i)
        return nodes

    def test_deep_tree(self):
        spec = [("Elab.command: c", 0, 100, None), ("Elab.definition.value: c", 0, 100, 0)]
        spec += [("Elab.step: s", 0, 100, i - 1) for i in range(2, 20000)]
        self.assertEqual(lean_timeline.unmatched(self.tree(spec), 0, {})[0]["ms"], 100)  # no RecursionError

    def test_drill_down_against_the_top_span(self):
        T = self.tree([("Elab.command: c", 0, 1000, None), ("Elab.definition.value: c", 0, 1000, 0),
                       ("Elab.step: a", 0, 510, 1), ("Elab.step: b", 510, 1000, 1), ("Elab.step: a1", 0, 260, 2),
                       ("Elab.step: leaf", 0, 36, 4)])
        u = lean_timeline.unmatched(T, 0, {})[0]
        self.assertEqual((u["span"], u["ms"]), ("Elab.step: a", 1000))  # 510 of 1000; not a1 (260) or the 36 ms leaf

    def test_meta_spans_and_the_kernel_are_not_terms(self):
        T = self.tree([("Elab.command: c", 0, 2000, None), ("Elab.definition.value: c", 0, 1000, 0),
                       ("Elab.step: Lean.calc x", 0, 1000, 1), ("Meta.synthInstance: y", 0, 600, 2), ("Meta.whnf: z", 0, 350, 3),
                       ("Kernel: typechecking declarations [c]", 1000, 2000, 0)])
        us = lean_timeline.unmatched(T, 0, {})
        self.assertEqual([u["span"] for u in us], ["Elab.step: Lean.calc x"])  # not Meta.whnf; the kernel span is not listed

    def test_nearest_matched_line(self):
        T = self.tree([("Elab.command: c", 0, 100, None), ("Elab.definition.value: c", 0, 100, 0), ("Elab.step: have", 0, 100, 1),
                       ("Elab.step: rw", 0, 10, 2), ("Elab.step: term", 10, 90, 2)])
        u = lean_timeline.unmatched(T, 0, {2: 7, 3: 8})[0]
        self.assertEqual((u["span"], u["under_line"]), ("Elab.step: term", 7))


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

    def test_time_on_no_line_is_reported(self):
        out = self.dir / "c.json"
        r = tool("lean_timeline.py", self.dir, "CalcTerm.lean", "calc_term", "--threshold", 0, "--out", out, cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr)
        d = __import__("json").loads(out.read_text())
        self.assertFalse([x for x in d["rows"] if "t" in x])  # a term-mode proof: no tactic, no line
        first = d["unmatched"][0]
        self.assertIn("Lean.calc", first["span"])  # drilled down to the term that took the time
        self.assertIn("Elab.definition.value", first["within"])
        self.assertIn("largest spans on no line", r.stdout)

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
