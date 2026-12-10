"""lean_diff.py with a fake implementation, against the real Lean evaluator and kernel on the fixtures' toolchain.

The header defines `even` with an `@[implemented_by]` that lies, so the evaluator and the kernel disagree on `even 3`.
The fake implementation answers correctly unless FAKE_MODE tells it to flip a case, lie like the evaluator, drop a case,
write junk or fail.
"""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOL = pathlib.Path(__file__).resolve().parent.parent / "lean_diff.py"
FIXTURES = pathlib.Path(__file__).resolve().parent / "fixtures"
IN_CI = os.environ.get("CI") == "true"

HEADER = """def fakeEven (_ : Nat) : Bool := true
@[implemented_by fakeEven] def even (n : Nat) : Bool := n % 2 == 0
"""

FAKE = r'''import os, sys
mode = os.environ.get("FAKE_MODE", "ok")
if mode == "fail":
    sys.exit(3)
for line in sys.stdin:
    name, inp = line.rstrip("\n").split("\t")
    op, *xs = inp.split()
    xs = list(map(int, xs))
    v = sum(range(xs[0])) == xs[1] if op == "sum" else (xs[0] % 2 == 0 or mode == "lie")
    if mode == "flip:" + name or (mode == "ge5" and op == "sum" and xs[0] >= 5):
        v = not v
    if mode == "drop:" + name:
        continue
    print(name, "true" if v else "false")
if mode == "junk":
    print("hello")
'''

SHRINK = r'''import json, os, sys
mode = os.environ.get("FAKE_SHRINK", "ok")
if mode == "fail":
    sys.exit(4)
c = json.loads(sys.stdin.read())
op, *xs = c["input"].split()
if op != "sum":
    sys.exit(0)
if mode == "junk":
    print("not json")
    print(json.dumps({"prop": "True"}))
for n in sorted({xs and int(xs[0]) // 2, int(xs[0]) - 1}):
    if n >= 0:
        if mode == "broken":
            print(json.dumps({"prop": "(List.range " + str(n) + ").foldl", "input": "sum %d 0" % n}))
        m = sum(range(n))
        print(json.dumps({"prop": "(List.range %d).foldl (· + ·) 0 = %d" % (n, m), "input": "sum %d %d" % (n, m)}))
'''

SUMS = [("s1", 10, 45), ("s2", 10, 44), ("s3", 100, 4950), ("s4", 7, 0)]


def sum_case(name, n, m):
    return {"name": name, "prop": f"(List.range {n}).foldl (· + ·) 0 = {m}", "input": f"sum {n} {m}"}


EVEN3 = {"name": "e3", "prop": "even 3 = true", "input": "even 3"}


class LeanDiff(unittest.TestCase):
    def setUp(self):
        if not shutil.which("lake"):
            if IN_CI:
                raise AssertionError("lake is required in CI")
            self.skipTest("lake not on PATH")
        self.dir = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        for f in ("lakefile.toml", "lean-toolchain"):
            shutil.copy(FIXTURES / f, self.dir)
        (self.dir / "Header.lean").write_text(HEADER)
        (self.dir / "fake.py").write_text(FAKE)
        (self.dir / "shrink.py").write_text(SHRINK)

    def run_diff(self, cases, mode="ok", *opts, shrink_mode="ok"):
        (self.dir / "cases.jsonl").write_text("".join(json.dumps(c) + "\n" for c in cases))
        out = self.dir / "report.json"
        out.unlink(missing_ok=True)
        p = subprocess.run([sys.executable, str(TOOL), str(self.dir), str(self.dir / "cases.jsonl"),
                            "--header", str(self.dir / "Header.lean"), "--json", str(out), *opts,
                            "--", sys.executable, str(self.dir / "fake.py")],
                           env=os.environ | {"FAKE_MODE": mode, "FAKE_SHRINK": shrink_mode}, capture_output=True, text=True)
        return p, (json.loads(out.read_text()) if out.exists() else None)

    def sums(self):
        return [sum_case(*c) for c in SUMS]

    def test_agreement_is_reported_with_a_kernel_sample(self):
        p, r = self.run_diff(self.sums(), "ok", "--kernel-sample", "2", "--seed", "1")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertEqual((r["cases"], r["false"], r["disagreements"]), (4, 2, []))
        self.assertEqual([s["kernel"] for s in r["sampled"]], ["accepted"] * 2)
        self.assertIn("OK: all agree", p.stdout)

    def test_a_wrong_implementation_is_caught_and_the_kernel_backs_the_evaluator(self):
        p, r = self.run_diff(self.sums(), "flip:s2", "--kernel-sample", "0")
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        self.assertEqual(r["disagreements"], [dict(name="s2", impl=True, eval=False, kernel="accepted", right="evaluator")])
        self.assertEqual(r["sampled"], [])

    def test_a_lying_evaluator_is_caught_by_the_kernel(self):
        p, r = self.run_diff(self.sums() + [EVEN3], "ok", "--kernel-sample", "0")
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        self.assertEqual(r["disagreements"], [dict(name="e3", impl=False, eval=True, kernel="rejected", right="implementation")])
        self.assertIn("implementation is right", p.stdout)

    def test_an_agreement_on_a_wrong_answer_is_caught_in_the_sample(self):
        p, r = self.run_diff(self.sums() + [EVEN3], "lie", "--kernel-sample", "5")
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        self.assertEqual(r["disagreements"], [])
        self.assertEqual({s["name"]: s["kernel"] for s in r["sampled"]}["e3"], "rejected")
        self.assertIn("KERNEL rejected e3", p.stdout)

    def shrink_opts(self, *more):
        return ("--kernel-sample", "0", "--shrink", f"{sys.executable} {self.dir / 'shrink.py'}", *more)

    def test_a_disagreement_shrinks_to_the_smallest_failing_input(self):
        # wrong for every sum with n >= 5; from n = 40 the halving and decrementing shrinker must stop at n = 5
        p, r = self.run_diff([sum_case("big", 40, 780)], "ge5", *self.shrink_opts())
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        row, = r["disagreements"]
        self.assertEqual((row["name"], row["kernel"], row["right"]), ("big", "accepted", "evaluator"))
        self.assertEqual(row["shrunk"], dict(prop="(List.range 5).foldl (· + ·) 0 = 10", input="sum 5 10",
                                             impl=False, eval=True, kernel="accepted", right="evaluator"))
        self.assertEqual(row["shrink_steps"], 3)  # 40 -> 20 -> 10 -> 5 by halving; then neither 2 nor 4 fails
        self.assertNotIn("shrink_note", row)
        self.assertIn("shrunk in 3 step(s) to input 'sum 5 10'", p.stdout)

    def test_shrinking_skips_candidates_that_do_not_elaborate_or_parse(self):
        for mode in ("broken", "junk"):
            with self.subTest(mode=mode):
                p, r = self.run_diff([sum_case("big", 40, 780)], "ge5", *self.shrink_opts(), shrink_mode=mode)
                self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
                self.assertEqual(r["disagreements"][0]["shrunk"]["input"], "sum 5 10")

    def test_the_round_limit_and_a_failing_shrinker_are_reported(self):
        p, r = self.run_diff([sum_case("big", 40, 780)], "ge5", *self.shrink_opts("--shrink-rounds", "1"))
        row, = r["disagreements"]
        self.assertEqual((row["shrunk"]["input"], row["shrink_steps"], row["shrink_note"]),
                         ("sum 20 190", 1, "stopped after --shrink-rounds 1"))
        p, r = self.run_diff([sum_case("big", 40, 780)], "ge5", *self.shrink_opts(), shrink_mode="fail")
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        row, = r["disagreements"]
        self.assertEqual((row["shrink_steps"], row["kernel"]), (0, "accepted"))
        self.assertNotIn("shrunk", row)
        self.assertIn("shrinker exited 4", row["shrink_note"])

    def test_a_case_the_shrinker_cannot_reduce_keeps_its_kernel_verdict(self):
        p, r = self.run_diff(self.sums() + [EVEN3], "ok", *self.shrink_opts())
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        row, = r["disagreements"]
        self.assertEqual((row["name"], row["right"], row["shrink_steps"]), ("e3", "implementation", 0))

    def test_protocol_errors_from_the_implementation(self):
        for mode, msg in [("drop:s3", "did not answer"), ("junk", "unexpected line"), ("fail", "exited 3")]:
            with self.subTest(mode=mode):
                p, r = self.run_diff(self.sums(), mode)
                self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
                self.assertIn(msg, p.stderr)
                self.assertIsNone(r)

    def test_a_case_that_does_not_elaborate_is_named(self):
        p, _ = self.run_diff(self.sums() + [dict(sum_case("bad", 1, 0), prop="(List.range 1).foldl 0 = ")], "ok")
        self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
        self.assertIn("Lean error in case bad", p.stderr)

    def test_malformed_cases_are_refused_before_anything_runs(self):
        bad = [[sum_case("x", 1, 0), sum_case("x", 2, 1)],
               [sum_case("not-a-name", 1, 0)],
               [dict(sum_case("y", 1, 0), input="sum 1\n0")],
               [{"name": "z", "prop": "True"}],
               []]
        for cases in bad:
            with self.subTest(cases=cases):
                p, r = self.run_diff(cases, "fail")
                self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
                self.assertNotIn("exited 3", p.stderr)
                self.assertIsNone(r)


if __name__ == "__main__":
    unittest.main()
