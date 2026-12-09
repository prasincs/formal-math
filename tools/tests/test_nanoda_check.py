"""nanoda_check.py against a fake nanoda: the control logic and the splicing of tampered copies, without the real kernel.

The fake reads the config nanoda_check writes, compares the export it names with the original line by line, records the
difference, and accepts or rejects according to FAKE_NANODA_MODE.
"""
import json
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

TOOL = pathlib.Path(__file__).resolve().parent.parent / "nanoda_check.py"

FAKE = r'''#!/usr/bin/env python3
import json, os, sys
cfg = json.load(open(sys.argv[1]))
got = open(cfg["export_file_path"], "rb").read().splitlines()
orig = open(os.environ["FAKE_NANODA_ORIG"], "rb").read().splitlines()
diff = [[i, orig[i].decode(), got[i].decode()] for i in range(max(len(got), len(orig)))
        if i >= len(got) or i >= len(orig) or got[i] != orig[i]]
with open(os.environ["FAKE_NANODA_LOG"], "a") as log:
    log.write(json.dumps({"diff": diff, "pp": cfg["pp_declars"], "axioms": cfg["permitted_axioms"]}) + "\n")
if os.environ["FAKE_NANODA_MODE"] == "lax" or not diff:
    print("checked")
    sys.exit(0)
print("error: declaration does not type check", file=sys.stderr)
sys.exit(1)
'''


def export():
    """A minimal lean4export-shaped file: names `A.x`, `A.y`, `A.z` built from string-name records, and three theorems."""
    lines = [{"str": {"pre": 0, "str": "A"}, "in": 1}, {"str": {"pre": 1, "str": "x"}, "in": 2},
             {"str": {"pre": 1, "str": "y"}, "in": 3}, {"str": {"pre": 1, "str": "z"}, "in": 4},
             {"thm": {"name": 2, "type": 10, "value": 20, "levelParams": []}},
             {"thm": {"name": 3, "type": 11, "value": 21, "levelParams": []}},
             {"thm": {"name": 4, "type": 12, "value": 22, "levelParams": []}},
             {"ax": {"name": 9}}]
    return "".join(json.dumps(x, separators=(",", ":")) + "\n" for x in lines)  # compact, as lean4export writes it


class NanodaCheck(unittest.TestCase):
    def setUp(self):
        self.dir = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        self.ex = self.dir / "export"
        self.ex.write_text(export())
        self.fake = self.dir / "nanoda_bin"
        self.fake.write_text(FAKE)
        self.fake.chmod(self.fake.stat().st_mode | stat.S_IXUSR)
        self.log = self.dir / "log.jsonl"

    def check(self, controls, mode="strict"):
        spec = self.dir / "nanoda.json"
        spec.write_text(json.dumps({"module": "M", "theorems": ["A.z"], "show": ["A.x"], "controls": controls}))
        env = os.environ | {"FAKE_NANODA_ORIG": str(self.ex), "FAKE_NANODA_LOG": str(self.log), "FAKE_NANODA_MODE": mode}
        r = subprocess.run([sys.executable, str(TOOL), str(spec), str(self.ex), str(self.fake)], text=True, capture_output=True, env=env)
        runs = [json.loads(line) for line in self.log.read_text().splitlines()] if self.log.exists() else []
        return r, runs

    def test_controls_splice_one_field_and_are_rejected(self):
        r, runs = self.check([["A.y", "A.x", "value"], ["A.z", "A.x", "type"]])
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("RESULT accepted, all controls rejected", r.stdout)
        self.assertEqual(r.stdout.count("REJECTED"), 2)
        first, *controls = runs
        self.assertEqual((first["diff"], first["pp"]), ([], ["A.z", "A.x"]))  # the real export, printing theorems and `show`
        self.assertEqual(first["axioms"], ["propext", "Classical.choice", "Quot.sound"])
        for run, (line, field, value) in zip(controls, [(5, "value", 20), (6, "type", 10)]):
            (i, before, after), = run["diff"]  # exactly one line differs: the target's
            self.assertEqual(i, line)
            self.assertEqual(json.loads(after)["thm"], json.loads(before)["thm"] | {field: value})

    def test_an_accepted_control_fails_the_check(self):
        r, _ = self.check([["A.y", "A.x", "value"]], mode="lax")
        self.assertEqual(r.returncode, 1)
        self.assertIn("ACCEPTED (!)", r.stdout)
        self.assertIn("RESULT FAILED", r.stdout)

    def test_no_controls_is_an_error(self):
        r, _ = self.check([])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("no controls listed", r.stderr)


if __name__ == "__main__":
    unittest.main()
