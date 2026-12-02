"""dep_cache.py on a fake project (no Lean needed): what is packed, and every refusal of restore."""
import hashlib
import io
import json
import pathlib
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

TOOL = pathlib.Path(__file__).resolve().parent.parent / "dep_cache.py"
REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


def run(*args):
    return subprocess.run([sys.executable, str(TOOL), *map(str, args)], text=True, capture_output=True)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


class DepCache(unittest.TestCase):
    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.project = self.tmp / "proj"
        self.build = self.project / ".lake/packages/dep/sub/.lake/build"
        manifest = {"packagesDir": ".lake/packages", "packages": [{"name": "«dep»", "rev": REV, "subDir": "sub"}]}
        files = {"lib/lean/A.olean": b"olean", "lib/lean/A.trace": b"{}", "lib/lean/A.olean.hash": b"1", "lib/lean/B/C.ilean": b"x",
                 "ir/A.c": b"int a;", "ir/A.c.hash": b"2", "ir/A.setup.json": b'{"abs": "/home/x"}'}
        for rel, data in files.items():
            (self.build / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.build / rel).write_bytes(data)
        (self.project / "lake-manifest.json").write_text(json.dumps(manifest))
        (self.project / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n")
        self.archive = self.tmp / "dep.tgz"
        r = run("pack", self.project, "dep", self.archive)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertTrue(r.stdout.startswith(sha(self.archive)))

    def wipe(self):
        shutil.rmtree(self.build)

    def test_packs_lib_and_c_but_not_setup_json(self):
        with tarfile.open(self.archive) as t:
            names = set(t.getnames())
            meta = json.load(t.extractfile("dep-cache.json"))
        self.assertEqual(names, {"dep-cache.json", "lib/lean/A.olean", "lib/lean/A.trace", "lib/lean/A.olean.hash", "lib/lean/B/C.ilean",
                                 "ir/A.c", "ir/A.c.hash"})
        self.assertEqual(meta, {"package": "dep", "rev": REV, "toolchain": "leanprover/lean4:v4.33.1", "files": 6})

    def test_round_trip_restores_identical_bytes(self):
        before = {p.relative_to(self.build): p.read_bytes() for p in self.build.rglob("*") if p.is_file() and p.suffix != ".json"}
        self.wipe()
        r = run("restore", self.project, "dep", self.archive, "--sha256", sha(self.archive))
        self.assertEqual(r.returncode, 0, r.stderr)
        after = {p.relative_to(self.build): p.read_bytes() for p in self.build.rglob("*") if p.is_file()}
        self.assertEqual(after, before)

    def test_pin_file_supplies_source_and_hash(self):
        (self.project / "dep-cache.json").write_text(json.dumps({"dep": {"url": str(self.archive), "sha256": sha(self.archive)}}))
        self.wipe()
        self.assertEqual(run("restore", self.project, "dep").returncode, 0)
        self.assertTrue((self.build / "lib/lean/A.olean").exists())

    def refused(self, *args, why):
        r = run("restore", self.project, "dep", *args)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn(why, r.stderr)
        self.assertFalse(self.build.exists() and any(self.build.iterdir()), "nothing may be extracted")

    def test_hash_mismatch_refused(self):
        self.wipe()
        self.refused(self.archive, "--sha256", "0" * 64, why="SHA-256 mismatch")

    def test_missing_hash_refused(self):
        self.wipe()
        self.refused(self.archive, why="need an archive and its SHA-256")

    def test_plain_http_refused(self):
        self.wipe()
        self.refused("http://example.invalid/a.tgz", "--sha256", "0" * 64, why="only https")

    def test_other_revision_refused(self):
        m = json.loads((self.project / "lake-manifest.json").read_text())
        m["packages"][0]["rev"] = "0" * 40
        (self.project / "lake-manifest.json").write_text(json.dumps(m))
        self.wipe()
        self.refused(self.archive, "--sha256", sha(self.archive), why="project wants dep at 000000000000")

    def test_non_empty_build_refused(self):
        r = run("restore", self.project, "dep", self.archive, "--sha256", sha(self.archive))
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("is not empty", r.stderr)

    def test_unsafe_members_refused(self):
        meta = json.dumps({"package": "dep", "rev": REV, "toolchain": "leanprover/lean4:v4.33.1", "files": 1}).encode()
        for name, kind in [("../escape", tarfile.REGTYPE), ("/abs", tarfile.REGTYPE), ("lib/../../x", tarfile.REGTYPE),
                           ("lakefile.lean", tarfile.REGTYPE), ("lib/link", tarfile.SYMTYPE), ("lib/hard", tarfile.LNKTYPE)]:
            with self.subTest(name=name):
                bad = self.tmp / "bad.tgz"
                with tarfile.open(bad, "w:gz") as t:
                    for n, data in (("dep-cache.json", meta),):
                        i = tarfile.TarInfo(n); i.size = len(data); t.addfile(i, io.BytesIO(data))
                    i = tarfile.TarInfo(name); i.type = kind
                    if kind == tarfile.REGTYPE:
                        i.size = 1; t.addfile(i, io.BytesIO(b"x"))
                    else:
                        i.linkname = "/etc/passwd"; t.addfile(i)
                if self.build.exists():
                    self.wipe()
                self.refused(bad, "--sha256", sha(bad), why="refused")
                self.assertFalse((self.tmp / "escape").exists())


if __name__ == "__main__":
    unittest.main()
