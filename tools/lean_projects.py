"""The Lean projects a change touches, as a JSON list for a CI matrix.

    python3 tools/lean_projects.py [--base REV]

A project is a top-level folder with a lakefile (`lakefile.toml` or `lakefile.lean`). With `--base`, it lists the projects
with a file changed between REV and HEAD (`git diff REV...HEAD`), or all of them when the build machinery itself changed
(the files in ALWAYS); without it, all of them. Prints `[]` when nothing needs building.
"""
import argparse
import json
import pathlib
import subprocess
import sys

ALWAYS = {"tools/lean_annotate.py", "tools/lean_projects.py", ".github/workflows/lean.yml"}


def projects(root):
    return sorted(p.name for p in root.iterdir() if p.is_dir() and ((p / "lakefile.toml").is_file() or (p / "lakefile.lean").is_file()))


def touched(root, base):
    all_ = projects(root)
    if base is None:
        return all_
    r = subprocess.run(["git", "diff", "--name-only", f"{base}...HEAD"], cwd=root, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"git diff {base}...HEAD failed: {r.stderr.strip()}")
    changed = [line for line in r.stdout.splitlines() if line]
    if ALWAYS & set(changed):
        return all_
    return [p for p in all_ if any(c.startswith(p + "/") for c in changed)]


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--base", help="the revision to compare HEAD with (a pull request's base)")
    ap.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    a = ap.parse_args()
    print(json.dumps(touched(a.root.resolve(), a.base)))


if __name__ == "__main__":
    main()
