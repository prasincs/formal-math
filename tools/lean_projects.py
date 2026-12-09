"""The Lean projects a change touches, as a JSON list for a CI matrix.

    python3 tools/lean_projects.py [--base REV] [--root DIR]

A project is a top-level folder with a lakefile (`lakefile.toml` or `lakefile.lean`). With `--base`, it lists the projects
with a file changed between REV and HEAD (`git diff REV...HEAD`), plus the projects that depend on one of those through a
`path` requirement in their `lakefile.toml`; all of them when the build machinery changed (the files in ALWAYS); without
`--base`, all of them. Prints `[]` when nothing needs building.

Paths are read with `--no-renames -z`: a file moved out of a project counts for the project it left, and a non-ASCII name is
not quoted. In a pull request's merge checkout, pass `--base HEAD^1`: the merge commit's first parent is the base the PR was
merged onto, so the diff is the PR's own change even if the base branch moved on or was rewritten.
"""
import argparse
import json
import pathlib
import subprocess
import sys
import tomllib

ALWAYS = {"tools/lean_annotate.py", "tools/lean_projects.py", ".github/workflows/lean.yml"}


def projects(root):
    return sorted(p.name for p in root.iterdir() if p.is_dir() and ((p / "lakefile.toml").is_file() or (p / "lakefile.lean").is_file()))


def dependents(root, names):
    """{project: projects it requires by a local `path`}, from lakefile.toml (a lakefile.lean is a program and is not read)."""
    deps = {}
    for p in names:
        toml = root / p / "lakefile.toml"
        try:
            reqs = tomllib.loads(toml.read_text()).get("require", []) if toml.is_file() else []
        except tomllib.TOMLDecodeError:  # a broken lakefile: its own project is picked when it changes, and its build fails
            reqs = []
        deps[p] = {(root / p / r["path"]).resolve().name for r in reqs if isinstance(r, dict) and "path" in r}
    return deps


def touched(root, base):
    all_ = projects(root)
    if base is None:
        return all_
    if not base:
        sys.exit("--base is empty")
    r = subprocess.run(["git", "diff", "--name-only", "--no-renames", "--relative", "-z", f"{base}...HEAD"], cwd=root, capture_output=True)
    if r.returncode:
        sys.exit(f"git diff {base}...HEAD failed: {r.stderr.decode(errors='replace').strip()}")
    changed = [p.decode(errors="surrogateescape") for p in r.stdout.split(b"\0") if p]
    if ALWAYS & set(changed):
        return all_
    picked = {p for p in all_ if any(c.startswith(p + "/") for c in changed)}
    deps = dependents(root, all_)
    while True:  # projects requiring a picked project, transitively
        more = {p for p in all_ if deps[p] & picked} - picked
        if not more:
            return sorted(picked)
        picked |= more


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--base", help="the revision to compare HEAD with (in a pull request's merge checkout: HEAD^1)")
    ap.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    a = ap.parse_args()
    print(json.dumps(touched(a.root.resolve(), a.base)))


if __name__ == "__main__":
    main()
