"""Hash-pinned cache of one dependency's build outputs, so a project does not rebuild it from source.

    python3 tools/dep_cache.py pack    PROJECT PACKAGE OUT.tgz
    python3 tools/dep_cache.py restore PROJECT PACKAGE [ARCHIVE | URL] [--sha256 HEX] [--check TARGET ...]

`pack` archives what Lake needs to consider PACKAGE's modules up to date: `.lake/build/lib/**` (`.olean`, `.ilean`, `.trace`,
`.hash`) and `.lake/build/ir/**/*.c{,.hash}`, not the `ir/*.setup.json` files (most of the size, absolute paths, not needed). It
embeds `dep-cache.json` with the package, its revision from lake-manifest.json and the project's toolchain, and prints the
archive's SHA-256.

`restore` takes the archive (a path, or an https URL) and the expected SHA-256 from the arguments or from PROJECT/dep-cache.json:

    {"vp-vnp": {"url": "https://...", "sha256": "..."}}

It refuses the archive unless its SHA-256 matches, its revision and toolchain match the project's, and every member is a regular
file or directory under `lib/` or `ir/` with a relative path. It extracts into an empty `.lake/build` of the package, and with
`--check` runs `lake build --no-build TARGET ...`, which fails if Lake would rebuild anything.

Lake trusts `.olean` files: their declarations are not re-checked by the kernel when imported. A cache is for development speed;
a claim that a kernel checked a proof needs a build from source (docs/projects.md).
"""
import argparse
import hashlib
import io
import json
import pathlib
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

MANIFEST = "dep-cache.json"


def package_info(project, name):
    """(build dir, revision) of `name` in the project's lake-manifest.json; the toolchain from lean-toolchain."""
    m = json.loads((project / "lake-manifest.json").read_text())
    for p in m["packages"]:
        if p["name"].strip("«»") == name:
            pkg = project / m.get("packagesDir", ".lake/packages") / name / (p.get("subDir") or "")
            return pkg / ".lake" / "build", p["rev"], (project / "lean-toolchain").read_text().strip()
    sys.exit(f"{name} is not in {project}/lake-manifest.json")


def members(build):
    files = sorted(p for p in (build / "lib").rglob("*") if p.is_file() and not p.is_symlink())
    files += sorted(p for p in (build / "ir").rglob("*") if p.is_file() and not p.is_symlink() and p.name.endswith((".c", ".c.hash")))
    return files


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def pack(project, name, out):
    build, rev, toolchain = package_info(project, name)
    files = members(build)
    if not any(p.suffix == ".olean" for p in files):
        sys.exit(f"no .olean files under {build}/lib: build the project first")
    meta = json.dumps({"package": name, "rev": rev, "toolchain": toolchain, "files": len(files)}, sort_keys=True).encode()
    with open(out, "wb") as raw, tarfile.open(fileobj=raw, mode="w:gz", format=tarfile.PAX_FORMAT) as tar:
        info = tarfile.TarInfo(MANIFEST)
        info.size = len(meta)
        tar.addfile(info, io.BytesIO(meta))
        for p in files:
            info = tar.gettarinfo(p, arcname=p.relative_to(build).as_posix())
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            with open(p, "rb") as f:
                tar.addfile(info, f)
    print(f"{sha256(out)}  {out}  ({len(files)} files, {out.stat().st_size / 1e6:.1f} MB, {name} at {rev[:12]}, {toolchain})")


def fetch(src, dest):
    if src.startswith("https://"):
        with urllib.request.urlopen(src) as r, open(dest, "wb") as f:
            shutil.copyfileobj(r, f, 1 << 20)
        return dest
    if "://" in src:
        sys.exit(f"only https URLs or local paths: {src}")
    return pathlib.Path(src)


def safe(member):
    """A member may only be a regular file or directory with a relative path under lib/ or ir/, or the manifest."""
    path = pathlib.PurePosixPath(member.name)
    if member.name == MANIFEST and member.isfile():
        return True
    return ((member.isfile() or member.isdir()) and not path.is_absolute() and ".." not in path.parts and len(path.parts) > 0
            and path.parts[0] in ("lib", "ir"))


def restore(project, name, src, expected, check):
    build, rev, toolchain = package_info(project, name)
    pins = project / MANIFEST
    pin = json.loads(pins.read_text()).get(name, {}) if pins.exists() else {}
    src, expected = src or pin.get("url"), expected or pin.get("sha256")
    if not src or not expected:
        sys.exit(f"need an archive and its SHA-256 (arguments, or {pins})")
    with tempfile.TemporaryDirectory() as tmp:
        archive = fetch(src, pathlib.Path(tmp) / "archive.tgz")
        if (got := sha256(archive)) != expected.lower():
            sys.exit(f"SHA-256 mismatch: expected {expected}, got {got}; not extracted")
        with tarfile.open(archive, "r:gz") as tar:
            ms = tar.getmembers()
            if bad := [m.name for m in ms if not safe(m)]:
                sys.exit(f"refused: {len(bad)} members outside lib/ and ir/ or not regular files, e.g. {bad[:3]}")
            meta = json.load(tar.extractfile(MANIFEST))
            if (meta["package"], meta["rev"], meta["toolchain"]) != (name, rev, toolchain):
                sys.exit(f"archive is {meta['package']} at {meta['rev'][:12]} on {meta['toolchain']}; project wants {name} at {rev[:12]} on {toolchain}")
            if build.exists() and any(build.iterdir()):
                sys.exit(f"{build} is not empty; remove it first")
            build.mkdir(parents=True, exist_ok=True)
            tar.extractall(build, members=[m for m in ms if m.name != MANIFEST], filter="data")
    print(f"restored {meta['files']} files of {name} at {rev[:12]} into {build}")
    if check:
        r = subprocess.run(["lake", "build", "--no-build", *check], cwd=project, capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"lake would rebuild (exit {r.returncode}):\n{(r.stdout + r.stderr)[-2000:]}")
        print(f"lake build --no-build {' '.join(check)}: up to date")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("pack")
    p.add_argument("project", type=pathlib.Path)
    p.add_argument("package")
    p.add_argument("out", type=pathlib.Path)
    r = sub.add_parser("restore")
    r.add_argument("project", type=pathlib.Path)
    r.add_argument("package")
    r.add_argument("src", nargs="?")
    r.add_argument("--sha256")
    r.add_argument("--check", nargs="+", metavar="TARGET")
    a = ap.parse_args()
    if a.cmd == "pack":
        pack(a.project.resolve(), a.package, a.out.resolve())
    else:
        restore(a.project.resolve(), a.package, a.src, a.sha256, a.check)


if __name__ == "__main__":
    main()
