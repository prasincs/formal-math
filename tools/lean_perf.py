"""Native profile of one Lean file: `perf record` on a single-threaded, synchronous `lean`, report by self and inclusive symbol.

    python3 tools/lean_perf.py PROJECT FILE [--container IMAGE] [--runtime docker|podman] [--out DIR] [--top N]

Runs `lean -j1 -DElab.async=false` (plus the `leanOptions` of lakefile.toml and any `--opt`) with the toolchain and LEAN_PATH of
`lake env` in PROJECT under `perf record -e cpu-clock:u --call-graph dwarf`, then prints `perf report --no-children` (self) and `--children`
(inclusive) by symbol. `cpu-clock` is a software event: it works in a VM without hardware counters and with
kernel.perf_event_paranoid = 2, which forbids kernel samples: hence `:u` (user space only; perf 6.1 does not fall back to it). libleanshared ships with symbols, so the kernel's C++ functions show by name.

Without `perf` on the host, `--container IMAGE` (built from tools/perf/Containerfile) runs perf in a container, with the
toolchain and PROJECT mounted read-only at their host paths, with `--security-opt seccomp=unconfined --cap-add PERFMON`: at paranoid 2, sampling with call
graphs was refused in a container without CAP_PERFMON, both as root and as a normal user. The imports must be built (`lake build`) first.
"""
import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from lean_profile import add_option_args, lean_options  # noqa: E402

ROW = re.compile(r"^\s+(\d+\.\d+)%\s+(?:(\d+\.\d+)%\s+)?(\S+)\s+\[[.k]\]\s+(.*)$")  # children% [self%] dso [.] symbol


def lake_env(project, *cmd):
    return subprocess.run(["lake", "env", *cmd], cwd=project, text=True, capture_output=True, check=True).stdout.strip()


def report(perf, data, children, top):
    """[(percent, dso, symbol)] from `perf report --stdio`, by inclusive (children) or self time."""
    out = subprocess.run([*perf, "report", "-i", str(data), "--stdio", "-g", "none", "--sort", "dso,symbol", "--percent-limit", "0.5",
                          "--children" if children else "--no-children"], text=True, capture_output=True, check=True).stdout
    # [unknown] rows are truncated or unwound-past-the-end stacks (DWARF unwinding copies only the top of each stack), not code
    rows = [(float(m[1]), m[3], short(re.split(r"\s{2,}", m[4].strip())[0])) for m in map(ROW.match, out.splitlines())
            if m and m[3] != "[unknown]"]
    return rows[:top]


def short(sym, width=110):
    """`std::__1::__hash_table<..<..>..>::find<lean::expr>` → `std::__1::__hash_table<…>::find<…>`: template arguments elided."""
    while (t := re.sub(r"<[^<>]*>", "\x00", sym)) != sym:
        sym = t
    sym = re.sub(r"\[abi:\w+\]", "", sym.replace("\x00", "<…>"))
    return sym if len(sym) <= width else sym[: width - 1] + "…"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("project", type=pathlib.Path)
    ap.add_argument("file", type=pathlib.Path)
    ap.add_argument("--container", metavar="IMAGE")
    ap.add_argument("--runtime", default="docker")
    ap.add_argument("--out", type=pathlib.Path, default=pathlib.Path("perf-out"))
    ap.add_argument("--top", type=int, default=25)
    ap.add_argument("--freq", type=int, default=499)
    add_option_args(ap)
    a = ap.parse_args()
    project = a.project.resolve()
    opts = lean_options(project, a.opts, a.no_lakefile)
    file = (project / a.file).resolve() if (project / a.file).exists() else a.file.resolve()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    prefix = pathlib.Path(lake_env(project, "lean", "--print-prefix")).resolve()
    lean_path = lake_env(project, "printenv", "LEAN_PATH")
    lean = [str(prefix / "bin" / "lean"), "-j1", "-DElab.async=false", *opts, str(file)]
    data = out / "perf.data"
    # libleanshared has no frame pointers, so frame-pointer unwinding (-g) stops at the leaf and the inclusive table equals the
    # self table; it has DWARF debug info, so unwind with that.
    record = ["record", "-e", "cpu-clock:u", "-F", str(a.freq), "--call-graph", "dwarf,16384", "-o", str(data), "--", *lean]
    if a.container:
        mounts = sorted({str(prefix), str(project), *(p for p in lean_path.split(":") if p and not p.startswith(str(project)))})
        perf = [a.runtime, "run", "--rm", "--network=none", "--security-opt", "seccomp=unconfined", "--cap-add", "PERFMON", "-e", f"LEAN_PATH={lean_path}",
                "-w", str(project), *(x for m in mounts for x in ("-v", f"{m}:{m}:ro")), "-v", f"{out}:{out}", a.container, "perf"]
    elif shutil.which("perf"):
        perf = ["perf"]
    else:
        sys.exit("no perf on PATH; build tools/perf/Containerfile and pass --container IMAGE")
    r = subprocess.run([*perf, *record], cwd=project, env=os.environ | {"LEAN_PATH": lean_path}, text=True, capture_output=True)
    if r.returncode:
        sys.exit(f"perf record failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    for title, children in (("self", False), ("inclusive (children)", True)):
        rows = report(perf, data, children, a.top)
        if not rows:
            sys.exit(f"empty perf report ({title}); see {data}")
        print(f"\n{title}, % of cpu-clock samples:")
        for pct, dso, sym in rows:
            print(f"{pct:7.2f}  {dso:<22} {sym}")


if __name__ == "__main__":
    main()
