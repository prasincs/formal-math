"""Where a whole `lake build` spends its time: the heaviest modules, how many ran at once, and the longest chain of imports.

    python3 tools/lake_buildtime.py PROJECT [--from MODULE] [--top N] [--json OUT] -- lake build [TARGETS ...]
    python3 tools/lake_buildtime.py PROJECT --log build.log [--from MODULE]

Lake prints `✔ [n/N] Built Mod (12s)` for each module it compiles (also `⚠`, and `✖ ... Building Mod` for a failure); the time
is that module's own compile. Run through this tool, each line is stamped on arrival, so a module ran from (stamp - time) to
stamp; from a saved `--log` only the times are known. Imports are read from the sources under PROJECT (`import A.B` →
`A/B.lean`); a module with no source there (Mathlib, a dependency) counts as already built.

- **chain**: the import path whose compile times add up to the most. No number of cores builds faster than that, so when it
  is close to the wall time the build is chain-bound. Lake's times are rounded down to a second above 10 s.
- **--from MODULE**: the cost of editing MODULE: it and every module importing it, transitively, must be rebuilt. Prints their
  summed time and the longest chain starting at MODULE, the wall-time floor of an edit-and-build loop on that file.
- **parallelism**: summed compile time / wall time, and the most modules running at once (with a timed run).

Modules Lake replayed or restored from a cache took no compile time and are not counted; time a cold build.
"""
import argparse
import json
import pathlib
import re
import signal
import subprocess
import sys
import time

BUILT = re.compile(r"^[✔⚠✖ℹ] \[\d+/\d+\] (?:\(Optional\) )?(?:Built|Building) ([^\s:]+) \((\d+)(?:\.(\d))?(ms|s)\)\s*$")
IMPORT = re.compile(r"^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$")


def parse(lines):
    """[(stamp or None, text)] → {module: (seconds, stamp or None)}; a module built twice keeps its last time."""
    out = {}
    for stamp, text in lines:
        if m := BUILT.match(text.rstrip("\n")):
            n = int(m[2]) + (int(m[3]) / 10 if m[3] else 0)
            out[m[1]] = (n / 1000 if m[4] == "ms" else n, stamp)
    return out


def imports(path):
    """Modules imported by a Lean file: its header's `import` lines, up to the first command."""
    names, block = [], 0
    for line in path.read_text(errors="replace").splitlines():
        s = line.strip()
        if block or s.startswith("/-"):
            block += s.count("/-") - s.count("-/")
            continue
        if not s or s.startswith("--") or s in ("module", "prelude"):
            continue
        if m := IMPORT.match(s):
            names += [n for n in m[1].split("--")[0].split() if n]
            continue
        break
    return names


def graph(project, modules):
    """{module: [imported modules with a source under project]}, for `modules` and everything they import there."""
    g, todo = {}, list(modules)
    while todo:
        m = todo.pop()
        if m in g:
            continue
        src = project / (m.replace(".", "/") + ".lean")
        g[m] = [i for i in imports(src) if (project / (i.replace(".", "/") + ".lean")).is_file()] if src.is_file() else []
        todo += g[m]
    return g


def longest(g, cost, start=None):
    """The import path with the largest summed cost: from any module (start=None), or only paths through `start`'s importers
    that begin at `start` (the rebuild after editing it). Returns (seconds, [modules, imported first])."""
    if start is None:
        best = {}

        def up(m):  # longest chain ending at m, through its imports
            if m not in best:
                prev = max((up(i) for i in g.get(m, [])), default=(0.0, []))
                best[m] = (prev[0] + cost.get(m, 0.0), prev[1] + [m])
            return best[m]
        return max((up(m) for m in g), default=(0.0, []))
    users = {}
    for m, ims in g.items():
        for i in ims:
            users.setdefault(i, []).append(m)
    best = {}

    def down(m):  # longest chain starting at m, through its importers
        if m not in best:
            nxt = max((down(u) for u in users.get(m, [])), default=(0.0, []))
            best[m] = (cost.get(m, 0.0) + nxt[0], [m] + nxt[1])
        return best[m]
    return down(start)


def downstream(g, start):
    users = {}
    for m, ims in g.items():
        for i in ims:
            users.setdefault(i, []).append(m)
    seen, todo = set(), [start]
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += users.get(m, [])
    return seen


def concurrency(built):
    """(most modules running at once, [modules running per 10 s bucket]) from stamped times."""
    spans = [(s - t, s) for t, s in built.values() if s is not None]
    if not spans:
        return None, []
    ev = sorted([(a, 1) for a, _ in spans] + [(b, -1) for _, b in spans], key=lambda e: (e[0], e[1]))
    run = peak = 0
    for _, d in ev:
        run += d
        peak = max(peak, run)
    end = max(b for _, b in spans)
    buckets = [sum(max(0.0, min(b, k + 10) - max(a, k)) for a, b in spans) / 10 for k in range(0, int(end) + 1, 10)]
    return peak, [round(x, 1) for x in buckets]


def run(project, cmd):
    """Run the build, stamping each output line with seconds since the start; echo it."""
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", bufsize=1)
    lines = []
    for line in p.stdout:
        lines.append((time.monotonic() - t0, line))
        sys.stdout.write(line)
    return lines, p.wait(), time.monotonic() - t0


def main():
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("project", type=pathlib.Path)
    ap.add_argument("--log", type=pathlib.Path, help="read a saved `lake build` log instead of running a command")
    ap.add_argument("--from", dest="start", metavar="MODULE", help="the rebuild cost of editing MODULE")
    ap.add_argument("--top", type=int, default=15)
    ap.add_argument("--json", type=pathlib.Path, help="also write the numbers here")
    argv = sys.argv[1:]
    split = argv.index("--") if "--" in argv else len(argv)
    a, cmd = ap.parse_args(argv[:split]), argv[split + 1:]  # the build command, after `--`, is never parsed as options
    if bool(cmd) == bool(a.log):
        ap.error("give either a command after -- or --log")
    project = a.project.resolve()
    if a.log:
        lines, status, wall = [(None, line) for line in a.log.read_text(errors="replace").splitlines()], 0, None
    else:
        lines, status, wall = run(project, cmd)
    built = parse(lines)
    if not built:
        sys.exit("no `Built <module> (<time>)` lines: nothing was compiled (cached or up to date?)")
    cost = {m: t for m, (t, _) in built.items()}
    g = graph(project, list(built) + ([a.start] if a.start else []))
    total, (chain_s, chain) = sum(cost.values()), longest(g, cost)
    peak, buckets = concurrency(built)
    print(f"\n{len(built)} modules compiled, {total:.1f} module-seconds" + (f", {wall:.1f} s wall" if wall else ""))
    if wall:
        print(f"parallelism: mean {total / wall:.1f} modules at once, peak {peak}")
    print(f"longest import chain: {chain_s:.1f} s" + (f" ({chain_s / wall:.0%} of the wall time)" if wall else "") + f", {len(chain)} modules")
    for m in chain:
        print(f"  {cost.get(m, 0.0):8.1f}  {m}")
    print(f"\nheaviest modules:")
    for m, t in sorted(cost.items(), key=lambda kv: -kv[1])[: a.top]:
        print(f"  {t:8.1f}  {m}")
    out = {"modules": cost, "total_s": total, "wall_s": wall, "peak": peak, "running_per_10s": buckets, "chain_s": chain_s, "chain": chain}
    if a.start:
        if a.start not in g or not (project / (a.start.replace(".", "/") + ".lean")).is_file():
            sys.exit(f"{a.start}: no source under {project}")
        down = downstream(g, a.start)
        floor, path = longest(g, cost, a.start)
        missing = sorted(m for m in down if m not in cost)
        print(f"\nediting {a.start}: {len(down)} modules rebuild, {sum(cost.get(m, 0.0) for m in down):.1f} module-seconds; "
              f"chain floor {floor:.1f} s: {' → '.join(path)}")
        if missing:
            print(f"  ({len(missing)} of them have no time in this log, e.g. {missing[0]}: counted as 0)")
        out["from"] = {"module": a.start, "rebuild": sorted(down), "module_seconds": sum(cost.get(m, 0.0) for m in down), "floor_s": floor, "path": path}
    if a.json:
        a.json.write_text(json.dumps(out, indent=1))
    sys.exit(status)


if __name__ == "__main__":
    main()
