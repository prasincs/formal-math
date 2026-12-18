"""Where a Lean file spends its time: category totals and a ranked table of declarations.

    python3 tools/lean_profile.py PROJECT FILE [THRESHOLD_MS] [--async] [--top N] [--json OUT] [--opt NAME=VALUE ...]

Runs `lake env lean` from PROJECT (its toolchain, LEAN_PATH, the `leanOptions` of lakefile.toml and any `--opt`) once, with
`-Dprofiler=true` (category totals, on stderr) and `--json -DElab.async=false -Dtrace.profiler=true
-Dtrace.profiler.threshold=THRESHOLD_MS` (trace messages, on stdout). Each top-level `[Elab.command] [t]` message is one
command's wall time, elaboration and kernel together (for `X in cmd` only `cmd` is counted, not the wrapper); the `[Kernel] [t] typechecking declarations [..]` spans inside it are
its kernel time. The imports must be built (`lake build`) first.

`--async` keeps asynchronous elaboration, to show the pitfall: spans then include time spent waiting in the task queue.

Lean's output is read as it arrives, so a module that prints millions of trace lines does not fill memory; lines that are not
valid JSON (Lean killed mid-line) are counted and skipped. When Lean reports errors, the commands that finished are still
listed and the run exits 1; `-DElab.async=false` can exceed `maxHeartbeats` where a normal build does not, so the hint is
`--opt maxHeartbeats=0`. A kernel span longer than the file's whole kernel time is marked `*`: it includes waiting, which
Lean totals as `blocked (unaccounted)`. With no command above the threshold the totals and `--json` are still written, and
the exit code is 1.
"""
import argparse
import json
import pathlib
import re
import signal
import subprocess
import sys
import tempfile
import tomllib

CATEGORIES = ["type checking", "tactic execution", "simp", "interpretation", "typeclass inference", "elaboration", "import"]
SPAN = re.compile(r"^( *)\[([\w.]+)\] \[(\d+(?:\.\d+)?)\] \S+ ?(.*)$")
TOTAL = re.compile(r"^\t(.+?) (\d+(?:\.\d+)?)(ns|us|ms|s)$")
UNIT = {"ns": 1e-6, "us": 1e-3, "ms": 1.0, "s": 1e3}
KEYWORD = re.compile(r"\b(?:def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s:({\[⦃]+)")
AUX = re.compile(r"^(_.*|match_\d+|proof_\d+|eq_\d+|eq_def|eq_unfold|induct|mutual_induct|fun_cases)$")


def owner(name):
    """The user-facing declaration an auxiliary name belongs to: `X._proof_1_k`, `X.match_2`, `X._f` all belong to `X`."""
    if name.startswith("_"):
        return name
    parts = name.split(".")
    for i, p in enumerate(parts):
        if i and AUX.match(p):
            return ".".join(parts[:i])
    return name


OPTION = re.compile(r"^([A-Za-z_][\w.]*)=([^\s]+)$")


def option(s):
    """`--opt NAME=VALUE` → `-DNAME=VALUE`; the name must be an option name, so the argument cannot smuggle in another flag."""
    if not OPTION.match(s):
        raise argparse.ArgumentTypeError(f"expected NAME=VALUE, got {s!r}")
    return f"-D{s}"


def add_option_args(ap):
    ap.add_argument("--opt", dest="opts", action="append", type=option, default=[], metavar="NAME=VALUE",
                    help="a Lean option, after those of lakefile.toml (repeatable)")
    ap.add_argument("--no-lakefile-options", dest="no_lakefile", action="store_true",
                    help="do not read options from the lakefile; use only --opt")


def lean_options(project, extra=(), no_lakefile=False):
    """`-D` flags for the package's `leanOptions` in lakefile.toml, then `extra`. Exits rather than guess where the lakefile's
    options cannot be read: a lakefile.lean (a program), or a `lean_lib` with its own `leanOptions` (they apply only to its
    modules)."""
    if no_lakefile:
        return list(extra)
    toml = project / "lakefile.toml"
    if toml.exists():
        conf = tomllib.loads(toml.read_text())
        if libs := [lib.get("name", "?") for lib in conf.get("lean_lib", []) if lib.get("leanOptions")]:
            sys.exit(f"lean_lib {', '.join(libs)} in {toml} sets its own leanOptions, which apply only to its modules: pass the ones "
                     "that apply to this file with --opt NAME=VALUE and add --no-lakefile-options")
        opts = conf.get("leanOptions", {})
        return [f"-D{k}={str(v).lower() if isinstance(v, bool) else v}" for k, v in opts.items()] + list(extra)
    if (project / "lakefile.lean").exists():
        sys.exit(f"{project}/lakefile.lean is a program, so its leanOptions are not read: pass them with --opt NAME=VALUE and add "
                 "--no-lakefile-options (alone, for none)")
    return list(extra)


def parse_totals(stderr):
    out = {}
    for line in stderr.splitlines():
        m = TOTAL.match(line)
        if m:
            out[m[1]] = out.get(m[1], 0.0) + float(m[2]) * UNIT[m[3]]
    return out


def parse_command(msg):
    """One top-level `[Elab.command]` trace message → row, or None if it is some other trace."""
    lines = msg["data"].splitlines()
    head = SPAN.match(lines[0]) if lines else None
    if not head or head[1] != "" or head[2] != "Elab.command":
        return None
    if re.search(r"\bin$", head[4].rstrip()):  # `set_option .. in cmd`: cmd is reported in its own message, inside this one's time
        return None
    kernel, kernel_names, def_names, stack = 0.0, [], [], []
    for line in lines[1:]:
        m = SPAN.match(line)
        if not m:
            continue
        depth = len(m[1])
        while stack and stack[-1] >= depth:
            stack.pop()
        if m[2] == "Kernel":
            if not stack:  # outermost kernel span only; nested ones are already counted
                kernel += float(m[3])
            stack.append(depth)
            if names := re.search(r"\[([^\]]*)\]\s*$", m[4]):
                kernel_names += [owner(n.strip()) for n in names[1].split(",")]
        elif m[2] in ("Elab.definition.value", "Elab.definition.header") and m[4]:
            if "failed to pretty print" not in m[4]:
                def_names.append(m[4].split()[0])
    kw = KEYWORD.search(msg["data"].split("\n  [", 1)[0])
    name = def_names or ([kw[1]] if kw else []) or kernel_names
    name = name[0] if name else " ".join(head[4].split())[:60]
    pos = msg.get("pos") or {}
    end = msg.get("endPos") or pos
    return {"ms": float(head[3]) * 1e3, "kernel_ms": kernel * 1e3, "line": pos.get("line", 0), "col": pos.get("column", 0),
            "end_line": end.get("line", 0), "end_col": end.get("column", 0), "decl": name}


COMPONENT = re.compile(r"«[^»]*»|[^.]+")


def display_name(row):
    """`_private.Mod.0.Ns.f` → `Ns.f (private)`; a name Lean could not print → the line. Lean writes a private name as
    `_private`, the module, the number 0, then the declaration; a numeric module component would be escaped (`«2025»`), so
    the first bare number is that marker."""
    name = row["decl"]
    if "failed to pretty print" in name or not name.strip():
        return f"(line {row['line']})"
    parts = COMPONENT.findall(name)
    if parts[:1] == ["_private"]:
        mark = next((i for i, p in enumerate(parts) if i and p.isdigit()), None)
        if mark is not None and mark + 1 < len(parts):
            return ".".join(parts[mark + 1:]) + " (private)"
    return name


def better_name(a, b):
    """Of two names for one command: not an unprintable term, not the `_private` form, then the fuller one."""
    return max(a, b, key=lambda n: ("failed to pretty print" not in n, not n.startswith("_private."), n.count("."), len(n)))


def merge_twins(rows):
    """One row per command position. Lean can report a command twice with the same time (in `orbit-closure/Bridge.lean`, 16
    commands: once as `Exp.add` without kernel time, once as `MS.Exp.add` with it; elsewhere a declaration and its private
    twin, or a command and the `run_cmd` it expands to). Keep the longer time, the larger kernel time and the fuller name."""
    best = {}
    for r in rows:
        k = (r["line"], r.get("col", 0), r["end_line"], r.get("end_col", 0))  # two commands on one line stay apart
        if k not in best:
            best[k] = dict(r)
            continue
        b = best[k]
        b["decl"] = better_name(b["decl"], r["decl"])
        b["ms"], b["kernel_ms"] = max(b["ms"], r["ms"]), max(b["kernel_ms"], r["kernel_ms"])
    return list(best.values())


def run(project, file, threshold, asynch, opts=()):
    """Lean's output is read as it arrives, one message at a time, so memory stays bounded however much it prints. Returns
    (rows, totals, errors, exit code, unparsable lines); a failure does not discard the commands that finished."""
    cmd = ["lake", "env", "lean", "--json", "-Dprofiler=true", f"-DElab.async={str(asynch).lower()}", "-Dtrace.profiler=true",
           f"-Dtrace.profiler.threshold={threshold}", *opts, str(file)]
    rows, errors, bad = [], [], 0
    with tempfile.TemporaryFile("w+", encoding="utf-8", errors="replace") as err:  # Lean writes UTF-8 whatever the locale
        p = subprocess.Popen(cmd, cwd=project, stdout=subprocess.PIPE, stderr=err, encoding="utf-8", errors="replace")
        finished = False
        try:
            for line in p.stdout:
                if not line.startswith("{"):
                    continue
                try:
                    msg = json.loads(line)
                except json.JSONDecodeError:
                    bad += 1  # a truncated message, e.g. when Lean was killed mid-line
                    continue
                if not isinstance(msg, dict):
                    bad += 1
                elif msg.get("severity") == "error":
                    errors.append(f"{msg.get('fileName', file)}:{(msg.get('pos') or {}).get('line', '?')}: {str(msg.get('data', ''))[:300]}")
                elif msg.get("kind") == "trace" and isinstance(msg.get("data"), str) and (row := parse_command(msg)):
                    rows.append(row)
            finished = True
        finally:
            if not finished:
                p.kill()  # this script failed while reading: do not leave Lean running
            code = p.wait()
        err.seek(0)
        stderr = err.read()
    if code and not errors:
        errors.append(stderr[-2000:].strip() or f"exit code {code}")
    return merge_twins(rows), parse_totals(stderr), errors, code, bad


def suspicious(rows, totals):
    """Rows whose kernel span is longer than the whole file's kernel time: the span includes waiting, e.g. for equation lemmas
    checked in a background task, which Lean counts as `blocked (unaccounted)`."""
    limit = totals.get("type checking")
    return set() if limit is None else {id(r) for r in rows if r["kernel_ms"] > limit * 1.05 + 1}


def main():
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)  # `| head` ends the output quietly
    for stream in (sys.stdout, sys.stderr):  # Lean names and sources are UTF-8, whatever the locale
        stream.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("project", type=pathlib.Path)
    ap.add_argument("file", type=pathlib.Path)
    ap.add_argument("threshold_ms", type=int, nargs="?", default=10)
    ap.add_argument("--async", dest="asynch", action="store_true", help="keep Elab.async=true (inflated spans; for comparison)")
    ap.add_argument("--top", type=int, default=30)
    ap.add_argument("--json", type=pathlib.Path, help="also write rows and totals here")
    add_option_args(ap)
    a = ap.parse_args()
    project = a.project.resolve()
    file = a.file if a.file.is_absolute() else (pathlib.Path.cwd() / a.file).resolve()
    if not file.exists():
        file = project / a.file
    rows, totals, errors, code, bad = run(project, file, a.threshold_ms, a.asynch, lean_options(project, a.opts, a.no_lakefile))
    rows.sort(key=lambda r: -r["ms"])
    flagged = suspicious(rows, totals)
    if rows:
        shown = rows[: a.top]
        print(f"{'ms':>10} {'kernel ms':>10} {'line':>6}  declaration")
        for r in shown:
            print(f"{r['ms']:10.1f} {r['kernel_ms']:9.1f}{'*' if id(r) in flagged else ' '} {r['line']:6}  {display_name(r)}")
        kernel_sum = sum(r["kernel_ms"] for r in rows)
        print(f"{sum(r['ms'] for r in rows):10.1f} {kernel_sum:10.1f} {'':6}  sum of {len(rows)} commands above {a.threshold_ms} ms")
        blocked = f"; Lean counts {totals['blocked (unaccounted)']:.1f} ms as blocked" if "blocked (unaccounted)" in totals else ""
        if any(id(r) in flagged for r in shown):
            print(f"* kernel span longer than the file's whole kernel time ({totals['type checking']:.1f} ms): it includes waiting" + blocked)
        elif "type checking" in totals and kernel_sum > totals["type checking"] * 1.05 + 1:
            print(f"kernel spans add up to {kernel_sum:.1f} ms, more than the file's kernel time ({totals['type checking']:.1f} ms): "
                  "some of them include waiting" + blocked)
    else:
        print(f"no [Elab.command] spans above {a.threshold_ms} ms", file=sys.stderr)
    if totals:
        print("\ncategory totals (-Dprofiler=true), ms:")
        for c in CATEGORIES + sorted(set(totals) - set(CATEGORIES), key=lambda c: -totals[c]):
            if c in totals:
                print(f"{totals[c]:10.1f}  {c}{'  (kernel)' if c == 'type checking' else ''}"
                      + ("  (waiting on other tasks; inside some spans above)" if c == "blocked (unaccounted)" else ""))
    for r in rows:
        r["name"] = display_name(r)
    if a.json:
        a.json.write_text(json.dumps({"file": str(file), "async": a.asynch, "rows": rows, "totals": totals, "errors": errors,
                                      "exit_code": code, "unparsable_lines": bad}, indent=1), encoding="utf-8")
    if bad:
        print(f"\n{bad} lines of Lean's output were not valid JSON (truncated?) and were skipped: the table may be incomplete",
              file=sys.stderr)
    if errors:
        hint = ("\nhint: -DElab.async=false can exceed maxHeartbeats where an ordinary build does not; retry with --opt maxHeartbeats=0"
                if any("maximum number of heartbeats" in e for e in errors) else "")
        done = "the rows above are the commands that finished" if rows else "no command finished above the threshold"
        sys.exit(f"\nlean failed ({len(errors)} errors; {done}):\n" + "\n".join(errors[:20]) + hint)
    if not rows or bad:
        sys.exit(1)


if __name__ == "__main__":
    main()
