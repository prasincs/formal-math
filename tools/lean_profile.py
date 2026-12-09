"""Where a Lean file spends its time: category totals and a ranked table of declarations.

    python3 tools/lean_profile.py PROJECT FILE [THRESHOLD_MS] [--async] [--top N] [--json OUT] [--opt NAME=VALUE ...]

Runs `lake env lean` from PROJECT (its toolchain, LEAN_PATH, the `leanOptions` of lakefile.toml and any `--opt`) once, with
`-Dprofiler=true` (category totals, on stderr) and `--json -DElab.async=false -Dtrace.profiler=true
-Dtrace.profiler.threshold=THRESHOLD_MS` (trace messages, on stdout). Each top-level `[Elab.command] [t]` message is one
command's wall time, elaboration and kernel together (for `X in cmd` only `cmd` is counted, not the wrapper); the `[Kernel] [t] typechecking declarations [..]` spans inside it are
its kernel time. The imports must be built (`lake build`) first.

`--async` keeps asynchronous elaboration, to show the pitfall: spans then include time spent waiting in the task queue.
"""
import argparse
import json
import pathlib
import re
import signal
import subprocess
import sys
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
            def_names.append(m[4].split()[0])
    kw = KEYWORD.search(msg["data"].split("\n  [", 1)[0])
    name = def_names or ([kw[1]] if kw else []) or kernel_names
    name = name[0] if name else " ".join(head[4].split())[:60]
    end = (msg.get("endPos") or msg["pos"])["line"]
    return {"ms": float(head[3]) * 1e3, "kernel_ms": kernel * 1e3, "line": msg["pos"]["line"], "end_line": end, "decl": name}


def run(project, file, threshold, asynch, opts=()):
    cmd = ["lake", "env", "lean", "--json", "-Dprofiler=true", f"-DElab.async={str(asynch).lower()}", "-Dtrace.profiler=true",
           f"-Dtrace.profiler.threshold={threshold}", *opts, str(file)]
    r = subprocess.run(cmd, cwd=project, text=True, capture_output=True)
    rows, errors = [], []
    for line in r.stdout.splitlines():
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("severity") == "error":
            errors.append(f"{msg['fileName']}:{msg['pos']['line']}: {msg['data'][:300]}")
        elif msg.get("kind") == "trace" and (row := parse_command(msg)):
            rows.append(row)
    if r.returncode or errors:
        sys.exit("lean failed:\n" + "\n".join(errors or [r.stderr[-2000:]]))
    return rows, parse_totals(r.stderr)


def main():
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)  # `| head` ends the output quietly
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
    rows, totals = run(project, file, a.threshold_ms, a.asynch, lean_options(project, a.opts, a.no_lakefile))
    if not rows:
        sys.exit(f"no [Elab.command] spans above {a.threshold_ms} ms")
    rows.sort(key=lambda r: -r["ms"])
    print(f"{'ms':>10} {'kernel ms':>10} {'line':>6}  declaration")
    for r in rows[: a.top]:
        print(f"{r['ms']:10.1f} {r['kernel_ms']:10.1f} {r['line']:6}  {r['decl']}")
    print(f"{sum(r['ms'] for r in rows):10.1f} {sum(r['kernel_ms'] for r in rows):10.1f} {'':6}  sum of {len(rows)} commands above {a.threshold_ms} ms")
    print("\ncategory totals (-Dprofiler=true), ms:")
    for c in CATEGORIES + sorted(set(totals) - set(CATEGORIES), key=lambda c: -totals[c]):
        if c in totals:
            print(f"{totals[c]:10.1f}  {c}{'  (kernel)' if c == 'type checking' else ''}")
    if a.json:
        a.json.write_text(json.dumps({"file": str(file), "async": a.asynch, "rows": rows, "totals": totals}, indent=1))


if __name__ == "__main__":
    main()
