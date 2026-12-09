"""Inline GitHub annotations for Lean errors and warnings: run a build, or read its log, and annotate each diagnostic's line.

    python3 tools/lean_annotate.py [--project DIR] [--info] [--sorry-error] -- lake build [TARGETS ...]
    python3 tools/lean_annotate.py [--project DIR] --log build.log

Lake prints each diagnostic as `error: Foo/Bar.lean:12:4: first line` followed by the rest of the message, up to the next line
Lake itself writes (another diagnostic, a `✔ [n/N]` progress line, `trace:`, `Some required targets ...`). This tool parses that,
and emits one `::error` / `::warning` workflow command per diagnostic with the file path relative to the repository root, so
GitHub shows it on the line in the pull request. It also writes every diagnostic to the job summary (`$GITHUB_STEP_SUMMARY`),
since GitHub shows at most 10 error and 10 warning annotations per step: errors come first, then warnings, in file order.

Security: a build log contains text the project controls (`#eval IO.println "::set-output ..."`, a message spanning lines). The
raw log is printed between `::stop-commands::TOKEN` and `::TOKEN::`, with a random TOKEN, so none of it is run as a workflow
command; annotation messages and properties are escaped as the workflow-command format requires.

`--sorry-error` reports `declaration uses 'sorry'` as an error. `--info` also annotates `info:` messages (as notices). Exits
with the build's status (with `--log`: 1 if there are errors). Files outside the repository (dependencies) are listed in the
summary but not annotated.
"""
import argparse
import html
import os
import pathlib
import re
import secrets
import subprocess
import sys

DIAG = re.compile(r"^(error|warning|info): (?:\./)*(.+?\.lean):(\d+):(\d+): ?(.*)$")
LAKE_LINE = re.compile(r"^(?:(?:error|warning|info|trace): |[✔✖⚠ℹ] \[\d+/\d+\] |Some required targets|Build completed|"
                       r"Build failed|- [\w.«»]+$)")
LIMIT = 10  # annotations of each severity GitHub shows per step


def parse(log):
    """Lake's output → [{level, file, line, col, message}] in order of appearance."""
    out, cur = [], None
    for raw in log.splitlines():
        if m := DIAG.match(raw):
            cur = {"level": m[1], "file": m[2], "line": int(m[3]), "col": int(m[4]), "message": m[5]}
            out.append(cur)
        elif cur is not None and not LAKE_LINE.match(raw):
            cur["message"] += "\n" + raw
        else:
            cur = None
    for d in out:
        d["message"] = d["message"].rstrip()
    return out


def escape_data(s):
    return s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def escape_prop(s):
    return escape_data(s).replace(":", "%3A").replace(",", "%2C")


def locate(diags, project, root):
    """Add `path`: the file relative to the repository root, or None for a file outside it (a dependency)."""
    for d in diags:
        p = (project / d["file"]).resolve()
        d["path"] = p.relative_to(root).as_posix() if p.is_relative_to(root) and p.is_file() and ".lake" not in p.relative_to(root).parts else None
    return diags


def severity(d, sorry_error):
    if d["level"] == "warning" and sorry_error and "declaration uses 'sorry'" in d["message"].replace("`", "'"):
        return "error"
    return {"error": "error", "warning": "warning", "info": "notice"}[d["level"]]


def annotations(diags, sorry_error=False, info=False):
    """The workflow commands, errors first, at most LIMIT of each severity (the rest are in the summary only)."""
    picked = [(severity(d, sorry_error), d) for d in diags if d["path"] and (info or d["level"] != "info")]
    order = {"error": 0, "warning": 1, "notice": 2}
    picked.sort(key=lambda sd: (order[sd[0]], sd[1]["path"], sd[1]["line"]))
    seen, out = {}, []
    for sev, d in picked:
        seen[sev] = seen.get(sev, 0) + 1
        if seen[sev] <= LIMIT:
            title = d["message"].split("\n", 1)[0][:120]
            out.append(f"::{sev} file={escape_prop(d['path'])},line={d['line']},col={d['col'] + 1},title={escape_prop(title)}::"
                       + escape_data(d["message"]))
    return out


def summary(diags, sorry_error=False):
    if not diags:
        return "### Lean diagnostics\n\nNone.\n"
    rows = ["### Lean diagnostics", "", f"{sum(severity(d, sorry_error) == 'error' for d in diags)} errors, "
            f"{sum(severity(d, sorry_error) == 'warning' for d in diags)} warnings, {sum(d['level'] == 'info' for d in diags)} info.", ""]
    for d in diags:
        where = d["path"] or f"{d['file']} (outside the repository)"
        first, _, rest = d["message"].partition("\n")
        rows.append(f"<details><summary><b>{severity(d, sorry_error)}</b> <code>{html.escape(where)}:{d['line']}:{d['col'] + 1}</code> "
                    f"{html.escape(first)}</summary><pre>{html.escape(d['message'])}</pre></details>" if rest else
                    f"<p><b>{severity(d, sorry_error)}</b> <code>{html.escape(where)}:{d['line']}:{d['col'] + 1}</code> {html.escape(first)}</p>")
    return "\n".join(rows) + "\n"


def quoted(text):
    """`text` printed so that the runner executes none of it as a workflow command."""
    token = secrets.token_hex(16)
    return f"::stop-commands::{token}\n{text.rstrip()}\n::{token}::"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--project", type=pathlib.Path, default=pathlib.Path("."), help="where to run the build (Lake's paths are relative to it)")
    ap.add_argument("--root", type=pathlib.Path, help="repository root (default: GITHUB_WORKSPACE, else the git top level)")
    ap.add_argument("--log", type=pathlib.Path, help="read a saved build log instead of running a command")
    ap.add_argument("--sorry-error", action="store_true")
    ap.add_argument("--info", action="store_true")
    argv = sys.argv[1:]
    split = argv.index("--") if "--" in argv else len(argv)
    a, cmd = ap.parse_args(argv[:split]), argv[split + 1:]  # the build command, after `--`, is never parsed as options
    if bool(cmd) == bool(a.log):
        ap.error("give either a command after -- or --log")
    project = a.project.resolve()
    root = (a.root or pathlib.Path(os.environ.get("GITHUB_WORKSPACE") or subprocess.run(
        ["git", "rev-parse", "--show-toplevel"], cwd=project, capture_output=True, text=True).stdout.strip() or project)).resolve()
    if a.log:
        log, status = a.log.read_text(errors="replace"), None
    else:
        r = subprocess.run(cmd, cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        log, status = r.stdout, r.returncode
    print(f"::group::{escape_data(' '.join(cmd) if cmd else str(a.log))}")
    print(quoted(log))
    print("::endgroup::")
    diags = locate(parse(log), project, root)
    for line in annotations(diags, a.sorry_error, a.info):
        print(line)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a") as f:
            f.write(summary(diags, a.sorry_error))
    errors = any(severity(d, a.sorry_error) == "error" for d in diags)
    sys.exit(status if status else int(errors))


if __name__ == "__main__":
    main()
