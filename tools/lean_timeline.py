"""One declaration's proof on a timeline: when each source line ran, its instance searches, and what Lean expanded it into.

    python3 tools/lean_timeline.py PROJECT FILE DECL [--threshold MS] [--out OUT.json] [--top N] [--opt NAME=VALUE ...]

Runs `lake env lean` from PROJECT once, synchronously (`-DElab.async=false`), with `-Dtrace.profiler.output=…` and
`.pp=true`: Lean writes every trace span above THRESHOLD_MS with its real start and stop time (Firefox Profiler format) and
its message text. This tool rebuilds the span tree, takes the `Elab.command` that defines DECL, and matches each tactic span
to the source line it came from, in order, by text. (With `trace.profiler.output` set Lean prints no trace messages, so the
declaration's lines are found in the source: its keyword line at column 0, the docstring and attributes above it, up to the
next line at column 0.) For each matched line it records:

    t           [start, stop] in ms from the start of the command
    kids        the spans of the nearest matched lines nested inside it (its own time is `t` minus these)
    tc          the outermost `Meta.synthInstance` intervals inside it, merged
    exp         the tactic steps Lean ran for it that match no line: macro expansion (`have` → `focus`, `refine`, `case`) and
                further tactics on the same line
    goals       the slowest instance-search goals inside it, as [goal, ms, count]

Matching is by text, so a line is placed by its first tactic (`rw [h]; rfl` by `rw [h]`), and lines that ran under the
threshold have no span. Time spent outside any tactic (a term-mode proof, a `calc` step's relation) has no line either: the
largest such spans are listed separately (`unmatched`), with their trace class and the nearest matched line above them. Formatting the messages makes Lean's exit several times slower than the run itself. The imports must
be built (`lake build`) first. docs/visualizations/bridge-profile.html draws the output.
"""
import argparse
import json
import pathlib
import re
import signal
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from lean_profile import add_option_args, lean_options  # noqa: E402

TACTIC = re.compile(r"^(Lean\.Parser\.Tactic|Lean\.cdot|Mathlib\.Tactic|Batteries\.Tactic)|^«?tactic")
PLUMBING = {"tacticSeq", "tacticSeq1Indented", "tacticSeqBracketed", "paren", "withAnnotateState"}


def spans(profile):
    """Firefox Profiler samples → [{name, t0, t1, parent, kids}] in preorder. Lean writes each span's own time as pairs of
    samples on its stack, so a span is open from the first sample with it on the stack until one without it."""
    t = profile["threads"][0]
    S, F, ST, sm = t["stringArray"], t["funcTable"], t["stackTable"], t["samples"]
    chain = {}

    def path(s):
        if s not in chain:
            p = ST["prefix"][s]
            chain[s] = (path(p) if p is not None else []) + [s]
        return chain[s]

    nodes, open_ = [], []
    for k in range(0, sm["length"], 2):
        a, b, s = sm["time"][k], sm["time"][k + 1], sm["stack"][k]
        p = path(s)
        keep = 0
        while keep < min(len(open_), len(p)) and nodes[open_[keep]]["stack"] == p[keep]:
            keep += 1
        for n in open_[keep:]:
            nodes[n]["t1"] = a
        del open_[keep:]
        for st in p[keep:]:
            par = open_[-1] if open_ else None
            nodes.append({"stack": st, "name": S[F["name"][ST["frame"][st]]], "t0": a, "t1": b, "parent": par, "kids": []})
            if par is not None:
                nodes[par]["kids"].append(len(nodes) - 1)
            open_.append(len(nodes) - 1)
        for n in open_:
            nodes[n]["t1"] = b
    for n in nodes:
        cls, _, rest = n["name"].partition(": ")
        n["kind"], _, n["txt"] = rest.partition(": ") if cls == "Elab.step" else ("", "", "")
    return nodes


def key(s):
    """A line's first tactic, as Lean prints it: no `:= by` / `by` suffix, no `·` bullet, no `| case x =>` prefix."""
    s = " ".join(s.split("\n")[0].split())
    s = re.sub(r"\s*(:=\s*)?by$", lambda m: " :=" if m[1] else "", s).removeprefix("· ").strip()
    return s.split("=>", 1)[1].strip() if s.startswith("|") and "=>" in s else s


def same(printed, line):
    a, b = key(printed), key(line)
    if not re.search(r"\w\w", b):  # `(by`, `·`, `}`: nothing to match on
        return False
    return (a == b or (min(len(a), len(b)) >= 12 and (a.startswith(b) or b.startswith(a)))
            or (len(a) >= 4 and (b.startswith(a + ";") or (a.endswith(":") and b.startswith(a + " ")))))


def merge(iv):
    out = []
    for a, b in sorted(iv):
        if out and a <= out[-1][1] + 0.05:
            out[-1][1] = max(out[-1][1], b)
        else:
            out.append([a, b])
    return out


def timeline(nodes, root, lines, first):
    """Rows for source `lines` (numbered from `first`) of the command at nodes[root]."""
    T, Z = nodes, nodes[root]["t0"]
    rel = lambda x: round(x - Z, 1)
    short = lambda k: k.split(".")[-1].strip("«»")
    order, stack = [], [root]
    while stack:
        i = stack.pop()
        order.append(i)
        stack.extend(reversed(T[i]["kids"]))
    steps = [i for i in order if T[i]["kind"] and TACTIC.match(T[i]["kind"]) and short(T[i]["kind"]) not in PLUMBING]
    rows, pos, line_of = [], 0, {}
    for j, raw in enumerate(lines):
        row = {"n": first + j, "src": raw}
        k = key(raw)
        if j > 0 and not k.startswith(("--", "/-")):
            for q in range(pos, len(steps)):
                if same(T[steps[q]]["txt"], raw):
                    line_of[steps[q]] = row["n"]
                    row["node"], pos = steps[q], q + 1
                    break
        rows.append(row)

    def outer(i, cls):
        return [i] if T[i]["name"].startswith(cls) else [x for k in T[i]["kids"] for x in outer(k, cls)]

    def matched_below(i):
        return [x for k in T[i]["kids"] for x in ([k] if k in line_of else matched_below(k))]

    def expansion(i, d, acc):
        for k in T[i]["kids"]:
            if k in line_of:
                continue
            n = T[k]
            if n["kind"] and TACTIC.match(n["kind"]) and short(n["kind"]) not in PLUMBING:
                acc.append({"k": short(n["kind"]), "x": " ".join(n["txt"].split("\n")[0].split())[:90], "t": [rel(n["t0"]), rel(n["t1"])], "d": d})
                expansion(k, d + 1, acc)
            else:
                expansion(k, d, acc)
        return acc

    for row in rows:
        i = row.pop("node", None)
        if i is None:
            continue
        p = T[i]["parent"]
        while p is not None and p not in line_of:
            p = T[p]["parent"]
        searches = outer(i, "Meta.synthInstance")
        goals = {}
        for s in searches:
            g = goals.setdefault(" ".join(T[s]["name"].partition(": ")[2].split())[:110], [0.0, 0])
            g[0] += T[s]["t1"] - T[s]["t0"]
            g[1] += 1
        row.update(t=[rel(T[i]["t0"]), rel(T[i]["t1"])], parent_line=line_of.get(p),
                   kids=[[rel(T[k]["t0"]), rel(T[k]["t1"])] for k in matched_below(i)],
                   tc=[[rel(a), rel(b)] for a, b in merge([(T[s]["t0"], T[s]["t1"]) for s in searches])],
                   exp=expansion(i, 0, [])[:14],
                   goals=[[g, round(v[0], 1), v[1]] for g, v in sorted(goals.items(), key=lambda kv: -kv[1][0])[:6]])
    return rows, line_of


def unmatched(nodes, root, line_of, top=5):
    """The largest spans of the proof body (`Elab.definition.value`) that contain no matched line: e.g. a `calc` step's
    relation, or a term-mode proof. Each is a maximal such subtree, named by the deepest `Elab.*` span below it that still
    holds at least half of its time, with the nearest matched line above it. The statement, the kernel's check and the
    post-processing after the body are reported separately (`header`, `after`), not here. Iterative: trees are deep."""
    T, Z = nodes, nodes[root]["t0"]
    body = [k for k in T[root]["kids"] if T[k]["name"].startswith("Elab.definition.value")]
    order, stack = [], list(body)
    while stack:  # preorder of the body
        i = stack.pop()
        order.append(i)
        stack.extend(T[i]["kids"])
    has = {}
    for i in reversed(order):  # children before parents
        has[i] = i in line_of or any(has[k] for k in T[i]["kids"])
    dur = lambda n: T[n]["t1"] - T[n]["t0"]
    label = lambda n: " ".join(T[n]["name"].split("\n")[0].split())[:110]
    out, todo = [], [(k, None) for k in body]  # (node, nearest matched line above it)
    while todo:
        i, near = todo.pop()
        if has[i]:
            near = line_of.get(i, near)
            todo += [(k, near) for k in T[i]["kids"]]
            continue
        n = i
        while True:  # down to the term that took the time
            kids = [k for k in T[n]["kids"] if T[k]["name"].startswith("Elab.")]
            k = max(kids, key=dur, default=None)
            if k is None or dur(k) < 0.5 * dur(i):
                break
            n = k
        out.append({"span": label(n), "within": label(i) if n != i else None, "ms": round(dur(i), 1),
                    "t": [round(T[i]["t0"] - Z, 1), round(T[i]["t1"] - Z, 1)], "under_line": near})
    return sorted(out, key=lambda x: -x["ms"])[:top]


def minus(ivs, holes):
    """Intervals `ivs` with `holes` cut out."""
    for x, y in holes:
        ivs = [p for a, b in ivs for p in ([[a, b]] if y <= a or x >= b else [[a, x], [y, b]]) if p[1] - p[0] > 0]
    return ivs


def own(row):
    """(time, instance-search time) on this line itself, in ms: its span and searches minus the nested lines' spans."""
    span = sum(b - a for a, b in minus([row["t"]], row["kids"]))
    return span, sum(b - a for a, b in minus(row["tc"], row["kids"]))


DECL = r"^(?:@\[.*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*(?:theorem|lemma|def|abbrev|instance|opaque)\s+"


def decl_lines(text, decl):
    """(first, last) line numbers of the command that declares `decl`, found in the source."""
    lines = text.splitlines()
    for name in (decl, decl.split(".")[-1]):
        pat = re.compile(DECL + r"(?:[^\s.]+\.)*" * (name != decl) + re.escape(name) + r"(?=[\s:({\[⦃]|$)")
        hits = [i for i, line in enumerate(lines) if pat.match(line)]
        if len(hits) == 1:
            break
    else:
        sys.exit(f"{'no' if not hits else len(hits)} declarations of {decl} found in the source; use its full name")
    i = first = hits[0]
    while first > 0 and (lines[first - 1].startswith(("@[", "set_option ")) or lines[first - 1].rstrip().endswith("-/")):
        if lines[first - 1].rstrip().endswith("-/"):  # a docstring: back to its opening line
            while first > 0 and not lines[first - 1].lstrip().startswith("/-"):
                first -= 1
        first -= 1
    last = i + 1
    while last < len(lines) and (not lines[last].strip() or lines[last][0].isspace()):
        last += 1
    while not lines[last - 1].strip():
        last -= 1
    return first + 1, last


def run(project, file, decl, threshold, opts=()):
    first, last = decl_lines(file.read_text(), decl)
    with tempfile.TemporaryDirectory() as tmp:
        out = pathlib.Path(tmp) / "profile.json"
        cmd = ["lake", "env", "lean", "-DElab.async=false", "-Dtrace.profiler=true", f"-Dtrace.profiler.threshold={threshold}",
               f"-Dtrace.profiler.output={out}", "-Dtrace.profiler.output.pp=true", *opts, str(file)]
        r = subprocess.run(cmd, cwd=project, text=True, capture_output=True)
        if r.returncode:
            sys.exit("lean failed:\n" + (r.stdout + r.stderr)[-3000:])
        nodes = spans(json.loads(out.read_text()))
    hit = lambda name: name == decl or name.endswith("." + decl)
    roots = [i for i, n in enumerate(nodes) if n["name"].startswith("Elab.command")
             and any(nodes[k]["name"].startswith("Elab.definition.header") and hit(nodes[k]["name"].partition(": ")[2]) for k in n["kids"])]
    if len(roots) != 1:
        sys.exit(f"{len(roots) or 'no'} commands defining {decl} above {threshold} ms in {file.name}" + ("; use its full name" if roots else ""))
    root = roots[0]
    rows, line_of = timeline(nodes, root, file.read_text().splitlines()[first - 1:last], first)
    rel = lambda x: round(x - nodes[root]["t0"], 1)
    part = lambda cls: next(([rel(nodes[k]["t0"]), rel(nodes[k]["t1"])] for k in nodes[root]["kids"] if nodes[k]["name"].startswith(cls)), None)
    header, value, total = part("Elab.definition.header"), part("Elab.definition.value"), rel(nodes[root]["t1"])
    name = next(nodes[k]["name"].partition(": ")[2] for k in nodes[root]["kids"] if nodes[k]["name"].startswith("Elab.definition.header"))
    return {"decl": name, "file": file.name, "line": first, "end_line": last, "threshold_ms": threshold,
            "total": total, "header": header, "value": value, "after": [value[1], total] if value else None, "rows": rows,
            "unmatched": unmatched(nodes, root, line_of)}


def main():
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    for stream in (sys.stdout, sys.stderr):  # Lean names and sources are UTF-8, whatever the locale
        stream.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("project", type=pathlib.Path)
    ap.add_argument("file", type=pathlib.Path)
    ap.add_argument("decl", help="declaration name, full or its last components (`conj` or `MS.conj`)")
    ap.add_argument("--threshold", type=int, default=1, metavar="MS")
    ap.add_argument("--out", type=pathlib.Path, help="write the timeline as JSON here")
    ap.add_argument("--top", type=int, default=20)
    add_option_args(ap)
    a = ap.parse_args()
    project = a.project.resolve()
    file = a.file if a.file.is_absolute() else (pathlib.Path.cwd() / a.file).resolve()
    if not file.exists():
        file = project / a.file
    d = run(project, file, a.decl, a.threshold, lean_options(project, a.opts, a.no_lakefile))
    timed = [r for r in d["rows"] if "t" in r]
    print(f"{d['decl']} ({d['file']}:{d['line']}–{d['end_line']}): {d['total']:.1f} ms; {len(timed)} of {len(d['rows'])} lines matched a span")
    print(f"{'start ms':>10} {'own ms':>9} {'search ms':>10} {'line':>6}  source")
    for r in sorted(timed, key=lambda r: -own(r)[0])[: a.top]:
        ms, search = own(r)
        print(f"{r['t'][0]:10.1f} {ms:9.1f} {search:10.1f} {r['n']:6}  {r['src'].strip()[:90]}")
    if d["unmatched"] and d["unmatched"][0]["ms"] >= 1:
        print("\nlargest spans on no line (terms outside tactics, e.g. a `calc` step's relation):")
        for u in d["unmatched"]:
            print(f"{u['t'][0]:10.1f} {u['ms']:9.1f} {'':10} {u['under_line'] or '':>6}  {u['span']}" + (f"  (in {u['within'][:50]})" if u["within"] else ""))
    if a.out:
        a.out.write_text(json.dumps(d, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")


if __name__ == "__main__":
    main()
