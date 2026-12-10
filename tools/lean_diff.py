#!/usr/bin/env python3
"""Differential testing of an external checker against a Lean specification, with the kernel as judge.

    lean_diff.py PROJECT CASES [--header FILE] [--kernel-sample N] [--seed S] [--shrink CMD] [--json OUT] -- IMPL [ARGS...]

CASES is JSON lines, one case each: {"name": "c1", "prop": "<a decidable Lean Prop>", "input": "<one line for IMPL>"}.
IMPL reads "name<TAB>input" lines on stdin and writes one "name true|false" line per case.

1. IMPL answers every case.
2. Lean's evaluator answers every case: `#eval decide (prop)`, run with `lake env lean` from PROJECT after the header
   (imports, opens, definitions).
3. The kernel judges every disagreement and a sample of agreements: `decide (prop) = b := by decide +kernel`, where b is
   the evaluator's answer. Accepted means the evaluator was right; rejected means it was wrong, as with a lying
   `@[implemented_by]` or `@[extern]`.

With --shrink, each disagreement is first made as small as the shrinker allows. CMD (split like a shell command) reads one
case as JSON on stdin and writes smaller candidates, best first, as JSON lines {"prop": ..., "input": ...}. The first
candidate on which IMPL and the evaluator still disagree replaces the case, until no candidate does or --shrink-rounds
runs out; candidates that do not elaborate, or that IMPL does not answer, are skipped. The kernel judges the original and
the smallest case.

Exit 0 when IMPL and the evaluator agree and the kernel accepts every checked case; 1 on a disagreement or any other
kernel verdict (a rejection, or an error such as a reduction that does not finish); 2 on bad cases, a protocol error from
IMPL, or a Lean error while evaluating.

Both Lean runs elaborate the header again. Keep large definitions in a built module and import it from the header.
"""
import argparse
import json
import os
import random
import re
import secrets
import shlex
import subprocess
import sys
import tempfile
import time

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


class Bad(Exception):
    pass


def load_cases(path):
    cases, seen = [], set()
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            if not line.strip():
                continue
            try:
                c = json.loads(line)
            except json.JSONDecodeError as e:
                raise Bad(f"{path}:{n}: {e}") from None
            if not isinstance(c, dict) or not all(isinstance(c.get(k), str) for k in ("name", "prop", "input")):
                raise Bad(f"{path}:{n}: needs string fields name, prop, input")
            if not NAME.fullmatch(c["name"]) or c["name"] in seen:
                raise Bad(f"{path}:{n}: name {c['name']!r} is not an identifier or is repeated")
            if any(ch in c["input"] for ch in "\t\r\n"):
                raise Bad(f"{path}:{n}: input must be one line without tabs")
            seen.add(c["name"])
            cases.append(c)
    if not cases:
        raise Bad(f"{path}: no cases")
    return cases


def run_impl(cmd, cases, timeout, strict=True):
    stdin = "".join(f"{c['name']}\t{c['input']}\n" for c in cases)
    t0 = time.monotonic()
    p = subprocess.run(cmd, input=stdin, capture_output=True, text=True, encoding="utf-8", errors="replace",
                       timeout=timeout)
    dt = time.monotonic() - t0
    if p.returncode:
        if not strict:
            return {}, dt
        raise Bad(f"implementation exited {p.returncode}: {p.stderr.strip()[-500:]}")
    names, got = {c["name"] for c in cases}, {}
    for line in p.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        if len(parts) != 2 or parts[1] not in ("true", "false") or parts[0] not in names or parts[0] in got:
            if not strict:
                continue
            raise Bad(f"implementation wrote an unexpected line: {line[:200]!r}")
        got[parts[0]] = parts[1] == "true"
    if (missing := names - got.keys()) and strict:
        raise Bad(f"implementation did not answer {len(missing)} case(s), e.g. {sorted(missing)[0]}")
    return got, dt


def lean_file(header, blocks):
    """Header + blocks; returns the text and, per block, its (first, last) line."""
    lines, spans = header.rstrip("\n").split("\n") + [""], []
    for b in blocks:
        bl = b.split("\n")
        spans.append((len(lines) + 1, len(lines) + len(bl)))
        lines += bl
    return "\n".join(lines) + "\n", spans


def run_lean(project, text, timeout):
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "LeanDiff.lean")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        t0 = time.monotonic()
        p = subprocess.run(["lake", "env", "lean", "--json", path], cwd=project, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=timeout)
        dt = time.monotonic() - t0
    msgs = []
    for line in p.stdout.splitlines():
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(m, dict) and "severity" in m:
            msgs.append(m)
    return msgs, p, dt


def owner(spans, line):
    for i, (a, b) in enumerate(spans):
        if a <= line <= b:
            return i
    return None


def header_errors(msgs, spans):
    return [m for m in msgs if m["severity"] == "error" and owner(spans, m.get("pos", {}).get("line", 0)) is None]


def evaluate(project, header, cases, timeout, strict=True):
    tok = secrets.token_hex(8)
    blocks = [f'#eval IO.println s!"{tok} {c["name"]} {{decide ({c["prop"]})}}"' for c in cases]
    text, spans = lean_file(header, blocks)
    msgs, p, dt = run_lean(project, text, timeout)
    if not strict:
        if errs := header_errors(msgs, spans):
            raise Bad(f"Lean error in header: {errs[0]['data'].strip()[:500]}")
        bad = {owner(spans, m.get("pos", {}).get("line", 0)) for m in msgs if m["severity"] == "error"}
        cases = [c for i, c in enumerate(cases) if i not in bad]
    elif errs := [m for m in msgs if m["severity"] == "error"]:
        m = errs[0]
        i = owner(spans, m.get("pos", {}).get("line", 0))
        where = f"case {cases[i]['name']}" if i is not None else "header"
        raise Bad(f"Lean error in {where}: {m['data'].strip()[:500]}")
    got = {}
    for m in msgs:
        for line in m.get("data", "").splitlines():
            parts = line.split()
            if len(parts) == 3 and parts[0] == tok and parts[2] in ("true", "false"):
                got[parts[1]] = parts[2] == "true"
    if (strict and p.returncode) or len(got) != len(cases):
        raise Bad(f"Lean evaluated {len(got)} of {len(cases)} cases (exit {p.returncode}): {p.stderr.strip()[-500:]}")
    return got, dt


def judge(project, header, cases, ev, timeout):
    """Kernel verdict per case: 'accepted' (the evaluator was right), 'rejected', or 'error: ...'."""
    blocks = [f'theorem leanDiff_{c["name"]} : decide ({c["prop"]}) = {str(ev[c["name"]]).lower()} := by decide +kernel'
              for c in cases]
    text, spans = lean_file(header, blocks)
    msgs, p, dt = run_lean(project, text, timeout)
    if errs := header_errors(msgs, spans):
        raise Bad(f"Lean error in header: {errs[0]['data'].strip()[:500]}")
    verdict = {c["name"]: "accepted" for c in cases}
    for m in msgs:
        i = owner(spans, m.get("pos", {}).get("line", 0))
        if m["severity"] == "error" and i is not None:
            name = cases[i]["name"]
            if verdict[name] == "accepted":
                verdict[name] = "rejected" if re.search(r"proved that the proposition.*is false", m["data"], re.S) \
                    else "error: " + m["data"].strip().splitlines()[0][:200]
    if bool(p.returncode) != any(v != "accepted" for v in verdict.values()):
        raise Bad(f"Lean exited {p.returncode}, which does not match its messages: {p.stderr.strip()[-500:]}")
    return verdict, dt


def shrink(project, header, impl, shrinker, case, rounds, timeout, limit=100):
    """Greedy shrinking of a disagreeing case. Returns (smallest case, its impl and evaluator answers, steps, note)."""
    cur, answers, steps, note = case, None, 0, None
    for r in range(rounds):
        try:
            p = subprocess.run(shrinker, input=json.dumps({k: cur[k] for k in ("name", "prop", "input")}) + "\n",
                               capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        except (OSError, subprocess.TimeoutExpired) as e:
            return cur, answers, steps, f"shrinker failed: {e}"
        if p.returncode:
            return cur, answers, steps, f"shrinker exited {p.returncode}: {p.stderr.strip()[-200:]}"
        cands = []
        for line in p.stdout.splitlines():
            try:
                c = json.loads(line)
            except json.JSONDecodeError:
                continue
            if (isinstance(c, dict) and isinstance(c.get("prop"), str) and isinstance(c.get("input"), str)
                    and not any(ch in c["input"] for ch in "\t\r\n") and (c["prop"], c["input"]) != (cur["prop"], cur["input"])):
                cands.append(dict(name=f"{case['name']}__s{r}_{len(cands)}", prop=c["prop"], input=c["input"]))
            if len(cands) == limit:
                break
        if not cands:
            break
        mine, _ = run_impl(impl, cands, timeout, strict=False)
        ev, _ = evaluate(project, header, cands, timeout, strict=False)
        hit = next((c for c in cands if c["name"] in mine and c["name"] in ev and mine[c["name"]] != ev[c["name"]]), None)
        if hit is None:
            break
        cur, answers, steps = hit, (mine[hit["name"]], ev[hit["name"]]), steps + 1
    else:
        note = f"stopped after --shrink-rounds {rounds}"
    return cur, answers, steps, note


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if "--" not in argv:
        print("usage: lean_diff.py PROJECT CASES [options] -- IMPL [ARGS...]", file=sys.stderr)
        return 2
    cut = argv.index("--")
    impl = argv[cut + 1:]
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("project")
    ap.add_argument("cases")
    ap.add_argument("--header", help="Lean text placed before the cases (imports, opens, definitions)")
    ap.add_argument("--kernel-sample", type=int, default=10, help="agreeing cases also sent to the kernel (default 10)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--timeout", type=float, default=3600, help="seconds per external run (default 3600)")
    ap.add_argument("--shrink", help="a shrinker command: one case as JSON on stdin, smaller candidates as JSON lines out")
    ap.add_argument("--shrink-rounds", type=int, default=100, help="most shrinking steps per disagreement (default 100)")
    ap.add_argument("--json", help="also write the full report here")
    a = ap.parse_args(argv[:cut])
    if not impl:
        ap.error("no implementation command after --")
    try:
        cases = load_cases(a.cases)
        header = open(a.header, encoding="utf-8").read() if a.header else ""
        mine, t_impl = run_impl(impl, cases, a.timeout)
        ev, t_eval = evaluate(a.project, header, cases, a.timeout)
        differ = [c for c in cases if mine[c["name"]] != ev[c["name"]]]
        agree = [c for c in cases if mine[c["name"]] == ev[c["name"]]]
        sample = random.Random(a.seed).sample(agree, min(max(a.kernel_sample, 0), len(agree)))
        small, t_shrink = {}, time.monotonic()
        for c in differ if a.shrink else []:
            small[c["name"]] = shrink(a.project, header, impl, shlex.split(a.shrink), c, a.shrink_rounds, a.timeout)
        t_shrink = time.monotonic() - t_shrink
        shrunk = [s[0] for s in small.values() if s[2]]
        ev.update({s[0]["name"]: s[1][1] for s in small.values() if s[2]})
        judged = differ + shrunk + sample
        verdict, t_kernel = judge(a.project, header, judged, ev, a.timeout) if judged else ({}, 0.0)
    except (Bad, OSError, subprocess.TimeoutExpired) as e:
        print(f"lean_diff: {e}", file=sys.stderr)
        return 2

    def right(name):
        v = verdict[name]
        return "evaluator" if v == "accepted" else "implementation" if v == "rejected" else "unknown"

    def smallest(name):
        if name not in small:
            return {}
        cur, answers, steps, note = small[name]
        out = dict(shrink_steps=steps, **({"shrink_note": note} if note else {}))
        if steps:
            out["shrunk"] = dict(prop=cur["prop"], input=cur["input"], impl=answers[0], eval=answers[1],
                                 kernel=verdict[cur["name"]], right=right(cur["name"]))
        return out

    rows = [dict(name=c["name"], impl=mine[c["name"]], eval=ev[c["name"]], kernel=verdict[c["name"]],
                 right=right(c["name"]), **smallest(c["name"])) for c in differ]
    sampled = [dict(name=c["name"], value=ev[c["name"]], kernel=verdict[c["name"]]) for c in sample]
    report = dict(cases=len(cases), false=sum(not v for v in ev.values()), disagreements=rows, sampled=sampled,
                  seconds=dict(impl=round(t_impl, 3), eval=round(t_eval, 3), shrink=round(t_shrink, 3),
                               kernel=round(t_kernel, 3)))
    print(f"{len(cases)} cases ({report['false']} false): implementation {t_impl:.2f} s, "
          f"Lean evaluator {t_eval:.2f} s, kernel on {len(differ) + len(sample)} of them {t_kernel:.2f} s")
    for r in rows:
        print(f"  DISAGREE {r['name']}: implementation {str(r['impl']).lower()}, evaluator {str(r['eval']).lower()}; "
              f"kernel {r['kernel']} -> {r['right']} is right")
        if r.get("shrunk"):
            sh = r["shrunk"]
            print(f"    shrunk in {r['shrink_steps']} step(s) to input {sh['input']!r}, prop {sh['prop']!r}; "
                  f"kernel {sh['kernel']} -> {sh['right']} is right")
        if r.get("shrink_note"):
            print(f"    shrinking: {r['shrink_note']}")
    for s in sampled:
        if s["kernel"] != "accepted":
            print(f"  KERNEL {s['kernel']} {s['name']}: both said {str(s['value']).lower()}")
    bad = rows or any(s["kernel"] != "accepted" for s in sampled)
    print("FAIL" if bad else f"OK: all agree; the kernel accepted {len(sample)} sampled case(s)")
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=1)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
