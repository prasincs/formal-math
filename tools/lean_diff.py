#!/usr/bin/env python3
"""Differential testing of an external checker against a Lean specification, with the kernel as judge.

    lean_diff.py PROJECT [CASES] [--header FILE] [--generate CMD [--examples N]] [--shrink CMD] [--kernel-sample N]
                 [--kernels] [--checker CMD] [--seed S] [--json OUT] -- IMPL [ARGS...]

CASES is JSON lines, one case each: {"name": "c1", "prop": "<a decidable Lean Prop>", "input": "<one line for IMPL>"}.
IMPL reads "name<TAB>input" lines on stdin and writes one "name true|false" line per case.

1. IMPL answers every case.
2. Lean's evaluator answers every case: `#eval decide (prop)`, run with `lake env lean` from PROJECT after the header
   (imports, opens, definitions).
3. The kernel judges every disagreement and a sample of agreements: `decide (prop) = b := by decide +kernel`, where b is
   the evaluator's answer. Accepted means the evaluator was right; rejected means it was wrong, as with a lying
   `@[implemented_by]` or `@[extern]`.

With --generate CMD, cases also come from a generator, in the manner of Hypothesis (MacIver and Donaldson, "Test-Case
Reduction via Test-Case Generation", ECOOP 2020). CMD reads requests {"id", "seed", "choices"} as JSON lines and writes
one line per request: {"id", "prop", "input", "choices"}, or {"id", "reject": true}. It makes every random decision by
drawing an integer v in [0, n): the k-th draw is min(choices[k], n - 1) while choices last, then random from seed, or 0
when seed is null; "choices" in the answer lists the values it drew. A disagreement is shrunk by regenerating from
smaller choice sequences (blocks deleted or zeroed, values lowered), so the generator needs no shrinker and every shrunk
case is one it could have produced.

With --shrink, each disagreement is first made as small as the shrinker allows. CMD (split like a shell command) reads one
case as JSON on stdin and writes smaller candidates, best first, as JSON lines {"prop": ..., "input": ...}. The first
candidate on which IMPL and the evaluator still disagree replaces the case, until no candidate does or --shrink-rounds
runs out; candidates that do not elaborate, or that IMPL does not answer, are skipped. The kernel judges the original and
the smallest case.

With --kernels, every case the kernel judged is stated with the kernel's answer (the evaluator's when accepted, its
negation when rejected) and replayed through every checker bundled with Lean: compiled from PROJECT, exported with
`leanexport`, and checked sandboxed by `lake check --from-export --paranoid --json` (Lean 4.37 or later). The export
holds the whole import closure, so every run rechecks the imported libraries too. Each --checker CMD (split like a
shell command, repeatable) reads the same export on stdin and answers in the Lean Kernel Arena's convention: exit 0
accepts, 1 rejects, 2 declines. It runs with or without --kernels. Anything but acceptance, a decline included, fails
the run.

At most --shrink-limit disagreements are shrunk (default 3): generated ones by their choices, the rest by --shrink.

Exit 0 when IMPL and the evaluator agree and the kernel accepts every checked case; 1 on a disagreement or any other
kernel verdict (a rejection, or an error such as a reduction that does not finish) or a checker that does not accept; 2 on bad cases, a protocol error from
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


def kernel_text(out):
    if not isinstance(out, dict):
        return ""
    if isinstance(out.get("proc"), dict):
        return "\n".join(str(out["proc"].get(k) or "") for k in ("stdout", "stderr")).strip()
    return str((out.get("str") or {}).get("string") or "").strip()


def run_checker(cmd, export, timeout):
    """One external checker, the export on stdin; exit 0 accepts, 1 rejects, 2 declines (the Lean Kernel Arena's
    convention). Returns (judgement, output)."""
    try:
        with open(export, "rb") as f:
            p = subprocess.run(cmd, stdin=f, capture_output=True, text=True, encoding="utf-8", errors="replace",
                               timeout=timeout)
    except subprocess.TimeoutExpired:
        return "error: timeout", ""
    except OSError as e:
        return f"error: {e}", ""
    j = {0: "success", 1: "failure", 2: "declined"}.get(p.returncode, f"error: exit {p.returncode}")
    return j, (p.stdout + p.stderr).strip()


def lake_check(project, export, timeout):
    """Every checker bundled with Lean, sandboxed: `lake check --from-export --paranoid --json`."""
    p = subprocess.run(["lake", "check", "--from-export", export, "--paranoid", "--json"], cwd=project,
                       capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
    try:
        r = json.loads(p.stdout)
        kernels = r["report"]["kernel_reports"]
        if not isinstance(kernels, dict) or not kernels or not isinstance(r["judgement"], str):
            raise TypeError
    except (json.JSONDecodeError, KeyError, TypeError):
        raise Bad(f"lake check exited {p.returncode} without a JSON report: {(p.stdout + p.stderr).strip()[-500:]}") \
            from None
    if p.returncode not in (0, 1) or (p.returncode == 0) != (r["judgement"] == "accepted"):
        raise Bad(f"lake check exited {p.returncode} with judgement {r['judgement']!r}")
    axioms = r["report"].get("check_axioms") or {}
    return (r["judgement"], {k: (v.get("judgement"), kernel_text(v.get("output"))) for k, v in kernels.items()},
            dict(judgement=axioms.get("judgement"), output=kernel_text(axioms.get("output"))))


def checkers(project, header, cases, value, timeout, bundled=True, extra=()):
    """Replay each case, stated with the Lean kernel's answer, through other checkers: the module is compiled from
    PROJECT into a temporary directory and exported with `leanexport`; with `bundled`, `lake check` runs every checker
    shipped with Lean, and each command in `extra` reads the export on stdin. Accepted only if every checker accepts.
    Returns {judgement, checkers: {name: judgement}, axioms, output}."""
    blocks = [f'theorem leanDiff_{c["name"]} : decide ({c["prop"]}) = {str(value[c["name"]]).lower()} := by decide +kernel'
              for c in cases]
    text, _ = lean_file(header, blocks)
    results, judgement, axioms = {}, "accepted", None
    with tempfile.TemporaryDirectory() as d:
        src, olean, export = (os.path.join(d, "LeanDiffKernels." + x) for x in ("lean", "olean", "ndjson"))
        with open(src, "w", encoding="utf-8") as f:
            f.write(text)
        p = subprocess.run(["lake", "env", "lean", "--root=" + d, "-o", olean, src], cwd=project, capture_output=True,
                           text=True, encoding="utf-8", errors="replace", timeout=timeout)
        if p.returncode:
            raise Bad(f"Lean did not compile the theorems for the checkers: {(p.stdout + p.stderr).strip()[:500]}")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [d, os.environ.get("LEAN_PATH")])))
        with open(export, "w", encoding="utf-8") as f:
            p = subprocess.run(["lake", "env", "leanexport", "LeanDiffKernels"], cwd=project, env=env, stdout=f,
                               stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        if p.returncode:
            raise Bad(f"leanexport exited {p.returncode}: {p.stderr.strip()[-500:]}")
        if bundled:
            judgement, results, axioms = lake_check(project, export, timeout)
        for cmd in extra:
            results[shlex.join(cmd)] = run_checker(cmd, export, timeout)
    if judgement == "accepted" and any(j != "success" for j, _ in results.values()):
        judgement = "rejected"
    return dict(judgement=judgement, checkers={k: j for k, (j, _) in sorted(results.items())}, axioms=axioms,
                output={k: out[-500:] for k, (j, out) in sorted(results.items()) if j != "success"})


def one_line_case(c):
    return (isinstance(c, dict) and isinstance(c.get("prop"), str) and isinstance(c.get("input"), str)
            and not any(ch in c["input"] for ch in "\t\r\n"))


def generate(cmd, reqs, timeout):
    """Ask the generator for one case per request {"id", "seed", "choices"}; returns {id: case or None (rejected)}."""
    try:
        p = subprocess.run(cmd, input="".join(json.dumps(r) + "\n" for r in reqs), capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Bad(f"generator failed: {e}") from None
    if p.returncode:
        raise Bad(f"generator exited {p.returncode}: {p.stderr.strip()[-300:]}")
    ids, out = {r["id"] for r in reqs}, {}
    for line in p.stdout.splitlines():
        if not line.strip():
            continue
        try:
            c = json.loads(line)
        except json.JSONDecodeError:
            raise Bad(f"generator wrote a line that is not JSON: {line[:200]!r}") from None
        i = c.get("id") if isinstance(c, dict) else None
        if i not in ids or i in out:
            raise Bad(f"generator answered an unknown or repeated id: {line[:200]!r}")
        if c.get("reject") is True:
            out[i] = None
        elif one_line_case(c) and isinstance(c.get("choices"), list) and all(
                isinstance(x, int) and not isinstance(x, bool) and x >= 0 for x in c["choices"]):
            out[i] = dict(prop=c["prop"], input=c["input"], choices=c["choices"])
        else:
            raise Bad(f"generator wrote a malformed case: {line[:200]!r}")
    if missing := ids - out.keys():
        raise Bad(f"generator did not answer {len(missing)} request(s)")
    return out


def shortlex(choices):
    return len(choices), choices


def neighbours(c):
    """Choice sequences near c and smaller in shortlex order: blocks deleted or zeroed, single values lowered by steps of
    every power of two, adjacent pairs put in order."""
    out = set()
    for k in (8, 4, 2, 1):
        for i in range(len(c) - k + 1):
            out.add(tuple(c[:i] + c[i + k:]))
            if any(c[i:i + k]):
                out.add(tuple(c[:i] + [0] * k + c[i + k:]))
    for i, v in enumerate(c):
        # 0, then v - 2^j and v >> j: steps of every size, so a gap of rejected values does not stop the descent
        ladder = {0} | {v - (1 << j) for j in range(v.bit_length())} | {v >> j for j in range(1, v.bit_length() + 1)}
        for w in ladder:
            if 0 <= w < v:
                out.add(tuple(c[:i] + [w] + c[i + 1:]))
        if i + 1 < len(c) and c[i] > c[i + 1]:
            out.add(tuple(c[:i] + [c[i + 1], c[i]] + c[i + 2:]))
    return sorted((list(x) for x in out), key=shortlex)


def propose_by_shrinker(cmd, timeout, limit=100):
    def propose(cur, name):
        try:
            p = subprocess.run(cmd, input=json.dumps({k: cur[k] for k in ("name", "prop", "input")}) + "\n",
                               capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise Bad(f"shrinker failed: {e}") from None
        if p.returncode:
            raise Bad(f"shrinker exited {p.returncode}: {p.stderr.strip()[-200:]}")
        cands = []
        for line in p.stdout.splitlines():
            try:
                c = json.loads(line)
            except json.JSONDecodeError:
                continue
            if one_line_case(c) and (c["prop"], c["input"]) != (cur["prop"], cur["input"]):
                cands.append(dict(name=f"{name}_{len(cands)}", prop=c["prop"], input=c["input"]))
            if len(cands) == limit:
                break
        return cands
    return propose


def propose_by_choices(cmd, timeout, limit=200):
    """Hypothesis-style internal reduction: regenerate from smaller choice sequences, keep those that got smaller."""
    def propose(cur, name):
        reqs = [dict(id=i, seed=None, choices=c) for i, c in enumerate(neighbours(cur["choices"])[:limit])]
        got = generate(cmd, reqs, timeout) if reqs else {}
        seen, cands = set(), []
        for i in sorted(got, key=lambda i: shortlex(got[i]["choices"]) if got[i] else (0, [])):
            c = got[i]
            if c and shortlex(c["choices"]) < shortlex(cur["choices"]) and (c["prop"], c["input"]) not in seen:
                seen.add((c["prop"], c["input"]))
                cands.append(dict(c, name=f"{name}_{len(cands)}"))
        return cands
    return propose


def shrink(project, header, impl, propose, case, rounds, timeout):
    """Greedy shrinking of a disagreeing case: each round takes the first proposed candidate that still disagrees.
    Returns (smallest case, its impl and evaluator answers, steps, note)."""
    cur, answers, steps = case, None, 0
    for r in range(rounds):
        try:
            cands = propose(cur, f"{case['name']}__s{r}")
        except Bad as e:
            return cur, answers, steps, str(e)
        if not cands:
            return cur, answers, steps, None
        mine, _ = run_impl(impl, cands, timeout, strict=False)
        ev, _ = evaluate(project, header, cands, timeout, strict=False)
        hit = next((c for c in cands if c["name"] in mine and c["name"] in ev and mine[c["name"]] != ev[c["name"]]), None)
        if hit is None:
            return cur, answers, steps, None
        cur, answers, steps = hit, (mine[hit["name"]], ev[hit["name"]]), steps + 1
    return cur, answers, steps, f"stopped after --shrink-rounds {rounds}"


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if "--" not in argv:
        print("usage: lean_diff.py PROJECT [CASES] [options] -- IMPL [ARGS...]", file=sys.stderr)
        return 2
    cut = argv.index("--")
    impl = argv[cut + 1:]
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("project")
    ap.add_argument("cases", nargs="?", help="JSON-lines cases (optional with --generate)")
    ap.add_argument("--header", help="Lean text placed before the cases (imports, opens, definitions)")
    ap.add_argument("--kernel-sample", type=int, default=10, help="agreeing cases also sent to the kernel (default 10)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--timeout", type=float, default=3600, help="seconds per external run (default 3600)")
    ap.add_argument("--shrink", help="a shrinker command: one case as JSON on stdin, smaller candidates as JSON lines out")
    ap.add_argument("--generate", help="a generator command: requests {id, seed, choices} in, one case each out")
    ap.add_argument("--examples", type=int, default=100, help="cases to generate (default 100)")
    ap.add_argument("--shrink-limit", type=int, default=3, help="most disagreements to shrink (default 3)")
    ap.add_argument("--shrink-rounds", type=int, default=100, help="most shrinking steps per disagreement (default 100)")
    ap.add_argument("--kernels", action="store_true",
                    help="also replay every kernel-judged case through all checkers bundled with Lean (lake check --paranoid)")
    ap.add_argument("--checker", action="append", default=[], metavar="CMD",
                    help="also replay them through this checker: the export on stdin, exit 0 accepts, 1 rejects, "
                         "2 declines (repeatable)")
    ap.add_argument("--json", help="also write the full report here")
    a = ap.parse_args(argv[:cut])
    if not impl:
        ap.error("no implementation command after --")
    if not a.cases and not a.generate:
        ap.error("give CASES, --generate, or both")
    try:
        cases = load_cases(a.cases) if a.cases else []
        if a.generate:
            gen_cmd, base = shlex.split(a.generate), len(cases)
            got = generate(gen_cmd, [dict(id=k, seed=a.seed * 1_000_003 + k, choices=[]) for k in range(max(a.examples, 0))],
                           a.timeout)
            seen = {(c["prop"], c["input"]) for c in cases}
            for k in sorted(got):
                c = got[k]
                if c and (c["prop"], c["input"]) not in seen:
                    seen.add((c["prop"], c["input"]))
                    cases.append(dict(c, name=f"gen{k}"))
            rejected = sum(v is None for v in got.values())
            taken = {c["name"] for c in cases[:base]} & {c["name"] for c in cases[base:]}
            if taken:
                raise Bad(f"case name {sorted(taken)[0]} is used by a generated case")
            if not cases:
                raise Bad("the generator rejected every request")
        header = open(a.header, encoding="utf-8").read() if a.header else ""
        mine, t_impl = run_impl(impl, cases, a.timeout)
        ev, t_eval = evaluate(a.project, header, cases, a.timeout)
        differ = [c for c in cases if mine[c["name"]] != ev[c["name"]]]
        agree = [c for c in cases if mine[c["name"]] == ev[c["name"]]]
        sample = random.Random(a.seed).sample(agree, min(max(a.kernel_sample, 0), len(agree)))
        small, t_shrink = {}, time.monotonic()
        by_shrinker = propose_by_shrinker(shlex.split(a.shrink), a.timeout) if a.shrink else None
        by_choices = propose_by_choices(gen_cmd, a.timeout) if a.generate else None
        for c in [c for c in differ if "choices" in c or by_shrinker][:max(a.shrink_limit, 0)]:
            propose = by_choices if "choices" in c else by_shrinker
            small[c["name"]] = shrink(a.project, header, impl, propose, c, a.shrink_rounds, a.timeout)
        t_shrink = time.monotonic() - t_shrink
        shrunk = [s[0] for s in small.values() if s[2]]
        ev.update({s[0]["name"]: s[1][1] for s in small.values() if s[2]})
        judged = differ + shrunk + sample
        verdict, t_kernel = judge(a.project, header, judged, ev, a.timeout) if judged else ({}, 0.0)
        six, t_six = None, time.monotonic()
        if a.kernels or a.checker:
            decided = [c for c in judged if verdict[c["name"]] in ("accepted", "rejected")]
            if decided:
                six = checkers(a.project, header, decided, {c["name"]: ev[c["name"]] == (verdict[c["name"]] == "accepted")
                                                            for c in decided}, a.timeout, bundled=a.kernels,
                               extra=[shlex.split(x) for x in a.checker])
                six["theorems"] = len(decided)
        t_six = time.monotonic() - t_six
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
                                 kernel=verdict[cur["name"]], right=right(cur["name"]),
                                 **({"choices": cur["choices"]} if "choices" in cur else {}))
        return out

    rows = [dict(name=c["name"], impl=mine[c["name"]], eval=ev[c["name"]], kernel=verdict[c["name"]],
                 right=right(c["name"]), **({"input": c["input"], "choices": c["choices"]} if "choices" in c else {}),
                 **smallest(c["name"])) for c in differ]
    sampled = [dict(name=c["name"], value=ev[c["name"]], kernel=verdict[c["name"]]) for c in sample]
    report = dict(cases=len(cases), false=sum(not ev[c["name"]] for c in cases),
                  **({"generated": sum(v is not None for v in got.values()), "rejected": rejected} if a.generate else {}),
                  unshrunk=len(differ) - len(small) if (a.shrink or a.generate) else 0,
                  disagreements=rows, sampled=sampled,
                  seconds=dict(impl=round(t_impl, 3), eval=round(t_eval, 3), shrink=round(t_shrink, 3),
                               kernel=round(t_kernel, 3), **({"checkers": round(t_six, 3)} if a.kernels or a.checker else {})),
                  **({"checkers": six} if a.kernels or a.checker else {}))
    if a.generate:
        print(f"generated {report['generated']} cases ({rejected} rejected, duplicates dropped)")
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
    if report["unshrunk"]:
        print(f"  {report['unshrunk']} more disagreement(s) not shrunk (--shrink-limit {a.shrink_limit})")
    for s in sampled:
        if s["kernel"] != "accepted":
            print(f"  KERNEL {s['kernel']} {s['name']}: both said {str(s['value']).lower()}")
    if six:
        print(f"checkers on {six['theorems']} theorem(s), {t_six:.2f} s: {six['judgement']} ("
              + ", ".join(f"{k} {v}" for k, v in six["checkers"].items())
              + (f"; axioms {six['axioms']['judgement']}" if six["axioms"] else "") + ")")
        for k, out in six["output"].items():
            print(f"  CHECKER {k}: {out.splitlines()[-1][:300] if out else '(no output)'}")
        if six["judgement"] != "accepted" and six["axioms"] and six["axioms"]["judgement"] != "success":
            print(f"  AXIOMS: {six['axioms']['output'][:300]}")
    elif a.kernels or a.checker:
        print("checkers: no case with a kernel verdict to replay")
    bad = rows or any(s["kernel"] != "accepted" for s in sampled) or (six and six["judgement"] != "accepted")
    print("FAIL" if bad else f"OK: all agree; the kernel accepted {len(sample)} sampled case(s)")
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=1)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
