# Differential testing against a Lean specification

## The problem

Many formal results end in a finite computation: a definition `Valid : Input → Prop`, a `Decidable` instance, and a
large set of inputs, each proved with `by decide +kernel`. The kernel's answer is the one that counts, but it is the
slowest way to run the definition. So the inputs are usually found, filtered or re-checked by a separate program
written for speed: a search in C++, a checker in Rust, a script.

That program is a second implementation of `Valid`, and nothing proves it matches the first. The differences are easy
to make and hard to see:

- **Arithmetic.** In Lean, `3 - 5 = 0` on `Nat`. The same expression in C++ is negative or wraps to a huge number.
- **Collections.** A `Finset` literal drops duplicates, and `∑ o ∈ P` adds each element once. A list or vector keeps
  both copies.
- **Boundaries.** `Finset.Icc 1 r` includes `r`; `List.range n` stops at `n - 1`; `head?` of an empty list is `none`,
  so a `∀ x ∈ l.head?` holds vacuously.
- **Which definition.** The program follows the paper, or an older version of the Lean file, not the definition the
  proof now uses.

A mismatch shows up in one of two ways:
- The program accepts an input that Lean rejects. You learn this when `decide +kernel` fails, often hours into a build.
- The program rejects an input that Lean would accept. You never learn it: a search silently skips a valid result.

Lean's own evaluator (`#eval`) is faster than the kernel, but it is not the kernel either. `@[implemented_by]` and
`@[extern]` replace a definition with other code when compiled, and nothing checks that the two agree.

Testing only on inputs that should pass shows little, because a checker that says `true` to everything passes too.
The useful inputs are those that should fail.

## The approach

Run every case through all three. The two fast ones do the volume; the kernel settles the cases they disagree on, plus
a random sample of the cases they agree on.

`tools/lean_diff.py` takes the external program (anything that reads stdin and writes stdout) and a decidable Lean
proposition for each case.

```
python3 tools/lean_diff.py PROJECT cases.jsonl --header Header.lean --kernel-sample 20 --json report.json -- ./my-checker
```

| Engine | What it runs | Trusted? |
|---|---|---|
| Implementation | your program, on every case | no |
| Lean evaluator | `#eval decide (prop)`, on every case | no: `@[implemented_by]`, `@[extern]` and compiler bugs can make it differ from the definition |
| Kernel | `decide (prop) = b := by decide +kernel`, on every disagreement and a random sample of agreements | yes |

`b` is the evaluator's answer. On a disagreement the kernel accepts it (the implementation is wrong) or rejects it (the
evaluator is wrong, and the implementation is right). In the sample, a rejection means both were wrong.

## Inputs

`cases.jsonl`, one JSON object per line:

```
{"name": "c1", "prop": "(List.range 10).foldl (· + ·) 0 = 45", "input": "sum 10 45"}
```

- `name` is a Lean identifier, unique in the file.
- `prop` is any decidable Prop, written after the header.
- `input` is one line handed to the implementation.

The implementation reads `name<TAB>input` lines and writes one `name true|false` line per case. A missing, repeated or
malformed answer, or a non-zero exit, stops the run (exit 2) before Lean starts.

`--header` holds imports, `open`s and definitions. Both Lean runs elaborate it again, so put large definitions (data,
certificates) in a module, `lake build` it, and import it.

## Exit codes and report

- `0`: every case agrees, and the kernel accepted every sampled case.
- `1`: a disagreement, any kernel verdict other than accepted, or (with `--kernels` or `--checker`) a checker that does
  not accept.
- `2`: bad cases, a protocol error, or a Lean error while evaluating; the message names the case.

`--json` writes the counts, each disagreement with its kernel verdict and which side was right, the sample, and the time
spent in each engine.

## Every checker bundled with Lean

`--kernels` replays each case the kernel judged through every checker that ships with Lean 4.37 and later: Lean's
kernel in default and paranoid mode, lean4lean, nanoda, con-leche and con-ron. Each case is stated with the kernel's
answer (the evaluator's when the kernel accepted it, the negation when it rejected it), compiled from `PROJECT` into a
temporary directory, exported with `leanexport`, and checked by `lake check --from-export --paranoid --json`, which runs
the checkers in a sandbox. Nothing is written to `PROJECT`. A checker that does not accept fails the run; the report has
each checker's judgement, the axioms used, and the output of every checker that did not succeed.

The export holds the whole import closure, so each run rechecks the imported libraries as well. For two cases that
import only Lean's core library, the step took 279 s of a 280 s run, with all six checkers accepting:

```
lean_diff.py proj cases.jsonl --header Header.lean --kernels -- python3 impl.py
```

(`proj` is a copy of `tools/tests/fixtures`, `Header.lean` and `cases.jsonl` are the `even` header and the cases `s1`
and `e3` from `tools/tests/test_lean_diff.py`, on Lean 4.37.0.) Batch many cases into one run.

`--checker CMD` (repeatable) adds any other checker, such as one from the
[Lean Kernel Arena](https://arena.lean-lang.org/): it reads the same export on stdin and answers in the arena's
convention, exit 0 to accept, 1 to reject and 2 to decline. It runs with or without `--kernels`; anything but
acceptance, a decline included, fails the run. Without `--kernels` no sandbox is involved, so give only checkers you
trust to run on your machine. With one external checker and no `--kernels`, the same two cases took 21.5 s of a 21.9 s
run, nearly all of it compiling and exporting:

```
lean_diff.py proj cases.jsonl --header Header.lean --checker CHECKER_BINARY -- python3 impl.py
```

## Generating cases

`--generate CMD --examples N` adds N generated cases. The pattern is Hypothesis's (MacIver and Donaldson,
[Test-Case Reduction via Test-Case Generation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2020.13),
ECOOP 2020): the generator makes every random decision through one function, `draw(n)`, which returns an integer in
`[0, n)`. The tool owns the sequence of draws, which it calls choices, and so can shrink a failure without knowing
anything about the domain.

The generator reads requests and writes one answer per request, both as JSON lines:

```
in:  {"id": 7, "seed": 1234, "choices": []}
out: {"id": 7, "prop": "...", "input": "...", "choices": [37, 1, 3]}      or      {"id": 7, "reject": true}
```

The k-th draw is `min(choices[k], n - 1)` while the given choices last, then random from `seed`, or `0` when `seed` is
null. The answer lists the values actually drawn. `reject` discards a draw that does not meet a precondition, as
`assume` does elsewhere. A complete generator for sums, in Python:

```python
import json, random, sys
for line in sys.stdin:
    r = json.loads(line)
    rnd, drawn = random.Random(r["seed"]), []
    def draw(n):
        k = len(drawn)
        v = min(r["choices"][k], n - 1) if k < len(r["choices"]) else (rnd.randrange(n) if r["seed"] is not None else 0)
        drawn.append(v)
        return v
    n = draw(60)
    m = sum(range(n)) + (draw(5) + 1 if draw(2) else 0)      # sometimes true, sometimes off by 1-5
    print(json.dumps({"id": r["id"], "prop": f"(List.range {n}).foldl (· + ·) 0 = {m}",
                      "input": f"sum {n} {m}", "choices": drawn}))
```

A generated disagreement is shrunk by its choices, with no shrinker. Each round:
1. Build smaller sequences: delete blocks of 8, 4, 2 or 1 choices; zero blocks; lower one value to `0`, `v - 2^j` or
   `v >> j`; put an adjacent pair in order.
2. Regenerate a case from each.
3. Keep the smallest one, in shortlex order (shorter first, then lexicographic), on which the implementation and the
   evaluator still disagree.

Every shrunk case is one the generator could have produced, so it meets the same preconditions. Zero is the simplest
value, so write generators where `draw` returning 0 means the simplest choice: an empty list, the first option, the
smallest number. The report gives each disagreement's choices and the shrunk case's choices, so a run can be replayed.

At most `--shrink-limit` disagreements are shrunk (default 3), and the report counts the rest.

## Shrinking a disagreement with your own shrinker

For cases from a file, which have no choices, `--shrink CMD` does the same job with a shrinker you write:

```
python3 tools/lean_diff.py PROJECT cases.jsonl --shrink "python3 shrink.py" -- ./my-checker
```

The shrinker reads one case as JSON on stdin and writes smaller candidates, best first, one JSON object
`{"prop": ..., "input": ...}` per line. It knows the domain: drop a branch, shorten a list, halve a number. Write
`input` and `prop` together, so the two still describe the same case.

The loop is generic:
1. Ask the shrinker for candidates.
2. Run the implementation and the evaluator on all of them. That is one Lean run per round.
3. Keep the first candidate on which they still disagree, and go back to step 1.

It stops when no candidate disagrees, or after `--shrink-rounds` steps (default 100). Candidates that do not elaborate,
that the implementation does not answer, or that the shrinker writes malformed are skipped. A failing shrinker leaves
the original case. The kernel judges both the original and the smallest case. The report gives the smallest case,
how many steps it took, and why shrinking stopped, if it stopped early.

## Making cases

Agreement on valid inputs alone says little, so make cases that should fail too, from a file or a generator. Start
from known-good inputs and change one number, drop an element, or swap two. A generator should make the
proposition false often, not only by chance. A mutant that stays `true` is a field the specification does not
constrain, which is worth a look either way.

Tests: `tools/tests/test_lean_diff.py` runs the real evaluator and kernel with a fake implementation, a fake
generator and a fake shrinker. The cases include:
- an evaluator made to lie with `@[implemented_by]`, which only the kernel catches;
- generated failures that shrink to the smallest failing case, including past values the generator rejects;
- a shrinker that writes broken candidates or fails, and a generator that writes junk or rejects everything;
- `--kernels` with a fake `lake check`: the theorems it receives, a checker that rejects, and a report that is junk or
  contradicts its exit code;
- `--checker` with a fake checker: the export it reads, alone and next to `--kernels`, and a rejection, a decline and
  a crash each failing the run.
