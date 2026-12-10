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
- `1`: a disagreement, or any kernel verdict other than accepted.
- `2`: bad cases, a protocol error, or a Lean error while evaluating; the message names the case.

`--json` writes the counts, each disagreement with its kernel verdict and which side was right, the sample, and the time
spent in each engine.

## Shrinking a disagreement

A disagreement on a large input says something is wrong, not what. `--shrink CMD` makes it small first:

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

The tool takes cases; it does not invent them. Agreement on valid inputs alone says little, so include inputs that should
fail: change one number in a known-good input, drop an element, swap two. A mutant that stays `true` is a field the
specification does not constrain, which is worth a look either way.

Tests: `tools/tests/test_lean_diff.py` runs the real evaluator and kernel with a fake implementation and a fake
shrinker. The cases include an evaluator made to lie with `@[implemented_by]`, which only the kernel catches, and a
shrinker that writes broken candidates or fails.
