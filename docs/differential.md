# Differential testing against a Lean specification

`tools/lean_diff.py` checks an external implementation (a fast checker in C++, Rust, anything with stdin and stdout)
against a decidable Lean proposition, case by case. The fast engines do the volume; the kernel judges.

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

## Making cases

The tool takes cases; it does not invent them. Agreement on valid inputs alone says little, so include inputs that should
fail: change one number in a known-good input, drop an element, swap two. A mutant that stays `true` is a field the
specification does not constrain, which is worth a look either way.

Tests: `tools/tests/test_lean_diff.py` runs the real evaluator and kernel with a fake implementation, including an
evaluator made to lie with `@[implemented_by]`, which only the kernel catches.
