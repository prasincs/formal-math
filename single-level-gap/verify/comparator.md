# Comparator run, 2026-12-03

Result: **passed**, and the control was rejected.

`comparator.log`: `lake comparator --paranoid` on `comparator.json`, from this folder, with Lean 4.36.0's built-in comparator.
- All three theorems state the same as in `SLGapChallenge.lean`.
- The axioms are `propext`, `Classical.choice` and `Quot.sound`.
- Seven checkers accept the solution's export of about 31.8k declarations: nanoda (enabled by `comparator.json`, then run
  again by `--paranoid`), Lean's paranoid checker, lean4lean, con-leche, con-ron, and Lean's default kernel.
- It ends with "Your solution is okay!".

`comparator-control.log`: `lake comparator` with one temporary edit to `SLGapChallenge.lean`, reverted afterwards.
`single_level_lower` was given the statement `SingleLevelGap`. The run was rejected:
"Challenge and solution theorem statement do not match: 'single_level_lower'".

## Setup

- Lake builds and exports the project inside a `bwrap` sandbox (bubblewrap from the distribution's package). All the
  checkers are the ones shipped with the Lean 4.36.0 toolchain.
- `enable_nanoda` makes Lake look for `nanoda_bin` on `PATH`. elan does not put it there, so the toolchain's `bin`
  directory was added: `PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH`.
- It ran as root in a container.
- The project was built beforehand with `lake build`, and Lake replayed that build inside the sandbox. This does not
  weaken the check: every checker re-checks the exported declarations rather than trusting the `.olean` files.
