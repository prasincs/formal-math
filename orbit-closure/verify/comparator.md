# Comparator run, 2026-12-03

Result: **passed**, and the control was rejected.

`comparator.log`: [leanprover/comparator](https://github.com/leanprover/comparator) on `comparator.json`, from this folder.
- All four theorems state the same as in `OrbitChallenge.lean`.
- The axioms are `propext`, `Quot.sound` and `Classical.choice`.
- nanoda and Lean's kernel accept the solution's export.
- It ends with "Your solution is okay!".

`comparator-control.log`: the same run with one temporary edit to `OrbitChallenge.lean`, reverted afterwards.
`padded_permanent_not_mem` was given the statement `PaddedPermanentNotMemZariski`. The run was rejected:
"Challenge and solution theorem statement do not match: 'padded_permanent_not_mem'".

## Versions

The standalone comparator is deprecated; Lean 4.36 has it built into Lake as `lake comparator` (see
`../../single-level-gap/verify/comparator.md`). This project is on Lean 4.33.1, so the standalone comparator was used.

| Tool | Version |
|---|---|
| comparator | `c0c5a52`, the last commit before the move to Lake. Its `lean-toolchain` was changed from v4.33.0 to v4.33.1 to match this project. |
| lean4export | `15f6055e`, as pinned by that comparator's `lake-manifest.json` |
| landrun | `573aa72`, built from source; binary sha256 `9adbf9b92fd1c808e180e9ad7891d6524ab7e844ff4090adb8152e3a8bd1915a` |
| nanoda | `nanoda_lib` `7aa17cf`, built from source; binary sha256 `800313838f0d3b9594895ed58a1c2e742250408e2c155a1b250668ccc571b7c6` |

## Deviations from the comparator's README

- It ran as root in a container. There was no `systemd-run` wrapper, because the container has no user session bus.
- The kernel supports Landlock ABI v7. landrun warns that the ABI v9 and v10 restrictions (UNIX socket and UDP) are not
  enforced. The sandbox's network rules are therefore weaker than with a newer kernel.
- The project was built beforehand with `lake build`. This does not weaken the check: nanoda and Lean's kernel re-check
  the exported declarations rather than trusting the `.olean` files.
