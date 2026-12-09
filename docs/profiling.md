# Profiling a Lean file

Five tools in `tools/`, all run against one project folder so that its `lean-toolchain`, `LEAN_PATH` and the `leanOptions` of
`lakefile.toml` apply. Build the imports first (`lake build`). Smoke tests: `python3 -m unittest discover -s tools/tests -v`.

| Tool | Question | Source of the numbers |
|---|---|---|
| `lean_profile.py PROJECT FILE [THRESHOLD_MS]` | which declarations are slow, and is it elaboration or the kernel | Lean's own profiler and trace spans |
| `lake_buildtime.py PROJECT -- lake build` | which modules a whole build waits on, and what an edit costs | Lake's `Built <module> (<time>)` lines and the sources' `import` lines |
| `lean_timeline.py PROJECT FILE DECL` | within one proof: when each line ran, what it expanded into, which instance searches it made | Lean's trace spans with their timestamps (`trace.profiler.output`) |
| `lean_perf.py PROJECT FILE` | where inside the Lean binary the time goes (C++ kernel, runtime) | `perf record -e cpu-clock:u --call-graph dwarf` |
| `lean_twin.py FILE OUT_DIR --eval EXPR` | what kernel-oriented definitions compute, at native speed | a compiled copy of the definitions |

## Method

`lean_profile.py` runs `lake env lean` once with

- `-Dprofiler=true`: cumulative totals per category on stderr. The ones that matter: *type checking* (the kernel), *tactic
  execution*, *simp*, *typeclass inference*, *interpretation* (running compiled or interpreted Lean code: tactics, `#eval`,
  `decide` instances), *elaboration*, *import*.
- `--json -DElab.async=false -Dtrace.profiler=true -Dtrace.profiler.threshold=N`: trace messages on stdout, one JSON object per
  line. The tool reads the JSON messages, not the text. Each top-level `[Elab.command] [t]` message is one command: `t` (seconds)
  is its total time, elaboration and kernel together, and `pos` is where the command starts (its docstring, if it has one).
  `[Kernel] [t] typechecking declarations [NAME]` spans inside it are its kernel time. Auxiliary names (`X._proof_1_k`,
  `X.match_2`, `X._unsafe_rec`, `X.eq_1`) belong to `X`. Kernel spans nested in kernel spans are counted once.

Output: a ranked table (total ms, kernel ms, line, declaration), the sum, then the category totals. Spans shorter than the threshold
are not reported, so the kernel column undercounts what the *type checking* total shows by the sum of the short spans.
`--json OUT` saves the rows. `--top N` sets how many rows are printed.

## Pitfalls

1. **Asynchronous elaboration (the default) breaks attribution.** With `Elab.async=true`, proofs are elaborated in tasks
   outside the command that states them, and trace spans measure wall time, waiting included. Then the `[Elab.command]` spans
   lose the proofs, which reappear as separate `[Elab.async]` messages; a span can include time spent waiting in the task
   queue; and a kernel span can include waiting on earlier tasks. Per-declaration numbers inflated about 20× have been
   observed; how much depends on the file and the number of threads. `-DElab.async=false` makes every span the work of its own
   command. `lean_profile.py --async` keeps the default, to show the difference.
2. **`trace.profiler.output` (Firefox profiler JSON) has no declaration names by default.** Its frames are named by syntax
   kind (`Elab.command: Lean.Parser.Command.theorem`). With `-Dtrace.profiler.output.pp=true` each frame also carries its
   message, such as `Elab.definition.header: MS.conj`; `lean_timeline.py` relies on that. Formatting the messages slows
   Lean's exit several times over.
3. **`lake env lean` does not apply the lakefile's `leanOptions`.** The tools pass the package's options from `lakefile.toml`
   as `-D` flags, followed by any `--opt NAME=VALUE`.
   - The tools stop instead of guessing when the options cannot be read: for a `lakefile.lean` (a program), and for a
     `lean_lib` with its own `leanOptions` (which apply only to its modules).
   - In those cases, pass the options with `--opt` and add `--no-lakefile-options`.
   - Running with the wrong options would profile a different elaboration: `maxHeartbeats`, `autoImplicit` and the
     `pp`/`linter` options all change what Lean does.
4. **`X in cmd` is reported twice by Lean.** For example `set_option maxHeartbeats N in theorem t ...`: the inner command is one
   message, and the `... in` wrapper is another whose time contains it. The tool skips the wrapper.
5. **The interpreter has a recursion limit.** `#eval` of continuation-passing code aborts with "deep recursion was detected at
   'interpreter'", even with a large `--tstack`; see `lean_twin.py` below.

## `lake_buildtime.py`: a whole build

Lake prints each compiled module's time (`✔ [n/N] Built Bridge (25s)`). `lake_buildtime.py` runs the build, stamps each line
as it arrives, and reads the import lines of the sources. It reports:
- the summed compile time against the wall time, and how many modules ran at once;
- the **longest import chain**: the path whose times add up to the most. No number of cores builds faster than that;
- with `--from MODULE`, what editing that module costs: every module importing it, transitively, rebuilds, and the longest
  chain from it is the wall-time floor of an edit-and-build loop.

On `orbit-closure`, with its own modules removed (`rm -rf .lake/build`) and its dependencies already built, on the 4-core VM:

```
$ python3 ../tools/lake_buildtime.py . --from Bridge -- lake build
5 modules compiled, 48.6 module-seconds, 47.5 s wall
parallelism: mean 1.0 modules at once, peak 2
longest import chain: 42.3 s (89% of the wall time), 4 modules
       5.3  OrbitStatement
      25.0  Bridge
       7.3  Variants
       4.7  OrbitMain
...
editing Bridge: 4 modules rebuild, 43.3 module-seconds; chain floor 37.0 s: Bridge → Variants → OrbitMain
```

The build is chain-bound: the chain is 89% of the wall time, and on average one core of four was busy. More cores would not
help. Making `Bridge` faster, or splitting it into modules that do not import each other, would.

The same build run first after the machine had been idle took 466 s of wall time and 313 module-seconds, 6.5 times as long
per module; the cause was not established. Time a build twice before comparing.

Lake prints no time for modules it replays or restores from a cache, so time a cold build. Its times are rounded down to
whole seconds above 10 s.

## `lean_timeline.py`: one proof, line by line

`lean_profile.py` says which declaration is slow. `lean_timeline.py` says which line of it is slow, when that line ran, and
what it did. It runs the file once, synchronously, with `-Dtrace.profiler.output` (and `.pp=true`, so each span carries its
text). It rebuilds the span tree from the timestamps and matches each tactic span to the source line it came from. Run on
`orbit-closure` (`python3 tools/lean_timeline.py orbit-closure Bridge.lean MS.conj --top 6`):

```
MS.conj (Bridge.lean:358–493): 11967.5 ms; 104 of 136 lines matched a span
  start ms    own ms  search ms   line  source
    5733.8    2591.6     2574.7    437  let μ : N →ₐ[E] L := IsAlgClosed.lift
    3758.2     956.5      838.6    432  have finG : Finite G := Finite.of_equiv _ (galRestrict R E N C).toEquiv
    4714.7     913.0      719.3    433  have inv : Algebra.IsInvariant R C G := Algebra.isInvariant_of_isGalois' R E N C
    2420.8     716.8      389.5    409  let iC : B →+* C :=
    8598.2     554.5      477.9    442  rw [← IsScalarTower.algebraMap_apply R C N, IsScalarTower.algebraMap_apply R E N, AlgHom.c
    1014.8     492.8      443.3    392  have st2 : IsScalarTower R N Ω := IsScalarTower.of_algebraMap_eq fun r => by
```

- **Own time** is a line's span minus the spans of the lines nested under it, so the column adds up without double counting.
- **Search** is the instance-search time within that own time.
- **`--out FILE`** writes every line's span, its instance-search intervals, the steps Lean expanded it into (`have` →
  `focus`, `refine`, `case`) and its slowest search goals.
- [visualizations/bridge-profile.html](visualizations/bridge-profile.html) draws that output as a timeline.

Limits:
- Lines are matched by text, so a line with several tactics (`rw [h]; rfl`) is placed by its first one.
- A line that ran under the threshold has no span.
- Formatting the span texts makes Lean's exit several times slower than the elaboration itself: about 4 minutes for
  `Bridge.lean`.
- The time varies between runs: `MS.conj` took 9.1 s in the profile above and 12.0 s here.

## `lean_perf.py`: inside the binary

Runs a single-threaded synchronous `lean -j1 -DElab.async=false` under `perf record -e cpu-clock:u --call-graph dwarf`. Then it prints `perf report`
by symbol twice: by self time, and inclusive (`--children`). `cpu-clock` is a software event, so it works in a VM with no hardware
counters and with `kernel.perf_event_paranoid = 2`. That setting forbids kernel samples, hence `:u`: perf 6.1 refuses a plain
`cpu-clock` there instead of falling back to user space. `libleanshared.so` ships with symbols and DWARF debug info but without
frame pointers: frame-pointer call graphs (`-g`) stop at the leaf, so that the inclusive table equals the self table. Hence
`--call-graph dwarf`. Template arguments in C++ symbols are printed as `<…>`.

Measured in CI (`.github/workflows/tools.yml`, perf 6.1 in the container, GitHub runner, kernel 7.0) on
`tools/tests/fixtures/Slow.lean`, whose time is a `decide +kernel` on `Nat` arithmetic:

| self % | symbol | | inclusive % | symbol |
|---|---|---|---|---|
| 20.7 | `lean_dec_ref_cold` | | 61.9 | `lean::type_checker::whnf` |
| 17.5 | `std::__1::__hash_table<…>::find<…>` (expression caches) | | 59.4 | `lean::type_checker::reduce_nat` |
| 4.5 | `__hash_table<…>::__emplace_unique` | | 55.6 | `lean::type_checker::reduce_recursor` |
| 4.0 | `__hash_table<…>::__do_rehash` | | 41.7 | `lean::environment::add_theorem` |
| 2.8 | `mi_free` | | | |
| 2.5 | `lean::replace_rec_fn::apply` | | | |

So the kernel's reductions (`whnf`, `reduce_recursor`, `reduce_nat`) account for most of the time, and inside them the time goes to
reference counting, the allocator and expression hash tables rather than to the reductions themselves.

Without `perf` on the host, build the container and pass it:

    docker build -t lean-perf -f tools/perf/Containerfile tools/perf
    python3 tools/lean_perf.py <project> <File>.lean --container lean-perf

The container mounts the toolchain and the project read-only at their host paths, with no network. It runs with
`--security-opt seccomp=unconfined --cap-add PERFMON`. In CI at paranoid 2, sampling with call graphs was refused without
`CAP_PERFMON`, for root and for a normal user in the container alike. `perf.data` goes to `--out`
(default `perf-out/`).

## `lean_twin.py`: evaluating kernel-oriented code

Definitions written for `decide +kernel` often use raw recursors (`Bool.rec`, `List.rec`, `Nat.rec`, a structure's `.rec`). The
compiler rejects these ("code generator does not support recursor"), so such definitions are `noncomputable` and `#eval` cannot
run them. Rewritten with `match`, continuation-passing code still overflows the interpreter.

The twin:

- keeps the definitions, removes `noncomputable`, and drops theorems, lemmas, examples, `#` commands and `attribute`;
- replaces `X.rec (motive := M) a b t` by `X.twinRec a b t`, dropping the motive argument by balanced-paren parsing;
- prepends compiled helpers with the same argument order:
  - `Bool.twinRec` is `@[macro_inline]`, so only the chosen branch is evaluated, as in the kernel;
  - `List.twinRec` uses structural recursion;
  - `Nat.twinRec` is a loop;
  - a structure's `X.twinRec` is `X.casesOn`;
- compiles with `lean -c` and `leanc`, and prints `EXPR = VALUE` for each `--eval`.

`--check` makes the comparison differential. It appends `example : (EXPR) = (VALUE) := by decide +kernel` for every value to a copy
of the original file and runs `lean` on it, so every native value is confirmed by the kernel. Choose sample calls the kernel can
afford.

Limits:

- The helpers' motive is non-dependent. A dependent use fails to elaborate in the twin, and the failure is visible.
- The twin computes the recursive argument of `List.twinRec` and `Nat.twinRec` eagerly. The values are the same as the kernel's,
  but the work can be greater.
- Only `Init`, `Std` and `Lean` imports can be linked.

Measured on `tools/tests/fixtures/KernelCPS.lean` (Lean 4.33.1, 4-core VM):

- **Interpreter.** `#eval` of the continuation-passing sum `sumC` over a list of 3·10⁶ elements aborts with "deep recursion was
  detected at 'interpreter'", both at the default stack and with `--tstack=4000000`. With `--tstack=64000000`, thread creation
  fails.
- **Twin.** The native twin computes the same sum, and the `List.rec` version `sumK`, on the default 8 MB stack.
- **Twin, 10⁷ elements.** At 10⁷ elements the native code overflows too, even with `ulimit -s unlimited`, since the continuation
  chain is that deep.

## Worked example: `orbit-closure/Bridge.lean`

Lean 4.33.1, 4-core VM, Mathlib built from source, imports built. `cd orbit-closure && python3 ../tools/lean_profile.py . Bridge.lean`
takes 40.5 s of wall time:

```
        ms  kernel ms   line  declaration
    9102.3      212.4    358  MS.conj
    4480.1      232.9    543  MS.arc
    4127.5      155.4    237  MS.descend
    2455.1      173.0   1327  MS.approximates_of_arc
    1203.7       91.3    707  MS.charmatrix_mul_W
    1000.0       45.6   1043  MS.cost_cp
     967.6       18.7    759  MS.det_border
     854.3       90.4   1277  MS.arc_of_orbit
     834.1       67.2    332  MS.extend
     802.5       24.8    855  MS.cp_eq
     800.2       22.7   1431  MS.numerics
     696.1       44.9    180  MS.series_of_dedekind
   35815.7     1345.1         sum of 83 commands above 10 ms

category totals (-Dprofiler=true), ms:
    1780.0  type checking  (kernel)
    8730.0  tactic execution
    1770.0  simp
    3160.0  interpretation
   20500.0  typeclass inference
     704.0  elaboration
    3170.0  import
```

Reading:

- **Elaboration, not the kernel.** The kernel takes 1.8 s of about 37 s.
- **Typeclass inference** takes 20.5 s, more than half. The file works in towers of rings, fields and algebras (`IsScalarTower`,
  `IsIntegral`, Galois groups), where instance search is expensive.
- **Three theorems** (`conj`, `arc`, `descend`) take 49% of the commands' time.
- **`MS.conj`.** One line, `let μ : N →ₐ[E] L := IsAlgClosed.lift`, takes a fifth of its time. Two instance searches for
  `Module.IsTorsionFree` make up nearly all of that line. The rest is spread over `have` and `let` steps of 0.3–1 s each, such
  as `have finG : Finite G := ...` and `have st2 : IsScalarTower R N Ω := ...`. See `lean_timeline.py` below.
- **Where to look first:** instance arguments supplied by hand, or `letI`/`haveI` hoisted out of repeated goals.

The same file with `--async` (the default elaboration mode) gives a different and wrong table:

| | synchronous | asynchronous |
|---|---|---|
| `MS.conj` in its `[Elab.command]` span | 9102 ms | 49 ms |
| kernel span of the inductive `MS.Slp` (line 936) | 31 ms (whole command) | 11 038 ms |
| sum of `[Elab.command]` spans | 35.8 s | 13.0 s |
| sum of `[Elab.async]` spans | none | 41.3 s, more than the 24 s wall time |

The proofs left their commands, and the `Slp` kernel span contains about 11 s of waiting. In this file the per-proof
`[Elab.async]` spans were inflated only moderately against the synchronous times: median 1.06×, at most 1.5× over 52 proofs.
The large errors were in where the time landed.

The other files of the project: `OrbitStatement.lean` 4.6 s wall, nearly all import (3.2 s); `BorderDet.lean` 7.4 s, slowest
`MS.arc_general` 645 ms; `Variants.lean` 6.7 s, slowest `MS.arc_of_zariski` 970 ms. The project has no kernel-oriented definitions,
so `lean_twin.py` is shown on the test fixture only.
