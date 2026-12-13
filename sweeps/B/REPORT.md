# Sweep B report: replaced implementations (Init/Std) and BitVec at large widths. Lean 4.36.0 (commit 611c117b)
Run dir: /tmp/claude-0/s/746319820487/scratchpad/sweepB (this session). Commands run from there with PATH=$HOME/.elan/bin:$PATH.

## 1. Target and scope
**Part 1.** Ran the brief's grep: 122 hits. 26 are comments or docstrings; 96 are attributes (34 `@[implemented_by]`, 62 `@[csimp]`). The grep misses 3 more: `@[cbv_opaque, implemented_by opaqueFix/opaqueFix₂/opaqueFix₃]` on `WellFounded.extrinsicFix/₂/₃` (Init/WFExtrinsicFix.lean). No `attribute [implemented_by ..]` forms exist. I tested 149 expressions over 78 attributes plus extrinsicFix. Each is stated true and also negated (298 cases). Inputs go through `@[noinline] def bb (a) := a`, which the kernel unfolds but the compiler cannot fold; the compiled C makes 92 `bb` calls.
Engines: kernel on every case, interpreter (`#eval`), compiled exe, six kernels.

**Part 2.** In 4.36, NO BitVec op in the target list has `@[extern]` or `@[implemented_by]`, and the only BitVec `@[csimp]` is `flattenList → flattenListFast`, which I tested in Part 1. (`grep -rnE 'extern|implemented_by|csimp' Init/Data/BitVec` finds nothing else; nothing in `Lean/Compiler` touches BitVec ops.) So compiled BitVec code differs from the kernel only through the Nat/Int externs underneath: `lean_nat_add/sub/mul/div/mod/pow/shiftl/shiftr/land/lor/lxor/dec_eq/dec_lt`, `lean_int_emod/neg/sub/dec_lt/dec_le` and `Nat.cast`. Those are the paths that cross the scalar/bignum boundary at 63/64/65 bits. `Int.shiftRight` (used by sshiftRight) and `Int.toNat` have no extern. I weighted the generator to the Int-path ops (toInt, ofInt, signExtend, sshiftRight, slt/sle, sdiv/srem/smod) by giving them separate table entries. Lean's scalar Int boundary is at 2^31, so I added widths 31, 32 and 33 to the brief's widths: 0 1 7 8 31 32 33 63 64 65 127 128 129 256 1000.
Ops (37): add sub mul neg abs and or xor not udiv umod sdiv srem smod smtUDiv smtSDiv shiftLeft ushiftRight sshiftRight rotateLeft rotateRight signExtend zeroExtend extractLsb' append replicate toInt ofInt toNat ofNat msb getLsbD getMsbD slt sle ult ule.
Values: 0, 1, all ones, intMin, intMax, 2^k, 2^k±1, random. Shift and index amounts: 0, 1, w-1, w, w+1, 2w, w+64, random up to 3w+3, and random up to 4096. About 1 case in 8 is false.
Exclusions: Float, FloatArray, USize, as the brief says. Shift amounts stay at most w+4096, below the 2^32 abort. `replicate` count is at most 3 (at most 2 when w > 256), to keep the result width at most 3000. `BitVec.pow` is excluded: it unfolds structurally y times in the kernel.

## 2. Runs
| Run | Engines | Cases | False | Disagreements | Time | Command |
|---|---|---|---|---|---|---|
| rt-s1..s12 | compiled exe reading inputs at run time + interpreter + kernel on EVERY case + Python model | 23,474 | 2,900 | 0 | 15-18 s per seed (judge file ≤1,973 theorems) | `N=2100 ./run_all.sh` (rt loop: `python3 lean_diff.py engine --generate "python3 ops.py" --examples 2100 --seed $s --kernel-sample 100000 --json runs/rt-s$s.json -- python3 impl_rt.py engine runs/model.log`) |
| model.log | Python model vs compiled value, case by case | 23,474 lines | - | 0 mismatches | - | `awk '{split($3,a,"=");split($4,b,"="); if(a[2]!=b[2]) n++} END{print n+0}' runs/model.log` |
| lit-s1..s12 | compiled exe with literals + interpreter (same cases; kernel already judged them in rt) | 23,474 | 2,900 | 0 | 28-32 s per seed | `run_all.sh` lit loop: `... --kernel-sample 0 ... -- python3 impl_lit.py litproj` |
| fold measurement (lit, seed 12) | IR inspection | 1,926 | - | - | - | inline script over litproj/.lake/build/ir/Main.c: **27 of 1,926 (1.4%) folded to a constant**. The compiler does not fold BitVec ops (it calls `l_BitVec_ofNat` at init), unlike the scalar sweep's 45%. |
| kernels-bitvec | `lake check --paranoid`: six kernels | 19,691 distinct theorems in 10 modules | - | 0; **all 6 accept** | build 17 s + check 378 s | `python3 kernels.py kern 2100 $(seq 1 12)` (after moving P1 out), then `./kchk.sh kern runs/kernels-bitvec.log` |
| p1 | compiled exe (bb inputs) + interpreter + kernel on every case | 298 | 149 | 0 | 10 s | `cd p1 && python3 p1.py proj && python3 ../lean_diff.py proj cases.jsonl --header header.lean --kernel-sample 100000 --json ../runs/p1.json -- python3 impl_lit1.py proj cases.jsonl` |
| kernels-p1-pass1 | six kernels on the 286 Part 1 theorems the kernel accepted | 286 | - | con-leche and con-ron reject p1_f147 | 284 s | `./kchk.sh kern1 runs/kernels-p1-pass1.log` |
| kernels-p1-pass2 | the same without case 147 (t/f) | 284 | - | 0; all 6 accept | 354 s | `sed -i '/^theorem p1_[tf]147 /d' kern1/Sweep/P1.lean; ./kchk.sh kern1 runs/kernels-p1-pass2.log` |
| control | planted bug (below) | 1,860 | 250 | 21, all rotateLeft | 43 s | see §5 |

## 3. FINDINGS.md (`python3 ledger.py runs > FINDINGS.md`)
# Evaluator-vs-kernel sweep B (replaced implementations; BitVec): findings

| Run | Cases | False | Disagreements | Kernel-judged | Kernel rejections |
|---|---|---|---|---|---|
| lit-s1 | 1962 | 255 | 0 | 0 | 0 |
| lit-s10 | 1939 | 242 | 0 | 0 | 0 |
| lit-s11 | 1965 | 246 | 0 | 0 | 0 |
| lit-s12 | 1926 | 238 | 0 | 0 | 0 |
| lit-s2 | 1961 | 214 | 0 | 0 | 0 |
| lit-s3 | 1973 | 220 | 0 | 0 | 0 |
| lit-s4 | 1949 | 247 | 0 | 0 | 0 |
| lit-s5 | 1951 | 263 | 0 | 0 | 0 |
| lit-s6 | 1958 | 246 | 0 | 0 | 0 |
| lit-s7 | 1968 | 250 | 0 | 0 | 0 |
| lit-s8 | 1965 | 240 | 0 | 0 | 0 |
| lit-s9 | 1957 | 239 | 0 | 0 | 0 |
| p1 | 298 | 149 | 0 | 298 | 12 |
| rt-s1 | 1962 | 255 | 0 | 1962 | 0 |
| rt-s10 | 1939 | 242 | 0 | 1939 | 0 |
| rt-s11 | 1965 | 246 | 0 | 1965 | 0 |
| rt-s12 | 1926 | 238 | 0 | 1926 | 0 |
| rt-s2 | 1961 | 214 | 0 | 1961 | 0 |
| rt-s3 | 1973 | 220 | 0 | 1973 | 0 |
| rt-s4 | 1949 | 247 | 0 | 1949 | 0 |
| rt-s5 | 1951 | 263 | 0 | 1951 | 0 |
| rt-s6 | 1958 | 246 | 0 | 1958 | 0 |
| rt-s7 | 1968 | 250 | 0 | 1968 | 0 |
| rt-s8 | 1965 | 240 | 0 | 1965 | 0 |
| rt-s9 | 1957 | 239 | 0 | 1957 | 0 |
| model.log | 23474 | - | - | - | - |
| kernels-bitvec.log | - | - | - | - | 6 kernels accept: Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default |
| kernels-p1-pass1.log | - | - | - | - | 4 kernels accept: Lean paranoid, lean4lean, nanoda, Lean default |
| kernels-p1-pass2.log | - | - | - | - | 6 kernels accept: Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default |

## Findings (2)

- **cross-kernel** kernels-p1-pass1.log `-`: con-leche rejects: application type mismatch [at theorem p1_f147._proof_1_1, fold position 12245] (--verified) t=16.3s
- **cross-kernel** kernels-p1-pass1.log `-`: con-ron rejects: application type mismatch [at thm p1_f147._proof_1_1, fold position 12245] (--verified) t=19.599s

## Kernel could not reduce (12 cases; untestable, not findings)

p1:`f142`, p1:`f45`, p1:`f47`, p1:`t47`, p1:`f148`, p1:`t142`, p1:`f46`, p1:`t48`, p1:`t46`, p1:`t148`, p1:`t45`, p1:`f48`


## 4. Findings
**Evaluator vs kernel: none.** There are 0 compiled-or-interpreter disagreements and 0 kernel-vs-all disagreements in Part 1 or Part 2, and 0 model mismatches.

**Cross-kernel (outside the BitVec target; found through Part 1 case 147): con-leche and con-ron do not unfold `theorem` bodies during reduction. Lean's default and paranoid kernels, lean4lean and nanoda do.** Any `decide +kernel` whose reduction passes through a theorem is therefore rejected by the two con kernels, and Lean accepts it. Here the theorem is the `Acc` proof under `WellFounded.fix (measure id).wf`. This is an incompleteness of con-*, not a soundness issue: they reject a proof that the reference kernel accepts.
Minimal reproducer (repro_acc_theorem.lean, Lean 4.36.0):
```
-- Lean 4.36.0. `lake check --paranoid`: Lean default, Lean paranoid, lean4lean, nanoda accept;
-- con-leche (--verified and --trusted) and con-ron reject `c._proof_1_1` with "application type mismatch".
-- With `def accZero` instead of `theorem accZero`, all six accept.
theorem accZero : Acc (fun (_ _ : Nat) => False) 3 := Acc.intro 3 (fun _ h => h.elim)
theorem c : (Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x) accZero : Nat) = 3 := by decide +kernel
```
Reproduced 4 times:
- in the full Part 1 project;
- in a standalone project with `WellFounded.fix … 1 = 0`;
- with the `fix` body ignoring the recursive call (`a`);
- with the 2-line file above (`c`).
Controls:
- `Acc.rec` on a literal `Acc.intro`: all 6 accept.
- `accZero` as a `def`: all 6 accept.
- `con-leche --trusted` rejects as `--verified` does, so the certificate layer is not the cause.
The harness is ruled out: the same result comes from `leanexport` plus calling con-leche or con-ron directly.
Upstream search, `gh api -X GET search/issues -f q='repo:leanprover/lean4 is:issue <terms>'`, for: con-leche Acc; con-leche theorem; con-ron Acc; con-leche reject; con-ron rejects; kernels disagree Acc.rec; con-leche application type mismatch; Acc.rec theorem unfold kernel. Nothing matching. Nearest: #16290 (con-* hit limits on a large export) and #16613 (structure/projection reduction). Not filed.
A side effect for the harness: con-* stop at the first rejection, so one such theorem hides their verdict on everything after it in the same project. Keep them in a separate project, as I did here.

**Also noted:** nanoda prints `Skipped exported but unpermitted axioms ["sorryAx"]` on every export, including the 2-line file. This is the export's Init content, not a `sorry` in our files (grep finds none).

## Part 1 table (attribute → definition the kernel reduces → code that runs instead → result)
Test result key: **T** = tested, all engines agree, kernel accepts, all 6 kernels accept (except where noted). **K** = kernel could not reduce. **U** = untestable, with the reason given.
| Location | Attr | Kernel reduces | Runs instead | Result |
|---|---|---|---|---|
| Init/Dynamic.lean:60 | implemented_by | TypeName.typeName | TypeName.typeNameImpl | U opaque |
| Init/Dynamic.lean:83 | implemented_by | Dynamic.typeName | Dynamic.typeNameImpl | U opaque |
| Init/Dynamic.lean:97 | implemented_by | Dynamic.get? | Dynamic.get?Impl | U opaque |
| Init/Dynamic.lean:108 | implemented_by | Dynamic.mk | Dynamic.mkImpl | U opaque |
| Init/Core.lean:151 | csimp | Thunk.fn | Thunk.fnImpl | T |
| Init/ShareCommon.lean:72 | implemented_by | StateFactory.mk | StateFactory.mkImpl | U opaque |
| Init/ShareCommon.lean:83 | implemented_by | State.mk | mkStateImpl | U opaque |
| Init/Prelude.lean:1093 | csimp | Bool.and | Bool.Internal.and | T |
| Init/Prelude.lean:1097 | csimp | Bool.or | Bool.Internal.or | T |
| Init/Prelude.lean:1101 | csimp | Bool.not | Bool.Internal.not | T |
| Init/Prelude.lean:5510 | implemented_by | TSyntaxArray.raw | TSyntaxArray.rawImpl | U opaque |
| Init/Prelude.lean:5517 | implemented_by | TSyntaxArray.mk | TSyntaxArray.mkImpl | U opaque |
| Init/Prelude.lean:6088 | implemented_by | mkMethods | mkMethodsImp | U opaque |
| Init/Prelude.lean:6099 | implemented_by | getMethods | getMethodsImp | U opaque |
| Init/System/ST.lean:212 | implemented_by | Ref.modify | Ref.modifyUnsafe | U ST refs are opaque primitives |
| Init/System/ST.lean:217 | implemented_by | Ref.modifyGet | Ref.modifyGetUnsafe | U ST refs are opaque primitives |
| String/Basic.lean:2057 | csimp | Slice.Pos.next | Slice.Pos.nextFast | K via Slice.chars iterator; T via drop/copy and String.length (path through Pos.next not verified) |
| String/Csimp.lean:23 | csimp | toList | toListImpl | T |
| String/Decode.lean:124 | csimp | utf8EncodeChar | utf8EncodeCharFast | T |
| Nat/Lemmas.lean:1902 | csimp | decidableBallLT | decidableBallLTTR | T |
| Nat/Lemmas.lean:1932 | csimp | decidableExistsLT | decidableExistsLTTR | T |
| Nat/Lemmas.lean:1964 | csimp | decidableExistsLT' | decidableExistsLT'TR | T |
| Nat/Basic.lean:26 | csimp | Nat.rec | Nat.recCompiled | T |
| Nat/Basic.lean:1223 | csimp | «repeat» | repeatTR | T |
| Nat/Fold.lean:145 | csimp | fold | foldTR | T |
| Nat/Fold.lean:170 | csimp | any | anyTR | T |
| Nat/Fold.lean:194 | csimp | all | allTR | T |
| Fin/Fold.lean:265 | csimp | foldl | foldlTR | T |
| RArray.lean:56 | csimp | RArray.get | RArray.getImpl | T |
| BitVec/Lemmas.lean:3171 | csimp | BitVec.flattenList | BitVec.flattenListFast | T |
| List/Sort/Impl.lean:72 | csimp | merge | mergeTR | K wf recursion: kernel failed to reduce (2 inputs); compiled and interpreter agree |
| List/Sort/Impl.lean:240 | csimp | mergeSort | mergeSortTR₂ | K on non-empty input (wf recursion); T on [] |
| List/BasicAux.lean:192 | implemented_by | mapMonoM | mapMonoMImp | T |
| List/ControlImpl.lean:29 | csimp | flatMapM | flatMapMTR | T |
| List/SplitOn/Basic.lean:50 | csimp | splitOnP | splitOnPTR | T |
| List/Impl.lean:78 | csimp | set | setTR | T |
| List/Impl.lean:113 | csimp | List.filterMap | filterMapTR | T |
| List/Impl.lean:144 | csimp | foldr | foldrTR | T |
| List/Impl.lean:165 | csimp | List.flatMap | flatMapTR | T |
| List/Impl.lean:185 | csimp | flatten | flattenTR | T |
| List/Impl.lean:210 | csimp | take | takeTR | T |
| List/Impl.lean:241 | csimp | takeWhile | takeWhileTR | T |
| List/Impl.lean:268 | csimp | dropLast | dropLastTR | T |
| List/Impl.lean:287 | csimp | List.findRev? | List.findRev?TR | T |
| List/Impl.lean:314 | csimp | List.findSomeRev? | List.findSomeRev?TR | T |
| List/Impl.lean:348 | csimp | List.replace | replaceTR | T |
| List/Impl.lean:385 | csimp | modify | modifyTR | T |
| List/Impl.lean:416 | csimp | insertIdx | insertIdxTR | T |
| List/Impl.lean:440 | csimp | List.erase | eraseTR | T |
| List/Impl.lean:470 | csimp | eraseP | erasePTR | T |
| List/Impl.lean:504 | csimp | eraseIdx | eraseIdxTR | T |
| List/Impl.lean:539 | csimp | zipWith | zipWithTR | T |
| List/Impl.lean:564 | csimp | zipIdx | zipIdxTR | T |
| List/Impl.lean:607 | csimp | intercalate | intercalateTR | T |
| List/Basic.lean:596 | csimp | List.append | appendTR | T |
| List/Basic.lean:2412 | csimp | List.length | List.lengthTR | T |
| List/Basic.lean:2445 | csimp | map | mapTR | T |
| List/Basic.lean:2478 | csimp | filter | filterTR | T |
| List/Basic.lean:2509 | csimp | List.replicate | List.replicateTR | T |
| List/Basic.lean:2532 | csimp | leftpad | leftpadTR | T |
| List/Basic.lean:2554 | csimp | unzip | unzipTR | T |
| List/Basic.lean:2582 | csimp | range' | range'TR | T |
| List/Basic.lean:2615 | csimp | intersperse | intersperseTR | T |
| List/Attach.lean:46 | implemented_by | attachWith | attachWithImpl | T |
| List/Attach.lean:66 | csimp | pmap | pmapImpl | T |
| ByteArray/Basic.lean:184 | csimp | ByteArray.append | ByteArray.fastAppend | T |
| ByteArray/Basic.lean:272 | implemented_by | forIn | ByteArray.forInUnsafe | T |
| ByteArray/Basic.lean:322 | implemented_by | foldlM | foldlMUnsafe | T |
| Repr.lean:246 | implemented_by | repr | reprFast | T |
| Vector/Attach.lean:40 | implemented_by | attachWith | attachWithImpl | T |
| Vector/Attach.lean:91 | csimp | pmap | pmapImpl | T |
| Option/Attach.lean:39 | implemented_by | attachWith | attachWithImpl | T |
| Array/BasicAux.lean:84 | implemented_by | Array.mapMonoM | mapMonoMImp | T |
| Array/DecidableEq.lean:117 | csimp | instDecidableEq | instDecidableEqImpl | T |
| Array/DecidableEq.lean:145 | csimp | instDecidableEqEmp | instDecidableEqEmpImpl | T |
| Array/DecidableEq.lean:149 | csimp | instDecidableEmpEq | instDecidableEmpEqImpl | T |
| Array/Basic.lean:557 | implemented_by | modifyM | modifyMUnsafe | T |
| Array/Basic.lean:610 | implemented_by | forIn' | Array.forIn'Unsafe | T |
| Array/Basic.lean:679 | implemented_by | foldlM | foldlMUnsafe | T |
| Array/Basic.lean:744 | implemented_by | foldrM | foldrMUnsafe | T |
| Array/Basic.lean:786 | implemented_by | mapM | mapMUnsafe | T |
| Array/Basic.lean:824 | implemented_by | mapFinIdxM | mapFinIdxMUnsafe | T |
| Array/Basic.lean:970 | implemented_by | anyM | anyMUnsafe | T |
| Array/Attach.lean:44 | implemented_by | attachWith | attachWithImpl | T |
| Array/Attach.lean:89 | csimp | pmap | pmapImpl | T |
| FloatArray/Basic.lean:143 | implemented_by | forIn | FloatArray.forInUnsafe | U Float out of scope |
| FloatArray/Basic.lean:180 | implemented_by | foldlM | foldlMUnsafe | U Float out of scope |
| Init/While.lean:69 | implemented_by | repeatM | repeatM.erased | U defined through partial def repeatM.impl (opaque to the kernel) |
| Init/WFComputable.lean:46 | csimp | Acc.rec | Acc.recC | T kernel/interp/compiled; con-leche and con-ron REJECT (cross-kernel finding) |
| Init/WFComputable.lean:60 | csimp | Acc.ndrec | Acc.ndrecC | covered only indirectly (WellFounded.fix) |
| Init/WFComputable.lean:69 | csimp | Acc.ndrecOn | Acc.ndrecOnC | covered only indirectly |
| Init/WFComputable.lean:83 | csimp | fixF | fixFC | T via WellFounded.fix (same case as Acc.rec) |
| Init/WFComputable.lean:95 | csimp | fix | fixC | T via WellFounded.fix (same case as Acc.rec) |
| Init/Util.lean:179 | implemented_by | withPtrAddr | withPtrAddrUnsafe | T |
| Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean:283 | implemented_by | withPtrEq | withPtrEqUnsafe | U private in Std.Tactic.BVDecide |
| Std/Sat/CNF/Basic.lean:343 | implemented_by | forIn'Impl | forIn'ImplUnsafe | T |
| WFExtrinsicFix.lean:54/129/189 (missed by grep) | implemented_by | WellFounded.extrinsicFix/₂/₃ | opaqueFix/₂/₃ | K: the definition goes through `Classical` (`if h : WellFounded R`); kernel failed to reduce. Compiled and interpreter agree (55). |

Tested expressions per entry are in p1/entries.tsv (below). In total, 78 of the 96 attributes (16 U; Acc.ndrec and Acc.ndrecOn only indirect) plus extrinsicFix have at least one direct test. All are T except: merge and mergeSort (K), Slice.Pos.next (partly K), extrinsicFix (K), and the 16 U. Acc.ndrec and Acc.ndrecOn are only indirect. Nat.repr was tested on 0, 7, 2^32, 2^64 and a 39-digit number.

## 5. Planted-bug control
`engine_bug` is the runtime engine with `rotateLeft` → `rotateLeftAux` (it skips `n % w`):
`python3 lean_diff.py engine --generate "python3 ops.py" --examples 2000 --seed 5 --kernel-sample 100000 --json runs-control/control.json -- python3 impl_rt.py engine_bug runs-control/model.log`
Result: 1,860 cases, 21 disagreements, all rotateLeft, all judged by the kernel (evaluator right). All 3 shrunk cases reduce to **`BitVec.rotateLeft (1#7) 8 = (2#7)`**, input `rotateLeft 7 1 8 2`, in 3-7 steps. The model log flags the same cases. Wall time 43 s.

## 6. Harness files

===== ops.py =====
"""BitVec operation table for the evaluator-vs-kernel sweep (Lean 4.36), with a Python model of each definition in
Init/Data/BitVec/{Basic,BasicAux}.lean and a generator following docs/differential.md.

An input line is `op w a1 .. ak expected`. Arg kinds: 'x'/'y' a BitVec of width w (or m for the second append
operand), 'n' a Nat parameter (shift, index, width, count), 'i' an Int. Result kinds: ('bv', width_fn), 'bool', 'int',
'nat'. python3 ops.py runs the generator (JSON requests on stdin)."""
import json, random, sys

WIDTHS = [0, 1, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 129, 256, 1000]  # 31-33 added: Lean's small-Int boundary


def toInt(x, w): return x if 2 * x < 2 ** w else x - 2 ** w
def ofInt(w, i): return i % 2 ** w                   # Python % with a positive modulus is Int.emod
def ofNat(w, n): return n % 2 ** w
def msb(x, w): return w > 0 and (x >> (w - 1)) & 1 == 1
def neg(x, w): return (2 ** w - x) % 2 ** w
def udiv(x, y): return x // y if y else 0            # Nat: x / 0 = 0
def umod(x, y): return x % y if y else x             # Nat: x % 0 = x
def shl(x, s, w): return (x << s) % 2 ** w
def nsub(a, b): return max(a - b, 0)                 # Nat truncated subtraction


def sdiv(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return udiv(x, y)
    if not a and b: return neg(udiv(x, neg(y, w)), w)
    if a and not b: return neg(udiv(neg(x, w), y), w)
    return udiv(neg(x, w), neg(y, w))


def srem(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return umod(x, y)
    if not a and b: return umod(x, neg(y, w))
    if a and not b: return neg(umod(neg(x, w), y), w)
    return neg(umod(neg(x, w), neg(y, w)), w)


def smod(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return umod(x, y)
    if not a and b:
        u = umod(x, neg(y, w)); return u if u == 0 else (u + y) % 2 ** w
    if a and not b:
        u = umod(neg(x, w), y); return u if u == 0 else ((2 ** w - u) + y) % 2 ** w
    return neg(umod(neg(x, w), neg(y, w)), w)


def smtUDiv(x, y, w): return 2 ** w - 1 if y == 0 else udiv(x, y)


def smtSDiv(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return smtUDiv(x, y, w)
    if not a and b: return neg(smtUDiv(x, neg(y, w), w), w)
    if a and not b: return neg(smtUDiv(neg(x, w), y, w), w)
    return smtUDiv(neg(x, w), neg(y, w), w)


def rotl(x, n, w):
    k = n % w if w else n                            # Nat: n % 0 = n
    return shl(x, k, w) | (x >> nsub(w, k))


def rotr(x, n, w):
    k = n % w if w else n
    return (x >> k) | shl(x, nsub(w, k), w)


def replicate(i, x, w):
    return sum(x << (w * j) for j in range(i))


def getMsbD(x, i, w): return i < w and (x >> (w - 1 - i)) & 1 == 1


BV = lambda f: ('bv', f)
same = lambda w, ns: w
# name, arg kinds, result, model(w, m, vals) ; m is the second width (append) or None
OPS = [
    ('add', 'xy', BV(same), lambda w, m, x, y: (x + y) % 2 ** w),
    ('sub', 'xy', BV(same), lambda w, m, x, y: ((2 ** w - y) + x) % 2 ** w),
    ('mul', 'xy', BV(same), lambda w, m, x, y: x * y % 2 ** w),
    ('neg', 'x', BV(same), lambda w, m, x: neg(x, w)),
    ('abs', 'x', BV(same), lambda w, m, x: neg(x, w) if msb(x, w) else x),
    ('and', 'xy', BV(same), lambda w, m, x, y: x & y),
    ('or', 'xy', BV(same), lambda w, m, x, y: x | y),
    ('xor', 'xy', BV(same), lambda w, m, x, y: x ^ y),
    ('not', 'x', BV(same), lambda w, m, x: (2 ** w - 1) ^ x),
    ('udiv', 'xy', BV(same), lambda w, m, x, y: udiv(x, y)),
    ('umod', 'xy', BV(same), lambda w, m, x, y: umod(x, y)),
    ('sdiv', 'xy', BV(same), lambda w, m, x, y: sdiv(x, y, w)),
    ('srem', 'xy', BV(same), lambda w, m, x, y: srem(x, y, w)),
    ('smod', 'xy', BV(same), lambda w, m, x, y: smod(x, y, w)),
    ('smtUDiv', 'xy', BV(same), lambda w, m, x, y: smtUDiv(x, y, w)),
    ('smtSDiv', 'xy', BV(same), lambda w, m, x, y: smtSDiv(x, y, w)),
    ('shiftLeft', 'xs', BV(same), lambda w, m, x, s: shl(x, s, w)),
    ('ushiftRight', 'xs', BV(same), lambda w, m, x, s: x >> s),
    ('sshiftRight', 'xs', BV(same), lambda w, m, x, s: ofInt(w, toInt(x, w) >> s)),
    ('rotateLeft', 'xs', BV(same), lambda w, m, x, s: rotl(x, s, w)),
    ('rotateRight', 'xs', BV(same), lambda w, m, x, s: rotr(x, s, w)),
    ('signExtend', 'vx', BV(lambda w, ns: ns[0]), lambda w, m, v, x: ofInt(v, toInt(x, w))),
    ('zeroExtend', 'vx', BV(lambda w, ns: ns[0]), lambda w, m, v, x: x if w <= v else x % 2 ** v),
    ("extractLsb'", 'slx', BV(lambda w, ns: ns[1]), lambda w, m, s, l, x: (x >> s) % 2 ** l),
    ('append', 'xy', BV(lambda w, ns: None), lambda w, m, x, y: (x << m) | y),     # y has width m
    ('replicate', 'rx', BV(lambda w, ns: None), lambda w, m, i, x: replicate(i, x, w)),
    ('toInt', 'x', 'int', lambda w, m, x: toInt(x, w)),
    ('ofInt', 'i', BV(same), lambda w, m, i: ofInt(w, i)),
    ('toNat', 'x', 'nat', lambda w, m, x: x),
    ('ofNat', 'N', BV(same), lambda w, m, n: ofNat(w, n)),
    ('msb', 'x', 'bool', lambda w, m, x: msb(x, w)),
    ('getLsbD', 'xs', 'bool', lambda w, m, x, i: (x >> i) & 1 == 1),
    ('getMsbD', 'xs', 'bool', lambda w, m, x, i: getMsbD(x, i, w)),
    ('slt', 'xy', 'bool', lambda w, m, x, y: toInt(x, w) < toInt(y, w)),
    ('sle', 'xy', 'bool', lambda w, m, x, y: toInt(x, w) <= toInt(y, w)),
    ('ult', 'xy', 'bool', lambda w, m, x, y: x < y),
    ('ule', 'xy', 'bool', lambda w, m, x, y: x <= y),
]
TABLE = {o[0]: o for o in OPS}
LEAN = {'add': 'BitVec.add', 'sub': 'BitVec.sub', 'mul': 'BitVec.mul', 'neg': 'BitVec.neg', 'abs': 'BitVec.abs',
        'and': 'BitVec.and', 'or': 'BitVec.or', 'xor': 'BitVec.xor', 'not': 'BitVec.not',
        'zeroExtend': 'BitVec.zeroExtend', "extractLsb'": "BitVec.extractLsb'"}


def parse(inp):
    """'op w [m] args... expected' -> (op, w, m, vals, expected)."""
    op, *xs = inp.split()
    w = int(xs[0]); k = 1; m = None
    if op == 'append':
        m = int(xs[1]); k = 2
    kinds = TABLE[op][1]
    vals = [int(v) for v in xs[k:k + len(kinds)]]
    exp = xs[k + len(kinds)]
    return op, w, m, vals, exp


def res_width(op, w, m, vals):
    if op == 'append': return w + m
    if op == 'replicate': return w * vals[0]
    kind = TABLE[op][2]
    return kind[1](w, vals) if isinstance(kind, tuple) else None


def model(op, w, m, vals):
    return TABLE[op][3](w, m, *vals)


def show(op, v):
    return str(v).lower() if isinstance(v, bool) else str(v)


def truth(inp):
    op, w, m, vals, exp = parse(inp)
    r, kind = model(op, w, m, vals), TABLE[op][2]
    if isinstance(kind, tuple):
        return r == int(exp) % 2 ** res_width(op, w, m, vals)
    return show(op, r) == exp


def bvlit(v, w):
    return f'({v}#{w})'


def prop(inp):
    op, w, m, vals, exp = parse(inp)
    kinds, kind = TABLE[op][1], TABLE[op][2]
    fn = LEAN.get(op, f'BitVec.{op}')
    args = []
    for k, v in zip(kinds, vals):
        if k == 'x': args.append(bvlit(v, w))
        elif k == 'y': args.append(bvlit(v, m if op == 'append' else w))
        elif k == 'i': args.append(f'({v} : Int)')
        else: args.append(str(v))
    if op == 'ofInt': args = [str(w)] + args
    if op == 'ofNat': args = [str(w)] + args
    call = f'{fn} ' + ' '.join(args)
    if isinstance(kind, tuple):
        rw = {'append': f'({w}+{m})', 'replicate': f'({w}*{vals[0]})'}.get(op, str(res_width(op, w, m, vals)))
        return f'{call} = ({exp}#{rw})'
    if kind == 'int': return f'{call} = ({exp} : Int)'
    if kind == 'nat': return f'{call} = {exp}'
    return f'{call} = {exp}'


# ---- generator -------------------------------------------------------------------------------------------------------
def gen():
    for line in sys.stdin:
        r = json.loads(line)
        rnd, drawn = random.Random(r['seed']), []

        def draw(n):
            k = len(drawn)
            v = min(r['choices'][k], n - 1) if k < len(r['choices']) else (
                rnd.randrange(n) if r['seed'] is not None else 0)
            drawn.append(v)
            return v

        def width():
            return WIDTHS[draw(len(WIDTHS))]

        def value(w):
            """Edge values first: 0, 1, all ones, intMin, intMax, 2^k, 2^k - 1, 2^k + 1, then random."""
            if w == 0: return 0
            M = 2 ** w
            c = draw(9)
            if c == 0: return 0
            if c == 1: return 1 % M
            if c == 2: return M - 1
            if c == 3: return 2 ** (w - 1)
            if c == 4: return 2 ** (w - 1) - 1
            if c in (5, 6, 7):
                k = draw(w)
                return (2 ** k + (0, -1, 1)[c - 5]) % M
            return sum(draw(2 ** 31) << (31 * j) for j in range((w + 30) // 31)) % M

        def amount(w):
            """Shift / index amounts at, below and above the width."""
            c = draw(9)
            return [0, 1, max(w - 1, 0), w, w + 1, 2 * w, w + 64, draw(3 * w + 3), draw(4097)][c]

        def integer(w):
            c = draw(6)
            v = value(w) if w else 0
            M = 2 ** w
            return [v, -v, v - M, v + M, -v - M, v * (M + 1) - 3][c]

        op = OPS[draw(len(OPS))]
        name, kinds = op[0], op[1]
        w = width()
        m = width() if name == 'append' else None
        vals = []
        for k in kinds:
            if k == 'x': vals.append(value(w))
            elif k == 'y': vals.append(value(m if name == 'append' else w))
            elif k == 's': vals.append(amount(w))
            elif k == 'v': vals.append(width())
            elif k == 'l': vals.append(width())
            elif k == 'r': vals.append(draw(4) if w <= 256 else draw(3))
            elif k == 'i': vals.append(integer(w))
            elif k == 'N': vals.append(integer(w + draw(3) * 64))
        if name == 'ofNat': vals = [abs(vals[0])]
        out = model(name, w, m, vals)
        rw = res_width(name, w, m, vals)
        if draw(8) == 7:                                                  # about 1 in 8 made false
            d = draw(3) + 1
            if isinstance(out, bool): out = not out
            elif rw is not None: out = (out + d) % 2 ** rw
            else: out = out + d
        inp = ' '.join([name, str(w)] + ([str(m)] if m is not None else []) + [str(v) for v in vals] + [show(name, out)])
        print(json.dumps({'id': r['id'], 'prop': prop(inp), 'input': inp, 'choices': drawn}), flush=True)


if __name__ == '__main__':
    gen()

===== engine/Main.lean =====
/-! Compiled engine: reads `name<TAB>op w [m] args... expected` lines, computes the op on runtime values and prints
`name <decide (result = expected)> <result>`. Widths are runtime values too. -/
def chk {w : Nat} (r : BitVec w) (e : String) : String :=
  s!"{decide (r = BitVec.ofNat w e.toNat!)} {r.toNat}"
def chkB (r : Bool) (e : String) : String := s!"{decide (r = (e == "true"))} {r}"

def run (op : String) (a : Array String) : Option String :=
  let n (i : Nat) : Nat := (a[i]?.bind String.toNat?).getD 0
  let w := n 0
  let x : BitVec w := .ofNat w (n 1)
  let y : BitVec w := .ofNat w (n 2)
  let e2 := a[a.size - 1]!
  match op with
  | "add" => chk (x + y) e2 | "sub" => chk (x - y) e2 | "mul" => chk (x * y) e2
  | "neg" => chk (-x) e2 | "abs" => chk x.abs e2
  | "and" => chk (x &&& y) e2 | "or" => chk (x ||| y) e2 | "xor" => chk (x ^^^ y) e2 | "not" => chk (~~~x) e2
  | "udiv" => chk (x.udiv y) e2 | "umod" => chk (x.umod y) e2 | "sdiv" => chk (x.sdiv y) e2
  | "srem" => chk (x.srem y) e2 | "smod" => chk (x.smod y) e2
  | "smtUDiv" => chk (x.smtUDiv y) e2 | "smtSDiv" => chk (x.smtSDiv y) e2
  | "shiftLeft" => chk (x.shiftLeft (n 2)) e2 | "ushiftRight" => chk (x.ushiftRight (n 2)) e2
  | "sshiftRight" => chk (x.sshiftRight (n 2)) e2
  | "rotateLeft" => chk (x.rotateLeft (n 2)) e2 | "rotateRight" => chk (x.rotateRight (n 2)) e2
  | "signExtend" => chk ((BitVec.ofNat w (n 2)).signExtend (n 1)) e2
  | "zeroExtend" => chk ((BitVec.ofNat w (n 2)).zeroExtend (n 1)) e2
  | "extractLsb'" => chk ((BitVec.ofNat w (n 3)).extractLsb' (n 1) (n 2)) e2
  | "append" => chk (BitVec.append (BitVec.ofNat w (n 2)) (BitVec.ofNat (n 1) (n 3))) e2
  | "replicate" => chk ((BitVec.ofNat w (n 2)).replicate (n 1)) e2
  | "toInt" => let r := x.toInt; some s!"{decide (r = e2.toInt!)} {r}"
  | "ofInt" => chk (BitVec.ofInt w a[1]!.toInt!) e2
  | "toNat" => let r := x.toNat; some s!"{decide (r = e2.toNat!)} {r}"
  | "ofNat" => chk (BitVec.ofNat w (n 1)) e2
  | "msb" => chkB x.msb e2 | "getLsbD" => chkB (x.getLsbD (n 2)) e2 | "getMsbD" => chkB (x.getMsbD (n 2)) e2
  | "slt" => chkB (x.slt y) e2 | "sle" => chkB (x.sle y) e2 | "ult" => chkB (x.ult y) e2 | "ule" => chkB (x.ule y) e2
  | _ => none

partial def loop (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let l : String := String.ofList (l.toList.filter (· != '\n'))
  if !l.isEmpty then
    match l.splitOn "\t" with
    | [name, inp] =>
      match inp.splitOn " " with
      | op :: rest => match run op rest.toArray with
        | some r => o.putStrLn s!"{name} {r}"
        | none => throw (IO.userError s!"unknown op {op}")
      | _ => throw (IO.userError "bad line")
    | _ => throw (IO.userError "bad line")
  loop h o

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)

===== impl_rt.py =====
"""Engine: compiled code reading inputs at run time. Also checks the Python model case by case: appends
`name op model=X compiled=Y` to RUNS/model.log, and fails if the model's truth and the engine's answer differ.
impl_rt.py ENGINE_PROJECT MODEL_LOG"""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ops
proj, log = sys.argv[1], sys.argv[2]
lines = sys.stdin.read()
out = subprocess.run([os.path.join(proj, '.lake/build/bin/engine')], input=lines, capture_output=True, text=True, check=True).stdout
inputs = dict(l.split('\t') for l in lines.splitlines() if l)
with open(log, 'a') as f:
    for l in out.splitlines():
        name, ans, val = l.split()
        op, w, m, vals, exp = ops.parse(inputs[name])
        mv = ops.model(op, w, m, vals)
        f.write(f'{name} {op} model={ops.show(op, mv)} compiled={val}\n')
        print(name, ans)

===== impl_lit.py =====
"""Engine: every case compiled natively as a closed term with its literals, so the compiler may fold it.
impl_lit.py PROJECT (reads lean_diff's name<TAB>input lines; the prop is rebuilt from the input by ops.prop)"""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ops
proj = sys.argv[1]
rows = [(n, ops.prop(i)) for n, i in (l.split('\t') for l in sys.stdin.read().splitlines() if l)]
src = [f'def c{i} : Bool := decide ({p})' for i, (_, p) in enumerate(rows)]
chunks = [list(enumerate(rows))[k:k + 100] for k in range(0, len(rows), 100)]
for j, ch in enumerate(chunks):
    src += [f'def p{j} : IO Unit := do'] + [f'  IO.println s!"{n} {{c{i}}}"' for i, (n, _) in ch]
src += ['def main : IO Unit := do'] + [f'  p{j}' for j in range(len(chunks))] + (['  pure ()'] if not chunks else [])
open(os.path.join(proj, 'Main.lean'), 'w').write('\n'.join(src) + '\n')
b = subprocess.run(['lake', 'build', 'engine'], cwd=proj, capture_output=True, text=True)
if b.returncode:
    sys.exit(b.stdout[-2000:])
sys.stdout.write(subprocess.run([os.path.join(proj, '.lake/build/bin/engine')], capture_output=True, text=True, check=True).stdout)

===== kernels.py =====
"""Cross-kernel check: rebuild the Part 2 cases from the seeds, state each as `decide P = b := by decide +kernel` with b
the model's answer (which every engine agreed on), add the Part 1 cases the kernel accepted, and write a Lake project for
`lake check --paranoid` (six kernels).  kernels.py OUT_DIR N SEED [SEED...]"""
import io, json, os, sys, contextlib
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ops
out, n, seeds = sys.argv[1], int(sys.argv[2]), [int(s) for s in sys.argv[3:]]
seen, thms = set(), []
for seed in seeds:
    reqs = ''.join(json.dumps(dict(id=k, seed=seed * 1_000_003 + k, choices=[])) + '\n' for k in range(n))
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        sys.stdin = io.StringIO(reqs)
        ops.gen()
    for line in buf.getvalue().splitlines():
        c = json.loads(line)
        if c['prop'] in seen:
            continue
        seen.add(c['prop'])
        thms.append(f'theorem k{len(thms)} : decide ({c["prop"]}) = {str(ops.truth(c["input"])).lower()} := by decide +kernel')
os.makedirs(os.path.join(out, 'Sweep'), exist_ok=True)
mods = [thms[i:i + 2000] for i in range(0, len(thms), 2000)]
for i, m in enumerate(mods):
    open(os.path.join(out, 'Sweep', f'M{i}.lean'), 'w').write('\n'.join(m) + '\n')
# Part 1: the cases the kernel accepted in runs/p1.json, with the answer every engine gave
p1 = json.load(open(os.path.join(here, 'runs/p1.json')))
ok = {s['name']: s['value'] for s in p1['sampled'] if s['kernel'] == 'accepted'}
cases = [json.loads(l) for l in open(os.path.join(here, 'p1/cases.jsonl'))]
p1thms = [f'theorem p1_{c["name"]} : decide ({c["prop"]}) = {str(ok[c["name"]]).lower()} := by decide +kernel'
          for c in cases if c['name'] in ok]
hdr = open(os.path.join(here, 'p1/header.lean')).read().replace('@[noinline] def bb', '@[noinline] def bb')
open(os.path.join(out, 'Sweep', 'P1.lean'), 'w').write(hdr + '\n'.join(p1thms) + '\n')
open(os.path.join(out, 'Sweep.lean'), 'w').write(''.join(f'import Sweep.M{i}\n' for i in range(len(mods))) + 'import Sweep.P1\n')
open(os.path.join(out, 'lakefile.toml'), 'w').write('name = "sweep"\ndefaultTargets = ["Sweep"]\n[[lean_lib]]\nname = "Sweep"\n')
open(os.path.join(out, 'lean-toolchain'), 'w').write('leanprover/lean4:v4.36.0\n')
print(len(thms), 'Part 2 theorems in', len(mods), 'modules;', len(p1thms), 'Part 1 theorems')

===== kchk.sh =====
#!/bin/bash
# kchk.sh DIR LOG: lake build + lake check --paranoid (six kernels), timed.
export PATH=$HOME/.elan/bin:$PATH
cd "$1" && t0=$(date +%s) && lake build > /dev/null 2>&1 && lake check --paranoid > "$2" 2>&1; echo "exit $? after $(( $(date +%s) - t0 )) s" >> "$2"

===== run_all.sh =====
#!/bin/bash
# Part 2 runs. N cases per seed; seeds 1-4. Runtime engine with kernel on every case, then literal engine.
set -u
export PATH=$HOME/.elan/bin:$PATH
N=${N:-2100}
SEEDS=${SEEDS:-$(seq 1 12)}
cd "$(dirname "$0")"
rm -f runs/model.log
for s in $SEEDS; do
  t0=$(date +%s); python3 lean_diff.py engine --generate "python3 ops.py" --examples $N --seed $s --kernel-sample 100000 --json runs/rt-s$s.json -- python3 impl_rt.py engine runs/model.log | tail -2
  echo "rt seed $s wall $(( $(date +%s) - t0 )) s"
done
for s in $SEEDS; do
  t0=$(date +%s); python3 lean_diff.py engine --generate "python3 ops.py" --examples $N --seed $s --kernel-sample 0 --json runs/lit-s$s.json -- python3 impl_lit.py litproj | tail -2
  echo "lit seed $s wall $(( $(date +%s) - t0 )) s"
done

===== ledger.py =====
"""Findings ledger. ledger.py RUNS_DIR > FINDINGS.md  (RUNS_DIR: lean_diff --json reports, model.log, kernels*.log)
As in the scalar sweep, plus: a kernel 'failed to reduce' verdict is listed as untestable, not as kernel-vs-all."""
import glob, json, os, re, sys
d = sys.argv[1]
rows, findings, untestable = [], [], []
for path in sorted(glob.glob(os.path.join(d, '*.json'))):
    r = json.load(open(path))
    run = os.path.basename(path)[:-5]
    rows.append((run, r['cases'], r['false'], len(r['disagreements']), len(r['sampled']),
                 sum(s['kernel'] != 'accepted' for s in r['sampled'])))
    for x in r['disagreements']:
        findings.append((run, x['name'], 'compiled-or-interpreter', f"impl {x['impl']}, eval {x['eval']}, kernel {x['kernel']} ({x['right']} right)",
                         x.get('shrunk', {}).get('prop', '')))
    for s in r['sampled']:
        if 'failed to reduce' in s['kernel']:
            untestable.append((run, s['name']))
        elif s['kernel'] != 'accepted':
            findings.append((run, s['name'], 'kernel-vs-all', f"both said {s['value']}, kernel {s['kernel']}", ''))
model = os.path.join(d, 'model.log')
if os.path.exists(model):
    n = 0
    for line in open(model):
        n += 1
        name, op, m, c = line.split()
        if m.split('=')[1] != c.split('=')[1]:
            findings.append(('model.log', name, 'model', f'{op}: {m} {c}', ''))
    rows.append(('model.log', n, '-', '-', '-', '-'))
for path in sorted(glob.glob(os.path.join(d, 'kernels*.log'))):
    text = open(path).read()
    for checker, verdict in re.findall(r'^(.*?) kernel (accepts|rejected) the solution', text, re.M):
        if verdict != 'accepts':
            why = re.findall(r'^%s: (?:invalid|rejected): (.*)$' % re.escape(checker), text, re.M)
            findings.append((os.path.basename(path), '-', 'cross-kernel', f'{checker} rejects' + (f': {why[0]}' if why else ''), ''))
    acc = re.findall(r'^(.*?) kernel accepts the solution', text, re.M)
    rows.append((os.path.basename(path), '-', '-', '-', '-', f"{len(acc)} kernels accept: {', '.join(acc)}"))
print('# Evaluator-vs-kernel sweep B (replaced implementations; BitVec): findings\n')
print('| Run | Cases | False | Disagreements | Kernel-judged | Kernel rejections |')
print('|---|---|---|---|---|---|')
for r in rows:
    print('| ' + ' | '.join(map(str, r)) + ' |')
print(f'\n## Findings ({len(findings)})\n')
print('None.' if not findings else '\n'.join(f'- **{f[2]}** {f[0]} `{f[1]}`: {f[3]}' + (f'; smallest: `{f[4]}`' if f[4] else '') for f in findings))
if untestable:
    print(f'\n## Kernel could not reduce ({len(untestable)} cases; untestable, not findings)\n')
    print(', '.join(f'{r}:`{n}`' for r, n in untestable))

===== inventory.py =====
"""Part 1 inventory: every line the brief's grep finds, with the kernel-side definition and the replacement.
inventory.py SRC_ROOT > inventory.tsv  (columns: file:line, attr, kernel reduces, runs instead)"""
import re, subprocess, sys
root = sys.argv[1]
g = subprocess.run(['grep', '-rn', r'@\[implemented_by\|@\[csimp\]', 'Init', 'Std'], cwd=root, capture_output=True, text=True).stdout
for line in g.splitlines():
    f, n, text = line.split(':', 2)
    src = open(f'{root}/{f}').read().splitlines()
    n = int(n)
    nxt = ' '.join(src[n - 1:n + 3])
    if re.match(r'\s*(--|/-|[^@]*`@\[)', text) or text.strip().startswith(('-', '`')) or ('@[' not in text.split('--')[0].split('`')[0]):
        print(f'{f}:{n}\tcomment\t-\t-'); continue
    m = re.search(r'implemented_by\s+([\w.\'?₂₃!]+)', text)
    if m:
        d = re.search(r'(?:def|opaque|theorem|abbrev)\s+([\w.\'?«»₂₃!]+)', nxt)
        print(f'{f}:{n}\timplemented_by\t{d.group(1) if d else "?"}\t{m.group(1)}'); continue
    c = re.search(r'theorem\s+[\w.\'?₂₃!]+\s*:\s*(?:Eq\s+)?@?([\w.\'?«»₂₃!]+)\s*=?\s*@?([\w.\'?«»₂₃!]+)', nxt.replace('\n', ' '))
    print(f'{f}:{n}\tcsimp\t{c.group(1) if c else "?"}\t{c.group(2) if c else "?"}')

===== p1/header.lean =====
import Std.Sat.CNF.Basic
/-- Black box: the compiler does not inline it, so its argument is a run-time value; the kernel unfolds it. -/
@[noinline] def bb {α : Type u} (a : α) : α := a

===== p1/p1.py =====
"""Part 1: entries.tsv (entry<TAB>expr) -> values by the interpreter -> cases.jsonl (a true and a negated case each).
Expressions that do not elaborate or evaluate are listed in untestable.txt with Lean's message."""
import json, os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
proj = sys.argv[1]
header = open(os.path.join(here, 'header.lean')).read()
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(here, 'entries.tsv')) if l.strip()]
hl = header.count('\n')
src = header + ''.join(f'#eval IO.println s!"@@{i} {{repr ({e})}}"\n' for i, (_, e) in enumerate(rows))
open(os.path.join(here, 'Values.lean'), 'w').write(src)
p = subprocess.run(['lake', 'env', 'lean', '--json', os.path.join(here, 'Values.lean')], cwd=proj, capture_output=True, text=True)
vals, errs = {}, {}
for line in p.stdout.splitlines():
    m = json.loads(line)
    i = m['pos']['line'] - hl - 1
    if m['severity'] == 'error':
        errs.setdefault(i, m['data'].strip().splitlines()[0][:160])
    for d in m['data'].splitlines():
        if d.startswith('@@'):
            k, v = d[2:].split(' ', 1)
            vals[int(k)] = v
with open(os.path.join(here, 'cases.jsonl'), 'w') as f, open(os.path.join(here, 'untestable.txt'), 'w') as u:
    for i, (entry, e) in enumerate(rows):
        if i in errs or i not in vals:
            u.write(f'{entry}\t{e}\t{errs.get(i, "no value")}\n')
            continue
        v = vals[i].replace('\n', ' ')
        f.write(json.dumps(dict(name=f't{i}', prop=f'({e}) = ({v})', input=f'{i} {entry}')) + '\n')
        f.write(json.dumps(dict(name=f'f{i}', prop=f'¬(({e}) = ({v}))', input=f'{i} {entry}')) + '\n')
print(len(vals), 'values,', len(errs), 'errors')

===== p1/impl_lit1.py =====
"""Engine: Part 1 cases compiled natively (header + one Bool def per case), run as an executable.
impl_lit1.py PROJECT CASES.jsonl"""
import json, os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
proj, cases = sys.argv[1], {c['name']: c['prop'] for c in map(json.loads, open(sys.argv[2]))}
rows = [(n, cases[n]) for n in (l.split('\t')[0] for l in sys.stdin.read().splitlines() if l)]
src = [open(os.path.join(here, 'header.lean')).read()] + [f'def c{i} : Bool := decide ({p})' for i, (_, p) in enumerate(rows)]
chunks = [list(enumerate(rows))[k:k + 50] for k in range(0, len(rows), 50)]
for j, ch in enumerate(chunks):
    src += [f'def p{j} : IO Unit := do'] + [f'  IO.println s!"{n} {{c{i}}}"' for i, (n, _) in ch]
src += ['def main : IO Unit := do'] + [f'  p{j}' for j in range(len(chunks))] + (['  pure ()'] if not chunks else [])
open(os.path.join(proj, 'Main.lean'), 'w').write('\n'.join(src) + '\n')
b = subprocess.run(['lake', 'build', 'engine'], cwd=proj, capture_output=True, text=True)
if b.returncode:
    sys.exit(b.stdout[-3000:])
sys.stdout.write(subprocess.run([os.path.join(proj, '.lake/build/bin/engine')], capture_output=True, text=True, check=True).stdout)

===== p1/entries.tsv =====
Nat.repr	Nat.repr (bb 0)
Nat.repr	Nat.repr (bb 7)
Nat.repr	Nat.repr (bb 1234567890)
Nat.repr	Nat.repr (bb 18446744073709551616)
Nat.repr	toString (bb 4294967296)
Nat.repr	Nat.repr (bb 100000000000000000000000000000000000001)
Thunk.fn	(Thunk.mk (fun _ => bb 41 + 1)).get
Thunk.fn	(Thunk.pure (bb [1, 2])).get
Bool.and	(bb true) && (bb false)
Bool.and	(bb true) && (bb true)
Bool.or	(bb false) || (bb false)
Bool.or	(bb false) || (bb true)
Bool.not	!(bb false)
Nat.rec	(Nat.rec (motive := fun _ => Nat) 1 (fun _ acc => acc * 2) (bb 10) : Nat)
Nat.rec	(Nat.rec (motive := fun _ => List Nat) [] (fun n acc => n :: acc) (bb 5) : List Nat)
Nat.repeat	Nat.repeat (fun x => x * 3 + 1) (bb 6) (bb 0)
Nat.repeat	Nat.repeat (fun x => x + 1) (bb 0) (bb 9)
Nat.fold	Nat.fold (bb 10) (fun i _ acc => acc + i * i) 0
Nat.fold	Nat.fold (bb 0) (fun i _ acc => acc + i) 5
Nat.fold	Nat.fold (bb 5) (fun i _ acc => i :: acc) []
Nat.any	Nat.any (bb 20) (fun i _ => i * i == 169)
Nat.any	Nat.any (bb 13) (fun i _ => i * i == 169)
Nat.all	Nat.all (bb 20) (fun i _ => i < 20)
Nat.all	Nat.all (bb 21) (fun i _ => i < 20)
Fin.foldl	Fin.foldl (bb 6) (fun acc (i : Fin 6) => acc * 10 + i.val) 0
Fin.foldl	Fin.foldl (bb 0) (fun acc (i : Fin 0) => acc + i.val) 3
Nat.decidableBallLT	decide (∀ i, i < (bb 30) → i * i ≠ 50)
Nat.decidableBallLT	decide (∀ i, i < (bb 30) → i * i ≠ 49)
Nat.decidableBallLT	decide (∀ i, i < (bb 0) → False)
Nat.decidableExistsLT	decide (∃ i, i < (bb 30) ∧ i * i = 49)
Nat.decidableExistsLT	decide (∃ i, i < (bb 30) ∧ i * i = 50)
Nat.decidableExistsLT'	decide (∃ i, ∃ _ : i < (bb 30), i * i = 49)
Nat.decidableExistsLT'	decide (∃ i, ∃ _ : i < (bb 7), i * i = 49)
Nat.decidableForallFin	decide (∀ i : Fin 12, i.val ≠ 11)
Nat.decidableExistsLE	decide (∃ i, i ≤ (bb 7) ∧ i * i = 49)
Nat.decidableBallLE	decide (∀ i, i ≤ (bb 6) → i * i ≠ 49)
Lean.RArray.get	(Lean.RArray.branch 2 (.branch 1 (.leaf 10) (.leaf 11)) (.branch 3 (.leaf 12) (.leaf 13))).get (bb 0)
Lean.RArray.get	(Lean.RArray.branch 2 (.branch 1 (.leaf 10) (.leaf 11)) (.branch 3 (.leaf 12) (.leaf 13))).get (bb 2)
Lean.RArray.get	(Lean.RArray.branch 2 (.branch 1 (.leaf 10) (.leaf 11)) (.branch 3 (.leaf 12) (.leaf 13))).get (bb 9)
BitVec.flattenList	(BitVec.flattenList (bb [5#4, 3#4, 15#4])).toNat
BitVec.flattenList	(BitVec.flattenList (bb ([] : List (BitVec 8)))).toNat
BitVec.flattenList	(BitVec.flattenList (bb [1#1, 0#1, 1#1, 1#1, 0#1])).toNat
BitVec.flattenList	(BitVec.flattenList (bb [0xdeadbeef#32, 0x12345678#32, 0xffffffff#32, 1#32, 0#32])).toNat
BitVec.flattenList	(BitVec.flattenList (bb [7#0, 9#0])).toNat
BitVec.flattenList	(BitVec.flattenList (bb ((List.range 9).map (fun i => BitVec.ofNat 7 (i * 37))))).toNat
List.merge	List.merge (bb [1, 3, 5, 7]) (bb [2, 3, 6]) (fun a b => decide (a ≤ b))
List.merge	List.merge (bb ([] : List Nat)) (bb [2, 3]) (fun a b => decide (a ≤ b))
List.mergeSort	List.mergeSort (bb [5, 1, 4, 1, 5, 9, 2, 6, 5, 3]) (fun a b => decide (a ≤ b))
List.mergeSort	List.mergeSort (bb [(2, 0), (1, 1), (2, 2), (1, 3)]) (fun a b => decide (a.1 ≤ b.1))
List.mergeSort	List.mergeSort (bb ([] : List Nat)) (fun a b => decide (a ≤ b))
List.flatMapM	(List.flatMapM (m := Id) (fun x => pure [x, x * 10]) (bb [1, 2, 3])).run
List.splitOnP	List.splitOnP (· == 0) (bb [1, 0, 2, 3, 0, 0, 4])
List.splitOnP	List.splitOnP (· == 0) (bb ([] : List Nat))
List.set	List.set (bb [1, 2, 3]) 1 9
List.set	List.set (bb [1, 2, 3]) 5 9
List.filterMap	List.filterMap (fun x => if x % 2 == 0 then some (x / 2) else none) (bb [1, 2, 3, 4, 6])
List.foldr	List.foldr (fun x acc => x - acc) 0 (bb [10, 4, 3, 1])
List.flatMap	(bb [1, 2, 3]).flatMap (fun x => List.replicate x x)
List.flatten	List.flatten (bb [[1], [], [2, 3]])
List.take	List.take 2 (bb [1, 2, 3])
List.take	List.take 9 (bb [1, 2, 3])
List.takeWhile	List.takeWhile (· < 3) (bb [1, 2, 3, 1])
List.dropLast	List.dropLast (bb [1, 2, 3])
List.dropLast	List.dropLast (bb ([] : List Nat))
List.findRev?	List.findRev? (· > 1) (bb [1, 2, 3, 0])
List.findSomeRev?	List.findSomeRev? (fun x => if x > 1 then some (x * 2) else none) (bb [1, 2, 3, 0])
List.replace	List.replace (bb [1, 2, 1, 2]) 2 7
List.modify	List.modify (bb [1, 2, 3]) 1 (· * 5)
List.modify	List.modify (bb [1, 2, 3]) 7 (· * 5)
List.insertIdx	List.insertIdx (bb [1, 2, 3]) 1 9
List.insertIdx	List.insertIdx (bb [1, 2, 3]) 3 9
List.insertIdx	List.insertIdx (bb [1, 2, 3]) 4 9
List.erase	List.erase (bb [1, 2, 3, 2]) 2
List.eraseP	List.eraseP (· > 1) (bb [1, 2, 3, 2])
List.eraseIdx	List.eraseIdx (bb [1, 2, 3]) 1
List.eraseIdx	List.eraseIdx (bb [1, 2, 3]) 3
List.zipWith	List.zipWith (· + ·) (bb [1, 2, 3]) (bb [10, 20])
List.zipIdx	List.zipIdx (bb ['a', 'b', 'c']) 5
List.intercalate	List.intercalate (bb [0]) (bb [[1, 2], [], [3]])
List.append	(bb [1, 2]) ++ (bb [3])
List.length	List.length (bb [1, 2, 3, 4])
List.map	List.map (· * 2) (bb [1, 2, 3])
List.filter	List.filter (· % 2 == 1) (bb [1, 2, 3, 5])
List.replicate	List.replicate (bb 3) 'x'
List.leftpad	List.leftpad (bb 5) 0 [1, 2]
List.leftpad	List.leftpad (bb 1) 0 [1, 2]
List.unzip	List.unzip (bb [(1, 'a'), (2, 'b')])
List.range'	List.range' (bb 3) (bb 4) 2
List.range'	List.range' (bb 3) (bb 0) 2
List.intersperse	List.intersperse 0 (bb [1, 2, 3])
List.pmap	List.pmap (fun x (_ : x < 10) => x + 1) (bb [1, 2, 3]) (by decide)
List.attachWith	((bb [1, 2, 3]).attachWith (· < 10) (by decide)).map (·.val + 1)
List.mapMonoM	(List.mapMonoM (m := Id) (bb [1, 2, 3]) (fun x => pure (x * x))).run
List.mapMonoM	(List.mapMonoM (m := Id) (bb [1, 2, 3]) (fun x => pure x)).run
Array.mapMonoM	(Array.mapMonoM (m := Id) (bb #[1, 2, 3]) (fun x => pure (x + 1))).run
Array.mapMonoM	(Array.mapMonoM (m := Id) (bb #[1, 2, 3]) (fun x => pure x)).run
Array.modifyM	(Array.modifyM (m := Id) (bb #[1, 2, 3]) 1 (fun x => pure (x * 7))).run
Array.modifyM	(Array.modifyM (m := Id) (bb #[1, 2, 3]) 5 (fun x => pure (x * 7))).run
Array.forIn'	(Id.run do let mut s := 0; for x in bb #[1, 2, 3, 4] do { if x == 3 then break; s := s + x }; return s)
Array.forIn'	(Id.run do let mut s := 0; for h : i in [0:(bb #[5, 6, 7]).size] do { s := s * 10 + i }; return s)
Array.foldlM	Array.foldl (fun acc x => acc * 10 + x) 0 (bb #[1, 2, 3])
Array.foldlM	Array.foldl (fun acc x => acc * 10 + x) 0 (bb #[1, 2, 3, 4, 5]) 1 4
Array.foldlM	Array.foldl (fun acc x => acc * 10 + x) 0 (bb #[1, 2, 3]) 2 9
Array.foldrM	Array.foldr (fun x acc => acc * 10 + x) 0 (bb #[1, 2, 3])
Array.foldrM	Array.foldr (fun x acc => acc * 10 + x) 0 (bb #[1, 2, 3, 4, 5]) 4 1
Array.mapM	Array.map (· * 3) (bb #[1, 2, 3])
Array.mapM	(Array.mapM (m := Option) (fun x => if x > 0 then some x else none) (bb #[1, 0])).isSome
Array.mapFinIdxM	Array.mapFinIdx (bb #[10, 20, 30]) (fun i x _ => i + x)
Array.mapFinIdxM	Array.mapIdx (fun i x => i * x) (bb #[10, 20, 30])
Array.anyM	Array.any (bb #[1, 2, 3]) (· == 2)
Array.anyM	Array.all (bb #[1, 2, 3]) (· < 3)
Array.anyM	Array.any (bb #[1, 2, 3, 2]) (· == 2) 2 3
Array.anyM	Array.contains (bb #[1, 2, 3]) 4
Array.attachWith	((bb #[1, 2, 3]).attachWith (· < 10) (by decide)).map (·.val + 1)
Array.pmap	Array.pmap (fun x (_ : x < 10) => x + 1) (bb #[1, 2, 3]) (by decide)
Vector.attachWith	(((bb #v[1, 2, 3]).attachWith (· < 10) (by decide)).map (·.val + 1)).toArray
Vector.pmap	(Vector.pmap (fun x (_ : x < 10) => x + 1) (bb #v[1, 2, 3]) (by decide)).toArray
Option.attachWith	((bb (some 4)).attachWith (· < 10) (by decide)).map (·.val + 1)
Array.instDecidableEq	decide ((bb #[1, 2, 3]) = #[1, 2, 3])
Array.instDecidableEq	decide ((bb #[1, 2, 3]) = #[1, 2, 4])
Array.instDecidableEq	decide ((bb #[1, 2]) = #[1, 2, 3])
Array.instDecidableEqEmp	decide ((bb (#[] : Array Nat)) = #[])
Array.instDecidableEmpEq	decide ((#[] : Array Nat) = bb #[1])
ByteArray.append	((bb (ByteArray.mk #[1, 2])) ++ (bb (ByteArray.mk #[3]))).data
ByteArray.append	((bb (ByteArray.mk #[])) ++ (bb (ByteArray.mk #[255]))).data
ByteArray.forIn	(Id.run do let mut s : Nat := 0; for b in bb (ByteArray.mk #[1, 2, 3, 200]) do { if b == 3 then break; s := s + b.toNat }; return s)
ByteArray.foldlM	(bb (ByteArray.mk #[1, 2, 3])).foldl (fun acc b => acc * 10 + b.toNat) 0
ByteArray.foldlM	(bb (ByteArray.mk #[1, 2, 3, 4])).foldl (fun acc b => acc * 10 + b.toNat) 0 1 3
String.toList	(bb "héllo").toList
String.toList	(bb "").toList
String.toList	(bb "a€😀").toList
String.utf8EncodeChar	String.utf8EncodeChar (bb 'a')
String.utf8EncodeChar	String.utf8EncodeChar (bb 'é')
String.utf8EncodeChar	String.utf8EncodeChar (bb '€')
String.utf8EncodeChar	String.utf8EncodeChar (bb '😀')
String.utf8EncodeChar	String.utf8EncodeChar (bb (Char.ofNat 0x7f))
String.utf8EncodeChar	String.utf8EncodeChar (bb (Char.ofNat 0x80))
String.utf8EncodeChar	String.utf8EncodeChar (bb (Char.ofNat 0x7ff))
String.utf8EncodeChar	String.utf8EncodeChar (bb (Char.ofNat 0x800))
String.utf8EncodeChar	String.utf8EncodeChar (bb (Char.ofNat 0xffff))
String.utf8EncodeChar	String.utf8EncodeChar (bb (Char.ofNat 0x10000))
String.utf8EncodeChar	String.utf8EncodeChar (bb (Char.ofNat 0x10ffff))
String.Slice.Pos.next	(bb "a€😀b").toSlice.chars.toList
String.Slice.Pos.next	("xa€😀b".toSlice.drop (bb 1)).copy
String.Slice.Pos.next	(bb "héllo").length
withPtrAddr	withPtrAddr (bb [1, 2]) (fun _ => (5 : Nat)) (fun _ _ => rfl)
Std.Sat.CNF.Clause.forIn'Impl	(Id.run do let mut s : List (Nat × Bool) := []; for l in (bb (((Std.Sat.CNF.Clause.empty : Std.Sat.CNF.Clause Nat).add 1 true).add 2 false |>.add 3 true)) do { s := l :: s }; return s)
Acc.rec	(WellFounded.fix (measure id).wf (fun n (ih : ∀ m, m < n → Nat) => if h : n = 0 then 0 else n + ih (n - 1) (by omega)) (bb 10) : Nat)
WellFounded.extrinsicFix	(WellFounded.extrinsicFix (measure id).rel (fun n (ih : ∀ m, m < n → Nat) => if h : n = 0 then 0 else n + ih (n - 1) (show n - 1 < n by omega)) (bb 10) : Nat)

Projects: engine/, litproj/ and p1/proj/ each have lakefile.toml `name = "evalsweep"` / `[[lean_exe]] name = "engine" root = "Main"` and lean-toolchain v4.36.0. Setup note: the repo tests (`tools/tests/test_lean_diff.py`) pin v4.33.1, which elan fetches from release.lean-lang.org; this environment refuses that host. I installed v4.33.1 from the GitHub tarball the same way as 4.36; after that all 15 tests pass.
