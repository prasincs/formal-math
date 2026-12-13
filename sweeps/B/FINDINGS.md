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
