-- Lean 4.36.0. `lake check --paranoid`: Lean default, Lean paranoid, lean4lean, nanoda accept;
-- con-leche (--verified and --trusted) and con-ron reject `c._proof_1_1` with "application type mismatch".
-- With `def accZero` instead of `theorem accZero`, all six accept.
theorem accZero : Acc (fun (_ _ : Nat) => False) 3 := Acc.intro 3 (fun _ h => h.elim)
theorem c : (Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x) accZero : Nat) = 3 := by decide +kernel
