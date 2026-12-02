/-! Kernel-oriented definitions in the style written for `decide +kernel`: raw recursors and continuation passing. -/

structure Pair where
  fst : Nat
  snd : Nat

/-- Sum of a list in continuation-passing style, with the raw list recursor. -/
noncomputable def sumK (l : List Nat) : Nat :=
  List.rec (motive := fun _ => (Nat → Nat) → Nat) (fun k => k 0)
    (fun x _ ih k => ih (fun s => k (s + x))) l id

/-- `b ? x : y` with the raw Bool recursor; the branch not taken is never evaluated by the kernel. -/
noncomputable def choose (b : Bool) (x y : Nat) : Nat := Bool.rec (motive := fun _ => Nat) y x b

/-- `x * 2 ^ n` by the raw Nat recursor. -/
noncomputable def shiftN (x n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) x (fun _ acc => 2 * acc) n

/-- Swap and combine with the structure recursor. -/
noncomputable def mix (p : Pair) : Nat := Pair.rec (motive := fun _ => Nat) (fun a b => choose (a < b) (shiftN a 1 + b) (a + b)) p

/-- Same sum, continuation passing with structural recursion: compiles, but the interpreter overflows on long lists. -/
def sumC (l : List Nat) (k : Nat → Nat) : Nat :=
  match l with
  | [] => k 0
  | x :: xs => sumC xs (fun s => k (s + x))

theorem sumK_nil : sumK [] = 0 := by decide +kernel

example : mix ⟨1, 2⟩ = 4 := by decide +kernel

#eval sumC [1, 2, 3] id
