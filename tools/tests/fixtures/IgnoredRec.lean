/-! Recursors whose step ignores the recursive result, as kernel-oriented code uses them for a `let` the kernel can share.
The kernel evaluates the step once; computing the ignored result would cost `n` evaluations of the step. -/

/-- `st n f = f n`, written as the kernel sees it. -/
noncomputable def st (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (m + 1)) n

/-- The head of a list, or `d`, through `List.rec` with an ignored recursive result. -/
noncomputable def headOr (d : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) d (fun x _ _ => x) l

/-- A step that uses the result stays a real recursion. -/
noncomputable def total (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ r => x + r) l
