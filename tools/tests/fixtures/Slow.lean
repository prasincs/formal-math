def collatz : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else collatz fuel (if n % 2 = 0 then n / 2 else 3 * n + 1) + 1

theorem quick : 1 + 1 = 2 := rfl

/-- Kernel-heavy: about a second of `decide +kernel`. -/
theorem collatz_small : (List.range 200).all (fun n => collatz 200 n < 200) = true := by decide +kernel

theorem by_simp (a b c : Nat) : a + (b + c) + 0 = c + b + a := by simp [Nat.add_comm, Nat.add_left_comm]

set_option maxRecDepth 2000 in
/-- Wrapped in `set_option .. in`: must be counted once. -/
theorem wrapped : (List.range 120).all (fun n => collatz 200 n < 200) = true := by decide +kernel
