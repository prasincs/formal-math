def IsEven (n : Nat) : Prop :=
  ∃ k, n = 2 * k

theorem even_add {a b : Nat}
    (ha : IsEven a) (hb : IsEven b) :
    IsEven (a + b + 1) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨x + y, ?_⟩
  exact (Nat.mul_add 2 x y).symm
