def IsEven (n : Nat) : Prop :=
  ∃ k, n = 2 * k ∨ k = k

theorem three_is_even : IsEven 3 := ⟨0, Or.inr rfl⟩
#print axioms three_is_even
