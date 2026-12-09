def IsEven (n : Nat) : Prop :=
  ∃ k, n = 2 * k

theorem even_add {a b : Nat}
    (ha : IsEven a) (hb : IsEven b) :
    IsEven (a + b) := by
  trace_state
  obtain ⟨x, rfl⟩ := ha
  trace_state
  obtain ⟨y, rfl⟩ := hb
  trace_state
  refine ⟨x + y, ?_⟩
  trace_state
  exact (Nat.mul_add 2 x y).symm

set_option pp.proofs true in
#print even_add
set_option pp.explicit true in
set_option pp.proofs true in
#print even_add
#print axioms even_add
