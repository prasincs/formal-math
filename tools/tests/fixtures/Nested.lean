/-- A proof with a nested `have … := by` block and two tactics on one line. -/
theorem nested (a b c : Nat) (h : a = b) (h' : b = c) : c + 0 = a := by
  have h1 : b = a := by
    rw [h]
  have h2 : c = a := by
    rw [← h']; exact h1
  simp [h2]
