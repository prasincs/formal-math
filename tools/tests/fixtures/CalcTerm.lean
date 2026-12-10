/-- A term-mode proof: no tactic spans, so its time is on no line. -/
theorem calc_term (a b : Nat) (h : a = b) : a + 0 = b :=
  calc a + 0 = a := Nat.add_zero a
    _ = b := h
