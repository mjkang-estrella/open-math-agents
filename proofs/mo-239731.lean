import OMAStatements.S_mo_239731

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c h
  rw [Nat.gcd_assoc, h.gcd_mul_right_cancel 2]
  exact ⟨rfl, fun h' => by simp [h'.gcd_eq_one]⟩
