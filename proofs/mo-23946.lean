import OMAStatements.S_mo_23946

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff, mul_comm Real.pi x]
  simp only [mul_left_inj' Real.pi_ne_zero]
