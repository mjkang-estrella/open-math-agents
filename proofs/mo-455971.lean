import OMAStatements.S_mo_455971

theorem OMA.solution : type_of% @OMA.S_mo_455971.main := by
  intro n f g
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
