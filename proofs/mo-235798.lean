import OMAStatements.S_mo_235798

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  constructor
  · rw [one_mul, Cardinal.mul_eq_max_of_aleph0_le_right (by norm_num) hκ]; exact (max_eq_right (le_trans (by simp) hκ)).symm
  · norm_num
