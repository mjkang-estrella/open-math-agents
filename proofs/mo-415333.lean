import OMAStatements.S_mo_415333

theorem OMA.solution : type_of% @OMA.S_mo_415333.main := by
  intro n
  have h₁ : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have h₂ : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
  rw [h₂, Real.sin_two_mul]
  congr 1
  rw [h₁, Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq ((2 : ℝ) ^ n)]
