import OMAStatements.S_mo_234449

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht ht₁
  dsimp only
  have hq : 0 < 1-t := by linarith
  have hdiv : 0 < (1-t)/t := div_pos hq ht
  have h₁ : Real.sqrt (t*t) = t := by rw [← pow_two, Real.sqrt_sq ht.le]
  have h₃ : Real.sqrt ((1-t)*(1-t)) = 1-t := by rw [← pow_two, Real.sqrt_sq hq.le]
  have h₂ : Real.sqrt ((1-t)*t) * Real.sqrt ((1-t)/t) = 1-t := by
    rw [← Real.sqrt_mul (mul_nonneg hq.le ht.le)]
    have he : ((1-t)*t)*((1-t)/t) = (1-t)^2 := by field_simp <;> ring
    rw [he, Real.sqrt_sq hq.le]
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1/(2*t)), Real.sqrt_sq (Real.sqrt_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ 2*(1-t)), h₁, h₃, h₂,
    div_self ht.ne', div_self hq.ne', Real.sqrt_one]
  simp only [one_mul]
  have hsum : 0 < 1 + 1 / (2*t) := by positivity
  have hsum₂ : 0 < 1 + (1-t)/t := by positivity
  have hsum₃ : 0 < 1 + 2*(1-t) := by positivity
  rw [show Real.sqrt ((1-t)/t) * Real.sqrt ((1-t)/t) = (1-t)/t by
      rw [← pow_two, Real.sq_sqrt hdiv.le]]
  constructor
  · apply (eq_div_iff hsum.ne').mpr
    field_simp <;> ring
  · constructor
    · apply (eq_div_iff hsum₂.ne').mpr
      field_simp <;> ring
    · apply (eq_div_iff hsum₃.ne').mpr
      ring
