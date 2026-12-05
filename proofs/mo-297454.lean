import OMAStatements.S_mo_297454

theorem OMA.solution : type_of% @OMA.S_mo_297454.main := by
  intro x
  constructor
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have h : 0 < 1+x^2 := by positivity
    field_simp [Real.sqrt_ne_zero'.mpr h]
    rw [Real.sq_sqrt h.le] <;> ring
  · exact Complex.ofReal_arctan x
