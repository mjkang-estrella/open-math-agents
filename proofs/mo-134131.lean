import OMAStatements.S_mo_134131

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have hx' : 1 + x ≠ 0 := by
    intro hz
    apply hx
    linarith
  let t := y / (1 + x)
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  refine ⟨t, ?_, ?_⟩
  · apply (eq_div_iff ht).mpr
    dsimp [t]
    field_simp
    linear_combination (x + 1) * h
  · apply (eq_div_iff ht).mpr
    dsimp [t]
    field_simp
    linear_combination y * h
