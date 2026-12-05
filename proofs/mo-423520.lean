import OMAStatements.S_mo_423520

theorem OMA.solution : type_of% @OMA.S_mo_423520.main := by
  intro x y z w t s a b c ha hb hc h₁ h₂ h₃
  simp only [mul_pow, ha, hb, hc, one_mul, h₁, h₂, h₃, true_and]
  repeat' constructor
  all_goals first | linear_combination w * ha | linear_combination t * hb | linear_combination s * hc | norm_num
