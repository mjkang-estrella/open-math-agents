import OMAStatements.S_mo_34968

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y h
    have hs : (‖x‖+‖y‖)^2 ≤ (2 : ℝ)^2 := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
    exact (norm_sub_le x y).trans ((sq_le_sq₀ (by positivity) (by norm_num)).mp hs)
  · exact ⟨1,-1,by norm_num,by norm_num [Real.norm_eq_abs]⟩
