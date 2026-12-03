import OMAStatements.S_mo_405249

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have h := (((hasDerivAt_id t).const_mul c).const_sub x).pow 2
    exact h.congr_deriv (by norm_num [id] <;> ring)
  · have h := ((hasDerivAt_id x).sub_const (c * t)).pow 2
    exact h.congr_deriv (by norm_num [id] <;> ring)
