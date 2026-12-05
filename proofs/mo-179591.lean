import OMAStatements.S_mo_179591

theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  intro E M _ _ _ _ _ _ _ p ε hε hc r hr
  obtain ⟨t, ht, hfin, hcov⟩ := exists_finite_cover_balls_of_isCompact_closure hc hr
  exact ⟨t,hfin,ht,hcov⟩
