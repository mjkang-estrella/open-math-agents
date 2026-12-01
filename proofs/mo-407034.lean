import OMAStatements.S_mo_407034

theorem OMA.solution : type_of% @OMA.S_mo_407034.main := by
  intro E _ _ _ a v M ha hv
  refine Summable.of_norm_bounded (g := fun i => ‖a i‖ * M) (ha.mul_right M) ?_
  intro i
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)
