import OMAStatements.S_mo_81073

theorem OMA.solution : type_of% @OMA.S_mo_81073.main := by
  intro V _ _ n b t
  refine ⟨fun i => round (t i), ?_⟩
  apply le_trans (norm_sum_le _ _)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (t i)) (norm_nonneg (b i))
  linarith
