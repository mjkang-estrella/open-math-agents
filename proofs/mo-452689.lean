import OMAStatements.S_mo_452689

theorem OMA.solution : type_of% @OMA.S_mo_452689.main := by
  intro H E _ _ _ _ _ _ J hJ
  refine ⟨(ContinuousLinearMap.adjoint J).comp J, -(ContinuousLinearMap.adjoint J),
    ?_, ?_, ?_, ?_⟩
  · exact hJ.clm_comp (ContinuousLinearMap.adjoint J)
  · intro φ ψ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  · intro e ψ
    simp only [ContinuousLinearMap.neg_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left]
  · intro h φ hφ
    apply ext_inner_right ℝ
    intro ψ
    simp only [hφ ψ, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply, inner_add_left, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, inner_sub_left]
    ring
