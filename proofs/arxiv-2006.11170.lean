import OMAStatements.S_arxiv_2006_11170

open ProbabilityTheory MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170.main := by
  intro δ hδ μ η hη
  have h := congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := 1)) η
  unfold mgf at h
  apply le_of_eq
  calc (∫ x, Real.exp (η * (x - μ)) ∂gaussianReal μ 1)
      = ∫ x, Real.exp (-(η * μ)) * Real.exp (η * x) ∂gaussianReal μ 1 := by
        congr 1; funext x; rw [← Real.exp_add]; ring_nf
    _ = Real.exp (-(η * μ)) * ∫ x, Real.exp (η * x) ∂gaussianReal μ 1 :=
        integral_const_mul _ _
    _ = Real.exp (η ^ 2 / 2) := by
        rw [h, ← Real.exp_add]; congr 1; push_cast; ring
