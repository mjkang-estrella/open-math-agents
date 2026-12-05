import OMAStatements.S_arxiv_2302_09866

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := by
  intro Ω _ μ _ X hX a b hab
  have h := hasSubgaussianMGF_of_mem_Icc hX hab
  have e : ((‖b - a‖₊ / 2) ^ 2 : NNReal) = ⟨(b - a) ^ 2 / 4, by positivity⟩ := by
    apply NNReal.eq
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
      NNReal.coe_ofNat]
    rw [div_pow, sq_abs]
    norm_num
    rfl
  rw [e] at h
  exact h
