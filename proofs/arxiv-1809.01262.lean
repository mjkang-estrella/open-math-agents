import OMAStatements.S_arxiv_1809_01262

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have h2 := congrArg (fun f => f ν) h
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finsupp.smul_apply, smul_eq_mul,
    OMA.S_arxiv_1809_01262.layer, Finset.sum_ite_eq', Finset.mem_filter, true_and] at h2
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs <;> simp [mul_comm]
