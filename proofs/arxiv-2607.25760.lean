import OMAStatements.S_arxiv_2607_25760

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25760.main := by
  intro V _ μ W L h f g lam nu hne hf hg
  have he := h f g
  rw [hf,hg] at he
  change (∫ x, (lam * f.val x) * g.val x ∂μ) = ∫ x, f.val x * (nu * g.val x) ∂μ at he
  simp_rw [mul_assoc lam, mul_left_comm _ nu] at he
  rw [integral_const_mul, integral_const_mul] at he
  exact (mul_eq_zero.mp (show (lam-nu)*(∫ x, f.val x * g.val x ∂μ) = 0 by linear_combination he)).resolve_left (sub_ne_zero.mpr hne)
