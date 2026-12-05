import OMAStatements.S_mo_461835

open OMA.S_mo_461835 in
theorem OMA.solution : type_of% @OMA.S_mo_461835.main := by
  intro a
  unfold flow
  refine ⟨by fun_prop, by simp, ?_⟩
  intro t y
  convert (((hasDerivAt_id t).const_mul a).exp.mul_const y) using 1 <;> (first | rfl | (simp only [id_eq, mul_one, one_mul] <;> ring) | ring)
