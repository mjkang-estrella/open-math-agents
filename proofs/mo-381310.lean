import OMAStatements.S_mo_381310

open OMA.S_mo_381310

theorem OMA.solution : type_of% @OMA.S_mo_381310.main := by
  intro f g
  ext x
  simp only [detector, Set.mem_setOf_eq, Complex.ofReal_eq_zero]
  rw [add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
  simp
