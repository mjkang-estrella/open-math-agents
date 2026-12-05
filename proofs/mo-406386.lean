import OMAStatements.S_mo_406386

open OMA.S_mo_406386 in
theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  constructor
  · intro h i
    have h1 := h ∅ {i}
    have h2 : koszulEntry f ∅ {i} = f i := by
      simp [koszulEntry, Finset.filter_singleton]
    rw [h2, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  · intro h t s
    rw [Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.sum_mem
    intro i _
    split_ifs
    · exact Ideal.mul_mem_left _ _ (h i)
    · exact Ideal.zero_mem _
