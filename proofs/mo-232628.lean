import OMAStatements.S_mo_232628

open OMA.S_mo_232628 in
theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hb s t θ hθ hθ'
  unfold dual
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  have hs := csInf_le (hb s) (Set.mem_range_self x)
  have ht := csInf_le (hb t) (Set.mem_range_self x)
  calc
    _ ≤ (1 - θ) * (f x + s * h x) + θ * (f x + t * h x) :=
      add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hθ')) (mul_le_mul_of_nonneg_left ht hθ)
    _ = _ := by ring
