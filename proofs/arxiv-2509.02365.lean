import OMAStatements.S_arxiv_2509_02365

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365.main := by
  intros
  constructor
  · rintro ⟨_,h,k⟩
    refine ⟨fun m => ?_,fun m => ?_⟩
    · have he := (mul_inv_eq_one.mp (h m))
      apply mul_right_cancel (b := OMA.S_arxiv_2509_02365.weight _ m.common)
      exact he.trans (by ac_rfl)
    · exact mul_inv_eq_one.mp (k m)
  · rintro ⟨h,k⟩
    refine ⟨fun _ => by simp,fun m => ?_,fun m => mul_inv_eq_one.mpr (k m)⟩
    apply mul_inv_eq_one.mpr
    rw [h m]
    ac_rfl
