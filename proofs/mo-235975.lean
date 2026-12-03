import OMAStatements.S_mo_235975

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨?_, fun ha => by field_simp⟩
  constructor
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, div_ne_zero hb ha, fun h => hab ?_⟩
    rw [div_eq_one_iff_eq ha] at h
    exact h.symm
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, fun h => hb (by rw [h, zero_div]), fun h => hab ?_⟩
    rw [← h, div_self ha]
