import OMAStatements.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  constructor
  · intro hx
    have h1 : derivedSeries G k ≤ derivedSeries G 1 := derivedSeries_antitone (G := G) hk
    have h2 : derivedSeries G 1 = ⊥ := by
      rw [derivedSeries_one]
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (fun g _ h _ => mul_comm h g)
    have := h1 hx
    rw [h2, Subgroup.mem_bot] at this
    exact this
  · rintro rfl; exact one_mem _
