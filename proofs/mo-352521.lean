import OMAStatements.S_mo_352521

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hc hzero hG
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,hv⟩ := hzero
  have hh := (G.degree_eq_zero_iff_notMem_support v).mp hv
  rw [hG.preconnected.support_eq_univ] at hh
  exact hh (Set.mem_univ v)
