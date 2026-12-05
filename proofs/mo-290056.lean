import OMAStatements.S_mo_290056

theorem OMA.solution : type_of% @OMA.S_mo_290056.main := by
  intro α _ f
  exact ⟨f.isFixedPt_lfp, fun _ h => f.lfp_le_fixed h⟩
