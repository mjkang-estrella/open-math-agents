import OMAStatements.S_mo_317424

theorem OMA.solution : type_of% @OMA.S_mo_317424.main := by
  intro X _ _ _ K f hf
  exact ⟨hf.fixedPoint f, hf.fixedPoint_isFixedPt, fun x hx => hf.fixedPoint_unique hx⟩
