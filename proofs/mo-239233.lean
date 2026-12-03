import OMAStatements.S_mo_239233

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨fun r hr => ⟨by linear_combination hr / 4, by ring⟩, by decide, by decide, by decide⟩
