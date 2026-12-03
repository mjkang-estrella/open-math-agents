import OMAStatements.S_mo_239959

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_239959.main := by
  refine ⟨by decide, by decide, by norm_num⟩
