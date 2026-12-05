import OMAStatements.S_mo_434913

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  intro α _ h
  exact zorn_le h
