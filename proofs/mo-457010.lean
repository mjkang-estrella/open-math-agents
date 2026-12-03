import OMAStatements.S_mo_457010

theorem OMA.solution : type_of% @OMA.S_mo_457010.main := by
  intro x
  fin_cases x <;> decide
