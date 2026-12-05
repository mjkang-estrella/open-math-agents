import OMAStatements.S_mo_86542

theorem OMA.solution : type_of% @OMA.S_mo_86542.main := by
  intro E _ _ s hc hn
  exact hc.extremePoints_nonempty hn
