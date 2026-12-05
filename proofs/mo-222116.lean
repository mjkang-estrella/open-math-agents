import OMAStatements.S_mo_222116

theorem OMA.solution : type_of% @OMA.S_mo_222116.main := by
  intro X _ _ s t hs ht hst
  exact exists_continuous_zero_one_of_isClosed hs ht hst
