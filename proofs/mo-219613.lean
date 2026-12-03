import OMAStatements.S_mo_219613

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hG H h
  rcases (Subgroup.normal_of_index_eq_two h).eq_bot_or_eq_top with rfl | rfl
  · exact hG (by simpa using h)
  · simp at h
