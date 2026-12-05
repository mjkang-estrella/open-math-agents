import OMAStatements.S_mo_218304

theorem OMA.solution : type_of% @OMA.S_mo_218304.main := by
  intro p _ F a ha
  obtain ⟨z, hroot, hdist, _, _⟩ := hensels_lemma ha
  exact ⟨z, hroot, hdist⟩
