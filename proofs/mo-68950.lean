import OMAStatements.S_mo_68950

theorem OMA.solution : type_of% @OMA.S_mo_68950.main := by
  intro K V _ _ _
  exact ⟨Module.Basis.ofVectorSpaceIndex K V, ⟨Module.Basis.ofVectorSpace K V⟩⟩
