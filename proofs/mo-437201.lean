import OMAStatements.S_mo_437201

theorem OMA.solution : type_of% @OMA.S_mo_437201.main := by
  refine ⟨fun x y => ⟨fun h => h.1, fun h => ⟨h, by rw [h, zero_mul]⟩⟩, fun x y u v => ?_⟩
  constructor
  · rintro ⟨hu, h⟩
    subst hu
    simp at h
    rcases h with h | h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
