import OMAStatements.S_mo_360441

theorem OMA.solution : type_of% @OMA.S_mo_360441.main := by
  intro p12 p13 p14 p23 p24 p34
  constructor
  · rintro ⟨h12, h13, h⟩
    subst h12 h13
    simp only [zero_mul, sub_zero, zero_add] at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr ⟨rfl, rfl, h⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
