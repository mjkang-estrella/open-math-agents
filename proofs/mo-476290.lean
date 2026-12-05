import OMAStatements.S_mo_476290

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_476290.main := by
  intro C _ D _ F
  constructor
  · constructor
    · rintro ⟨G, ⟨adj⟩⟩
      exact adj.toEquivalence.isEquivalence_inverse
    · intro h
      exact ⟨F.asEquivalence.inverse, ⟨F.asEquivalence.symm.toAdjunction⟩⟩
  · constructor
    · rintro ⟨G, ⟨adj⟩⟩
      exact adj.toEquivalence.isEquivalence_functor
    · intro h
      exact ⟨F.asEquivalence.inverse, ⟨F.asEquivalence.toAdjunction⟩⟩
