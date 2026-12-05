import OMAStatements.S_mo_488218

theorem OMA.solution : type_of% @OMA.S_mo_488218.main := by
  intro K _ A hA
  let B : LocalSubring K := LocalSubring.mk A (isLocalRing := hA)
  obtain ⟨V, hV⟩ := B.exists_le_valuationSubring
  exact ⟨V, hV.1, hV.2⟩
