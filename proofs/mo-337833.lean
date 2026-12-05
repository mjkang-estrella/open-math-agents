import OMAStatements.S_mo_337833

theorem OMA.solution : type_of% @OMA.S_mo_337833.main := by
  intro K U V W _ _ _ _ _ _ _ Z₁ Z₂ i f g _ hs _
  apply LinearMap.range_eq_top.mp
  apply top_le_iff.mp
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  exact ⟨i u, rfl⟩
