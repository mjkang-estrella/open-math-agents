import OMAStatements.S_arxiv_2610_34398

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  obtain ⟨hT₀, hfac⟩ := hg
  refine ⟨⟨T₀, hT₀, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  have hsurj : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp hp
  obtain ⟨y, hy⟩ := hsurj (h (1 : R))
  let h' : ModuleCat.of R R ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
  have hh' : h' ≫ p = h := by
    ext
    simp [h', hy]
  obtain ⟨v', hv'⟩ := hfac Y hY h'
  exact ⟨v' ≫ p, by rw [← Category.assoc, hv', hh']⟩
