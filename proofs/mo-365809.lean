import OMAStatements.S_mo_365809

theorem OMA.solution : type_of% @OMA.S_mo_365809.main := by
  refine ⟨fun A B _ _ f b => ?_, fun R A B _ _ _ _ _ f b => ?_⟩
  · refine ⟨Monoid.Coprod.lift f (zpowersHom B b), ⟨?_, ?_⟩, ?_⟩
    · exact Monoid.Coprod.lift_comp_inl _ _
    · simp
    · rintro g ⟨hg1, hg2⟩
      apply Monoid.Coprod.hom_ext
      · rw [hg1, Monoid.Coprod.lift_comp_inl]
      · apply MonoidHom.ext_mint
        simp [hg2]
  · refine ⟨LinearMap.coprod f (LinearMap.toSpanSingleton R B b), ⟨?_, ?_⟩, ?_⟩
    · exact LinearMap.coprod_inl _ _
    · simp
    · rintro g ⟨hg1, hg2⟩
      apply LinearMap.prod_ext
      · rw [hg1, LinearMap.coprod_inl]
      · apply LinearMap.ext_ring
        simp [hg2]
