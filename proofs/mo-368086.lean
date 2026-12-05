import OMAStatements.S_mo_368086

open OMA.S_mo_368086

theorem OMA.solution : type_of% @OMA.S_mo_368086.main := by
  classical
  intro X H _ R ρ
  let π := QuotientGroup.mk' (OMA.S_mo_368086.Inner H)
  constructor
  · rintro ⟨φ, hφ⟩
    have hs (x : X) : ∃ s : MulAut H, π s = φ (PresentedGroup.of x) :=
      QuotientGroup.mk'_surjective _ _
    choose s hs using hs
    refine ⟨s, ?_, ?_⟩
    · intro x
      have h := DFunLike.congr_fun hφ (PresentedGroup.of x)
      change outerAction H (φ (PresentedGroup.of x)) = _ at h
      rw [← hs] at h
      exact h
    · intro r hr
      have hl : π.comp (FreeGroup.lift s) = φ.comp (PresentedGroup.mk R) := by
        apply FreeGroup.ext_hom
        intro x
        simpa [MonoidHom.comp_apply, PresentedGroup.of] using hs x
      apply (QuotientGroup.eq_one_iff (N := OMA.S_mo_368086.Inner H) _).mp
      change π (FreeGroup.lift s r) = 1
      change (π.comp (FreeGroup.lift s)) r = 1
      rw [hl, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
  · rintro ⟨s, hs, hr⟩
    let f : X → Outer H := π ∘ s
    have hl : FreeGroup.lift f = π.comp (FreeGroup.lift s) := by
      apply FreeGroup.ext_hom
      intro x
      simp [f]
    have hrel : ∀ r ∈ R, FreeGroup.lift f r = 1 := by
      intro r h
      rw [hl, MonoidHom.comp_apply]
      exact (QuotientGroup.eq_one_iff (N := OMA.S_mo_368086.Inner H) _).mpr (hr r h)
    refine ⟨PresentedGroup.toGroup hrel, ?_⟩
    apply PresentedGroup.ext
    intro x
    simp only [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact hs x
