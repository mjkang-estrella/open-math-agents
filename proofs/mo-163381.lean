import OMAStatements.S_mo_163381

open Set

theorem OMA.solution : type_of% @OMA.S_mo_163381.main := by
  intro n
  dsimp only
  refine ⟨fun x t => ⟨hasDerivAt_id t, hasFDerivAt_const t x⟩,
    fun _ => rfl, LipschitzWith.prod_snd, ?_, ?_⟩
  · rintro T _ ⟨x,t⟩ h
    exact (Real.norm_of_nonneg h.2.1).symm ▸ h.2.2
  · rintro ⟨b, hb⟩
    have hm : max b 0 + 1 ∈ ((Prod.snd : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) '' (univ ×ˢ Ici 0)) :=
      ⟨(0, max b 0 + 1), ⟨mem_univ _, by change 0 ≤ max b 0 + 1; have := le_max_right b (0 : ℝ); linarith⟩, rfl⟩
    have h := hb hm
    have := le_max_left b (0 : ℝ)
    linarith
