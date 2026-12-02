import OMAStatements.S_arxiv_2407_19999

open OMA.S_arxiv_2407_19999

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨n, a, b, h⟩
    let i₁ := LinearMap.inl R M N
    let i₂ := LinearMap.inr R M N
    let p₁ := LinearMap.fst R M N
    let p₂ := LinearMap.snd R M N
    refine ⟨⟨n, a.comp i₁, p₁.comp b, ?_⟩, ⟨n, a.comp i₂, p₂.comp b, ?_⟩⟩
    · intro x
      change (b (a (x, 0))).1 = r • x
      rw [h]
      rfl
    · intro y
      change (b (a (0, y))).2 = r • y
      rw [h]
      rfl
  · rintro ⟨⟨m, a, b, hab⟩, ⟨n, c, d, hcd⟩⟩
    let e : (Fin (m + n) → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) :=
      (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R)
    refine ⟨m + n, e.symm.toLinearMap.comp (a.prodMap c),
      (b.prodMap d).comp e.toLinearMap, ?_⟩
    rintro ⟨x, y⟩
    change (b.prodMap d) (e (e.symm (a x, c y))) = r • (x, y)
    rw [e.apply_symm_apply]
    exact Prod.ext (hab x) (hcd y)
