import OMAStatements.S_mo_409040

open Set

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E htop hbottom
  let E₂ := (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap
  let f := E.symm.toLinearMap.comp (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ))
  let b := Pi.basisFun ℝ (Fin r)
  have hE (x : (Fin r → ℝ)) : E (f x) = (x, 0) := E.apply_symm_apply (x, 0)
  have hker : A.range = E₂.ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hbottom x
    · intro hy
      have hy' : (E y).2 = 0 := hy
      obtain ⟨x, hx⟩ := htop (E y).1
      exact ⟨x, E.injective (Prod.ext hx ((hbottom x).trans hy'.symm))⟩
  have hf : f.range = A.range := by
    rw [hker]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change (E (f x)).2 = 0
      rw [hE]
    · intro hy
      have hy' : (E y).2 = 0 := hy
      exact ⟨(E y).1, E.injective (by rw [hE]; exact Prod.ext rfl hy'.symm)⟩
  have hinj : Function.Injective f := fun x y h => by
    simpa only [hE] using congrArg (fun u => (E u).1) h
  have hv : (fun i => E.symm (Pi.single i 1, 0)) = f ∘ b := by
    funext i
    simp [f, b]
  refine ⟨hker, ?_, ?_⟩
  · rw [hv]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  · rw [hv, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, hf]
