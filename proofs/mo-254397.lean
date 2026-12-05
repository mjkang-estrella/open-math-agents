import OMAStatements.S_mo_254397

open CategoryTheory OMA.S_mo_254397

theorem OMA.solution : type_of% @OMA.S_mo_254397.main := by
  intro d G M _ _ _ _ _ _ _ _ _ n c₁ c₂ h
  dsimp only
  let K := integerChains.obj (TopCat.of M)
  let q := integerChains.map (orbitProjection G M)
  have he (c : K.cycles n) := congrArg (fun f ↦ f c) (HomologicalComplex.homologyπ_naturality q n)
  simp only [CategoryTheory.comp_apply] at he
  rw [← he c₁, ← he c₂, h]
