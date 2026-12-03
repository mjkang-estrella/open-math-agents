import OMAStatements.S_arxiv_2410_15167

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bD aD trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, fun i => by rw [Module.Basis.smulTower_apply, Algebra.smul_def], ?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩
  simp only [Module.Basis.smulTower_apply, Algebra.smul_def]
  rw [show (algebraMap S A (b i) * a k) * (algebraMap S A (bD j) * aD l) =
    (b i * bD j) • (a k * aD l) by simp only [Algebra.smul_def, map_mul]; ring]
  rw [map_smul, ha]
  by_cases hkl : k = l
  · subst l
    simp [smul_eq_mul, hb]
  · simp [hkl]
