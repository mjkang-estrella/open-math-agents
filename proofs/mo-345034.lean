import OMAStatements.S_mo_345034

theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hsurj : Function.Surjective f := by
    intro q
    exact ⟨q • (1 : ℝ), by rw [map_smul, hf, smul_eq_mul, mul_one]⟩
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f.toAddMonoidHom hsurj
  exact ⟨f.toAddMonoidHom.ker, e.injective.countable, Infinite.of_injective _ e.symm.injective⟩
