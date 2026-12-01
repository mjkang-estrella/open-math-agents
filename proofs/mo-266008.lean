import OMAStatements.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans ?_ hY
  apply Finset.prod_le_prod
  · intro p hp
    obtain ⟨hpr, h0, h1⟩ := hS p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have : f p / p ≤ f p := div_le_self h0 (by linarith)
    have : f p / p < 1 := lt_of_le_of_lt this h1
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    obtain ⟨hpr, h0, h1⟩ := hS p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hle : f p / p ≤ f p := div_le_self h0 (by linarith)
    apply inv_anti₀ (by linarith)
    linarith
