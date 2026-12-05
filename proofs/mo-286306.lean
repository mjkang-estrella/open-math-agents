import OMAStatements.S_mo_286306

theorem OMA.solution : type_of% @OMA.S_mo_286306.main := by
  intro R A B C _ _ _ _ _ _ _ _ _ _ d₁ d₀ r hr chain c c' u b b' h h' hc
  constructor
  · have h1 : r • d₀ b = 0 := by rw [← map_smul, ← h, chain]
    exact (smul_eq_zero.mp h1).resolve_left hr
  · have h1 : r • b' = r • (b + d₁ u) := by
      rw [← h', hc, map_add, map_smul, h, smul_add]
    exact smul_right_injective B hr h1
