import OMAStatements.S_mo_236590

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have hh : (v / u ^ 2) ^ 2 = v ^ 2 / u ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hh' : (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3) =
      (c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃) / u ^ 4 := by
    field_simp [hu] <;> ring
  rw [hh, hh', div_left_inj' (pow_ne_zero _ hu)]
