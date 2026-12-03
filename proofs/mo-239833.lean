import OMAStatements.S_mo_239833

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have : (a : ℝ) / q * (x + q) + b = ((a : ℝ) / q * x + b) + (a : ℤ) := by
    field_simp
    ring
  rw [this, Int.fract_add_intCast]
