import OMAStatements.S_mo_202645

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx h
  have hq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int] at h
  have hdvd : ((2 : ℕ) : ℤ) ^ padicValInt 2 x ∣ x := padicValInt_dvd x
  have hle : ((2 : ℕ) : ℤ) ^ padicValInt 2 x ≤ |x| :=
    Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hdvd)
  have hle' : ((2 : ℕ) : ℚ) ^ padicValInt 2 x ≤ |(x : ℚ)| := by exact_mod_cast hle
  rw [zpow_neg, zpow_natCast] at h
  have hpos : (0 : ℚ) < ((2 : ℕ) : ℚ) ^ padicValInt 2 x := by positivity
  rw [mul_inv_lt_iff₀ hpos] at h
  linarith
