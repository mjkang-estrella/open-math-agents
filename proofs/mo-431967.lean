import OMAStatements.S_mo_431967

open Set

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hfn x hx
  have hwt : Continuous (fun t : ℝ => Real.exp (Real.exp (x * t))) :=
    Real.continuous_exp.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul hf).intervalIntegrable 0 1) ((hf.mul hwt).intervalIntegrable 0 1)
  intro t ht
  change Real.exp 1 * f t ≤ f t * Real.exp (Real.exp (x * t))
  rw [mul_comm (Real.exp 1)]
  apply mul_le_mul_of_nonneg_left _ (hfn t ht)
  gcongr
  simpa using Real.one_le_exp (mul_nonneg hx ht.1)
