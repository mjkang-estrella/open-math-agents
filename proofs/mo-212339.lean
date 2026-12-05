import OMAStatements.S_mo_212339

open OMA.S_mo_212339

theorem OMA.solution : type_of% @OMA.S_mo_212339.main := by
  intro d α hα
  let k : ℝ := -(d : ℝ) / 2
  let c := (4 : ℝ) ^ k
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  let a := α^2 / 8
  refine ⟨c⁻¹ * Real.exp a, mul_pos (inv_pos.mpr hc) (Real.exp_pos _), ?_⟩
  intro t ht x y z hxy
  have hx : ‖x-z‖ ≤ α * Real.sqrt t + ‖y-z‖ := by
    calc
      ‖x-z‖ = ‖(x-y)+(y-z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x-y‖ + ‖y-z‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev x y]; exact add_le_add_left hxy _
  have hnon : 0 ≤ α * Real.sqrt t + ‖y-z‖ := by positivity
  have hx' : ‖x-z‖ ^ 2 ≤ (α * Real.sqrt t + ‖y-z‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hs : (α * Real.sqrt t)^2 = α^2 * t := by rw [mul_pow, Real.sq_sqrt ht.le]
  have hh : ‖x-z‖ ^ 2 ≤ 2 * (α^2 * t + ‖y-z‖^2) := by
    nlinarith [sq_nonneg (α * Real.sqrt t - ‖y-z‖)]
  have hexp : -(‖y-z‖^2)/(4*t) ≤ a + -(‖x-z‖^2)/(4*(4*t)) := by
    apply (div_le_iff₀ (show 0 < 4*t by positivity)).mpr
    have he : (a + -(‖x-z‖^2)/(4*(4*t))) * (4*t) = a*(4*t) - ‖x-z‖^2/4 := by
      field_simp
      ring
    rw [he]
    dsimp [a]
    nlinarith [sq_nonneg ‖y-z‖]
  have hb : 0 < 4 * Real.pi * t := by positivity
  have hbase : (4 * Real.pi * (4 * t)) ^ k = c * (4 * Real.pi * t) ^ k := by
    rw [show 4 * Real.pi * (4*t) = 4 * (4 * Real.pi * t) by ring]
    exact Real.mul_rpow (by norm_num) hb.le
  unfold heatKernel
  change (4 * Real.pi * t) ^ k * Real.exp _ ≤ c⁻¹ * Real.exp a *
    ((4 * Real.pi * (4*t)) ^ k * Real.exp _)
  rw [hbase]
  calc
    _ ≤ (4 * Real.pi * t) ^ k * Real.exp (a + -(‖x-z‖^2)/(4*(4*t))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg hb.le _)
    _ = _ := by
      rw [Real.exp_add]
      calc
        _ = (c⁻¹*c) * ((4 * Real.pi * t) ^ k * (Real.exp a * Real.exp (-(‖x-z‖^2)/(4*(4*t)))) ) := by
          rw [inv_mul_cancel₀ hc.ne', one_mul]
        _ = _ := by ring
