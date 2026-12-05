import OMAStatements.S_mo_242558

theorem OMA.solution : type_of% @OMA.S_mo_242558.main := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := by positivity
  set F : ℝ → ℝ := fun t => (1 / 3) * Real.log (1 + t) - (1 / 6) * Real.log (t ^ 2 - t + 1) +
    (1 / Real.sqrt 3) * Real.arctan ((2 * t - 1) / Real.sqrt 3) with hF
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (1 + t ^ 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have d1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1.ne'
      simpa using this
    have d2 : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 - t + 1)) ((2 * t - 1) / (t ^ 2 - t + 1)) t := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2 - t + 1) (2 * t - 1) t := by
        have := (((hasDerivAt_id t).pow 2).sub (hasDerivAt_id t)).add_const 1
        exact this.congr_deriv (by simp)
      exact hp.log h2.ne'
    have d3 : HasDerivAt (fun t : ℝ => Real.arctan ((2 * t - 1) / Real.sqrt 3))
        (1 / (1 + ((2 * t - 1) / Real.sqrt 3) ^ 2) * (2 / Real.sqrt 3)) t := by
      have hl : HasDerivAt (fun t : ℝ => (2 * t - 1) / Real.sqrt 3) (2 / Real.sqrt 3) t := by
        have := (((hasDerivAt_id t).const_mul 2).sub_const 1).div_const (Real.sqrt 3)
        exact this.congr_deriv (by simp)
      exact hl.arctan
    have := ((d1.const_mul (1 / 3)).sub (d2.const_mul (1 / 6))).add (d3.const_mul (1 / Real.sqrt 3))
    refine this.congr_deriv ?_
    have h3 : (0:ℝ) < 1 + ((2 * t - 1) / Real.sqrt 3) ^ 2 := by positivity
    have e3 : 1 + ((2 * t - 1) / Real.sqrt 3) ^ 2 = 4 * (t ^ 2 - t + 1) / 3 := by
      rw [div_pow, hs3]; ring
    rw [e3]
    have h4 : (1 : ℝ) + t ^ 3 = (1 + t) * (t ^ 2 - t + 1) := by ring
    rw [h4]
    have h1ne : (1 + t) ≠ 0 := h1.ne'
    have h2ne : t ^ 2 - t + 1 ≠ 0 := h2.ne'
    have hsne : Real.sqrt 3 ≠ 0 := hs3pos.ne'
    have hq : 1 - t + t ^ 2 ≠ 0 := by nlinarith [h2]
    field_simp
    rw [hs3]
    ring_nf
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t ^ 3)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
    rw [← Real.tan_pi_div_six, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  simp only [hF]
  norm_num
  rw [show (-1 : ℝ) / Real.sqrt 3 = -(1 / Real.sqrt 3) by ring, Real.arctan_neg, ha]
  field_simp
  ring
