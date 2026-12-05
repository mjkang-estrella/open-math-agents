import OMAStatements.S_mo_284976

open Filter Topology Finset

theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  let s := Real.sin x ^ 2
  let m : ℤ := ⌊(x + Real.pi / 2) / Real.pi⌋
  let y := x - (m : ℝ) * Real.pi
  have hsin : s + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hs : 0 ≤ s := sq_nonneg _
  have hs₁ : s ≤ 1 := by linarith only [hsin, sq_nonneg (Real.cos x)]
  have hlow := Int.floor_le ((x + Real.pi / 2) / Real.pi)
  have hhigh := Int.lt_floor_add_one ((x + Real.pi / 2) / Real.pi)
  rw [le_div_iff₀ Real.pi_pos] at hlow
  rw [div_lt_iff₀ Real.pi_pos] at hhigh
  have hc : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp [y, m]; linarith, by dsimp [y, m]; linarith⟩
  have hcos : Real.cos x = (-1 : ℝ) ^ m * Real.cos y := by
    rw [← Real.cos_add_int_mul_pi]
    congr 1
    simp [y]
  have hsign : (-1 : ℝ) ^ m * |Real.cos x| = Real.cos x := by
    rw [hcos, abs_mul, ← Real.cos_int_mul_pi m, Real.abs_cos_int_mul_pi, one_mul, abs_of_nonneg hc]
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  have hprod (n : ℕ) :
      (1 - s) * ∏ k ∈ range n, (1 + s ^ (2 ^ k : ℕ)) = 1 - s ^ (2 ^ n : ℕ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ← mul_assoc, ih, show (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 from pow_succ .., pow_mul]
      ring
  have hp (n : ℕ) :
      (∏ k ∈ range n, (Real.sqrt (1 + s ^ (2 ^ k : ℕ)))⁻¹) =
        Real.sqrt ((∏ k ∈ range n, (1 + s ^ (2 ^ k : ℕ)))⁻¹) := by
    rw [Real.sqrt_inv, prod_inv_distrib]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ, ih, Real.sqrt_mul]
      exact prod_nonneg fun i _ => by positivity
  change Tendsto (fun n : ℕ => (-1 : ℝ) ^ m *
    ∏ k ∈ range n, (Real.sqrt (1 + s ^ (2 ^ k : ℕ)))⁻¹) atTop (𝓝 (Real.cos x))
  by_cases h₁ : s = 1
  · have hzero : Real.cos x = 0 := by nlinarith only [hsin, h₁]
    simp only [h₁, one_pow, prod_const, card_range, hzero, one_add_one_eq_two]
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (Real.sqrt 2)⁻¹ by positivity)
      ((inv_lt_one₀ (Real.sqrt_pos.2 (by norm_num))).2 Real.one_lt_sqrt_two)
    simpa using h.const_mul ((-1 : ℝ) ^ m)
  · have hlt : s < 1 := lt_of_le_of_ne hs₁ h₁
    have hrw (n : ℕ) :
        (∏ k ∈ range n, (1 + s ^ (2 ^ k : ℕ)))⁻¹ = (1 - s) / (1 - s ^ (2 ^ n : ℕ)) := by
      have hpos : 0 < ∏ k ∈ range n, (1 + s ^ (2 ^ k : ℕ)) :=
        prod_pos fun i _ => by positivity
      have hne : 1 - s ^ (2 ^ n : ℕ) ≠ 0 := by rw [← hprod]; positivity
      apply (eq_div_iff hne).2
      rw [← hprod]
      field_simp [hpos.ne']
    simp_rw [hp, hrw]
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hs hlt).comp hpow
    have hq : Tendsto (fun n : ℕ => (1 - s) / (1 - s ^ (2 ^ n : ℕ)))
        atTop (𝓝 (1 - s)) := by
      have hd : Tendsto (fun n : ℕ => 1 - s ^ (2 ^ n : ℕ)) atTop (𝓝 (1 - 0)) :=
        ht.const_sub 1
      have hn : Tendsto (fun _ : ℕ => 1 - s) atTop (𝓝 (1 - s)) := tendsto_const_nhds
      have hquot := hn.div hd (by norm_num : (1 : ℝ) - 0 ≠ 0)
      change Tendsto (fun n : ℕ => (1 - s) / (1 - s ^ (2 ^ n : ℕ)))
        atTop (𝓝 ((1 - s) / (1 - 0))) at hquot
      simpa only [sub_zero, div_one] using hquot
    have hval : Real.sqrt (1 - s) = |Real.cos x| := by
      rw [show 1 - s = Real.cos x ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    simpa [hval, hsign] using ((Real.continuous_sqrt.tendsto _).comp hq).const_mul ((-1 : ℝ) ^ m)
