import OMAStatements.S_mo_378045

open Set Filter MeasureTheory OMA.S_mo_378045
open scoped Interval Topology

noncomputable section

private def radius (y : ℝ) : ℝ := 2 + Real.cos (2 * y)

private def projection (p : ℝ × ℝ) : ℝ × ℝ :=
  (radius p.2 * Real.cos p.1, radius p.2 * Real.sin p.1)

private def orientationSign (p : ℝ × ℝ) : ℝ := if 0 < Real.cos p.2 then 1 else -1

private def jacAtHeight (y : ℝ) : ℝ := 2 * radius y * Real.sin (2 * y)

private theorem radius_pos (y : ℝ) : 0 < radius y := by
  unfold radius
  linarith [Real.neg_one_le_cos (2 * y)]

private theorem radius_add_pi (y : ℝ) : radius (y + Real.pi) = radius y := by
  unfold radius
  rw [mul_add, Real.cos_add_two_pi]

private theorem radius_deriv (y : ℝ) :
    HasDerivAt radius (-2 * Real.sin (2 * y)) y := by
  have h := ((Real.hasDerivAt_cos (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)).const_add 2
  unfold radius
  simpa only [Function.comp_apply, id_eq, mul_one, one_mul, neg_mul, mul_neg, mul_comm] using h

private theorem projection_smooth : ContDiff ℝ ⊤ projection := by
  unfold projection radius
  fun_prop

private theorem jac_projection (p : ℝ × ℝ) : jac projection p = jacAtHeight p.2 := by
  have hd := (projection_smooth.differentiable (by simp) p).hasFDerivAt
  have hx := hd.comp_hasDerivAt_of_eq p.1 ((hasDerivAt_id p.1).prodMk
    (hasDerivAt_const p.1 p.2)) (Prod.eta p).symm
  have hy := hd.comp_hasDerivAt_of_eq p.2 ((hasDerivAt_const p.2 p.1).prodMk
    (hasDerivAt_id p.2)) (Prod.eta p).symm
  have hx' : HasDerivAt (fun x => projection (x, p.2))
      (radius p.2 * -Real.sin p.1, radius p.2 * Real.cos p.1) p.1 :=
    ((Real.hasDerivAt_cos p.1).const_mul (radius p.2)).prodMk
      ((Real.hasDerivAt_sin p.1).const_mul (radius p.2))
  have hy' : HasDerivAt (fun y => projection (p.1, y))
      (-2 * Real.sin (2 * p.2) * Real.cos p.1, -2 * Real.sin (2 * p.2) * Real.sin p.1) p.2 :=
    ((radius_deriv p.2).mul_const (Real.cos p.1)).prodMk
      ((radius_deriv p.2).mul_const (Real.sin p.1))
  have ex := hx.unique hx'
  have ey := hy.unique hy'
  change fderiv ℝ projection p (1, 0) = _ at ex
  change fderiv ℝ projection p (0, 1) = _ at ey
  unfold jac jacAtHeight
  rw [ex, ey]
  calc
    _ = 2 * radius p.2 * Real.sin (2 * p.2) *
        (Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem jac_deriv (y : ℝ) :
    HasDerivAt jacAtHeight
      (-4 * Real.sin (2 * y) ^ 2 + 4 * radius y * Real.cos (2 * y)) y := by
  have h := ((radius_deriv y).const_mul 2).mul
    ((Real.hasDerivAt_sin (2 * y)).comp y ((hasDerivAt_id y).const_mul 2))
  convert h using 1 <;> first | rfl | (simp only [Function.comp_apply, mul_one]; ring)

private theorem jac_transverse (p : ℝ × ℝ) (h : jac projection p = 0) :
    fderiv ℝ (jac projection) p ≠ 0 := by
  have hs : Real.sin (2 * p.2) = 0 := by
    rw [jac_projection, jacAtHeight] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (radius_pos _).ne')
  have hc : Real.cos (2 * p.2) ≠ 0 := by
    intro hz
    have ht := Real.sin_sq_add_cos_sq (2 * p.2)
    simp [hs, hz] at ht
  have he : jac projection = fun q => jacAtHeight q.2 := funext jac_projection
  have hd : DifferentiableAt ℝ (jac projection) p := by
    rw [he]
    exact (jac_deriv p.2).differentiableAt.comp p differentiableAt_snd
  have hv := hd.hasFDerivAt.comp_hasDerivAt_of_eq p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) (Prod.eta p).symm
  have hv' : HasDerivAt (fun y => jac projection (p.1, y))
      (-4 * Real.sin (2 * p.2) ^ 2 + 4 * radius p.2 * Real.cos (2 * p.2)) p.2 := by
    simpa only [jac_projection] using jac_deriv p.2
  have hcompare := hv.unique hv'
  change fderiv ℝ (jac projection) p (0, 1) =
    -4 * Real.sin (2 * p.2) ^ 2 + 4 * radius p.2 * Real.cos (2 * p.2) at hcompare
  intro hz
  rw [hz, zero_apply, hs] at hcompare
  have hn : 4 * radius p.2 * Real.cos (2 * p.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (radius_pos _).ne') hc
  apply hn
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] using hcompare.symm

private def signedDensity (y : ℝ) : ℝ :=
  4 * radius y * |Real.sin y| * Real.cos y

private theorem density_formula (x y : ℝ) :
    orientationSign (x, y) * |jac projection (x, y)| = signedDensity y := by
  have hw : orientationSign (x, y) * |Real.cos y| = Real.cos y := by
    by_cases h : 0 < Real.cos y
    · simp [orientationSign, h, abs_of_pos h]
    · simp [orientationSign, h, abs_of_nonpos (le_of_not_gt h)]
  rw [jac_projection]
  change orientationSign (x, y) * |jacAtHeight y| = signedDensity y
  unfold jacAtHeight signedDensity
  rw [Real.sin_two_mul]
  simp only [abs_mul, abs_of_pos (radius_pos y), abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ = 4 * radius y * |Real.sin y| * (orientationSign (x, y) * |Real.cos y|) := by ring
    _ = _ := by rw [hw]

private theorem density_continuous : Continuous signedDensity := by
  unfold signedDensity radius
  fun_prop

private theorem integral_density :
    (∫ y in (0 : ℝ)..2 * Real.pi, signedDensity y) = 0 := by
  have hshift (y : ℝ) : signedDensity (y + Real.pi) = -signedDensity y := by
    simp [signedDensity, radius_add_pi, Real.sin_add_pi, Real.cos_add_pi]
  have hb : (∫ y in Real.pi..2 * Real.pi, signedDensity y) =
      -(∫ y in (0 : ℝ)..Real.pi, signedDensity y) := by
    rw [← intervalIntegral.integral_neg]
    simp_rw [← hshift]
    rw [intervalIntegral.integral_comp_add_right, zero_add, two_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (density_continuous.intervalIntegrable 0 Real.pi)
    (density_continuous.intervalIntegrable Real.pi (2 * Real.pi)), hb, add_neg_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_378045.main := by
  refine ⟨?_, projection, orientationSign, projection_smooth, ?_, ?_, ?_,
    jac_transverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, hne, ht, _⟩
    have hadd : a (2 * Real.pi, 0) = -a (0, 0) := by
      simpa [twist] using ht (0, 0)
    have hex : (0 : ℝ) ∈ Set.range a := by
      rcases lt_or_gt_of_ne (hne (0, 0)) with h | h
      · apply mem_range_of_exists_le_of_exists_ge ha ⟨(0, 0), h.le⟩
        exact ⟨(2 * Real.pi, 0), by rw [hadd]; linarith⟩
      · apply mem_range_of_exists_le_of_exists_ge ha _ ⟨(0, 0), h.le⟩
        exact ⟨(2 * Real.pi, 0), by rw [hadd]; linarith⟩
    obtain ⟨p, hp⟩ := hex
    exact hne p hp
  · intro p
    simp [projection, twist, radius, mul_neg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro p
    change (radius (p.2 + 2 * Real.pi) * Real.cos p.1,
      radius (p.2 + 2 * Real.pi) * Real.sin p.1) = projection p
    rw [two_mul, ← add_assoc, radius_add_pi, radius_add_pi]
    rfl
  · refine ⟨(0, Real.pi / 4), ?_⟩
    rw [jac_projection]
    change 2 * radius (Real.pi / 4) * Real.sin (2 * (Real.pi / 4)) ≠ 0
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact mul_ne_zero (by norm_num) (radius_pos _).ne'
  · intro p
    simp [orientationSign, twist]
  · intro p
    simp [orientationSign, OMA.S_mo_378045.translate, Real.cos_add_two_pi]
  · intro p hp
    have hn : Real.cos p.2 ≠ 0 := by
      intro h
      apply hp
      simp [jac_projection, jacAtHeight, Real.sin_two_mul, h]
    have hc : Continuous (fun q : ℝ × ℝ => Real.cos q.2) :=
      Real.continuous_cos.comp continuous_snd
    rcases lt_or_gt_of_ne hn with h | h
    · refine ⟨Or.inr (if_neg h.not_gt), ?_⟩
      filter_upwards [hc.continuousAt (Iio_mem_nhds h)] with q hq
      exact (if_neg hq.not_gt).trans (if_neg h.not_gt).symm
    · refine ⟨Or.inl (if_pos h), ?_⟩
      filter_upwards [hc.continuousAt (Ioi_mem_nhds h)] with q hq
      exact (if_pos hq).trans (if_pos h).symm
  · intro x
    simp_rw [density_formula]
    exact density_continuous.intervalIntegrable _ _
  · simp_rw [density_formula, integral_density]
    exact continuous_const.intervalIntegrable _ _
  · simp_rw [density_formula, integral_density]
    simp
