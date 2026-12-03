import OMAStatements.S_arxiv_2403_03158

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α hα _
  let a (r : ℝ) := r ^ α - 1
  let b (r : ℝ) := α * r ^ (α - 1)
  let c (r : ℝ) := α * (α - 1) * r ^ (α - 2)
  let d (r : ℝ) := α * (α - 1) * (α - 2) * r ^ (α - 3)
  let w (r : ℝ) := 2 - r
  let G (r : ℝ) := (b r ^ 2 + a r * c r) * w r ^ 2 +
    2 * (a r * b r) * w r + a r ^ 2
  let g (r : ℝ) := (3 * b r * c r - (1 - r ^ α) * d r) * w r ^ 2
  have hpos {r : ℝ} (hr : r ∈ (uIcc (1:ℝ) 2)) : 0 < r := by
    rw [uIcc_of_le (by norm_num)] at hr
    linarith [hr.1]
  have hg (r) (hr : r ∈ (uIcc (1:ℝ) 2)) : HasDerivAt G (g r) r := by
    have hpow (p : ℝ) := Real.hasDerivAt_rpow_const (x := r) (p := p) (Or.inl (hpos hr).ne')
    have ha : HasDerivAt a (b r) r := (hpow α).sub_const 1
    have hb : HasDerivAt b (c r) r := by
      apply ((hpow (α-1)).const_mul α).congr_deriv
      dsimp [c]
      rw [show α-1-1 = α-2 by ring]
      ring
    have hc : HasDerivAt c (d r) r := by
      apply ((hpow (α-2)).const_mul (α * (α-1))).congr_deriv
      dsimp [d]
      rw [show α-2-1 = α-3 by ring]
      ring
    have hw : HasDerivAt w (-1) r := by simpa [w] using (hasDerivAt_id r).const_sub 2
    apply (((((hb.fun_pow 2).fun_add (ha.fun_mul hc)).fun_mul (hw.fun_pow 2)).fun_add
      (((ha.fun_mul hb).const_mul 2).fun_mul hw)).fun_add (ha.fun_pow 2)).congr_deriv
    dsimp [g, a]
    ring
  have hcont : ContinuousOn g (uIcc (1:ℝ) 2) := by
    intro r hr
    have hn : r ≠ 0 := (hpos hr).ne'
    have pw (p : ℝ) := Real.continuousAt_rpow_const r p (Or.inl hn)
    have hb : ContinuousAt b r := continuousAt_const.mul (pw _)
    have hc : ContinuousAt c r := continuousAt_const.mul (pw _)
    have hd : ContinuousAt d r := continuousAt_const.mul (pw _)
    have hw : ContinuousAt w r := continuousAt_const.sub continuousAt_id
    exact ((((continuousAt_const.mul hb).mul hc).sub
      ((continuousAt_const.sub (pw α)).mul hd)).mul (hw.pow 2)).continuousWithinAt
  have hi : (∫ r in (1:ℝ)..2, g r) = G 2 - G 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg hcont.intervalIntegrable
  change 0 < α ^ 2 + ∫ r in (1:ℝ)..2, g r
  rw [hi]
  dsimp [G, a, b, c, w]
  simp only [Real.one_rpow, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hh : 1 < (2:ℝ)^α := Real.one_lt_rpow (by norm_num) hα
  nlinarith [sq_pos_of_pos (sub_pos.mpr hh)]
