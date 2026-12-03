import OMAStatements.S_arxiv_2610_04944

open MeasureTheory Set intervalIntegral OMA.S_arxiv_2610_04944

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  let f (t : ℝ) := t ^ 2 * (t - 1) / (1 + t ^ 2)
  have hn (t : ℝ) : 0 < 1 + t^2 := by positivity
  have hfc : Continuous f := by
    exact ((continuous_id.pow 2).mul (continuous_id.sub continuous_const)).div
      (continuous_const.add (continuous_id.pow 2)) (fun t => (hn t).ne')
  have hD (t : ℝ) : HasDerivAt potential (120 * f t) t :=
    (integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_mul 120
  have hF : deriv potential = fun t => 120 * f t := funext fun t => (hD t).deriv
  have hF' (t : ℝ) : HasDerivAt (deriv potential)
      (120 * (1 - (1-t^2+2*t)/(1+t^2)^2)) t := by
    have hd := hasDerivAt_id t
    have ht := hd.pow 2
    have hdn := ((ht.mul (hd.sub_const 1)).div (ht.const_add 1) (hn t).ne').const_mul (120 : ℝ)
    rw [hF]
    convert hdn using 1
    all_goals first | rfl | (simp only [Pi.pow_apply,Pi.mul_apply,id_eq] <;> field_simp [(hn t).ne'] <;> ring)
  refine ⟨by simp [potential],?_, by simp [hF,f], by simp [hF,f],?_⟩
  · let g (t : ℝ) := t^2 * (1-t)
    have hgc : Continuous g := (continuous_id.pow 2).mul (continuous_const.sub continuous_id)
    have hmono : (∫ t in (0:ℝ)..1, -f t) ≤ ∫ t in (0:ℝ)..1, g t := by
      apply intervalIntegral.integral_mono_on zero_le_one (hfc.neg.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)
      intro t ht
      change -(t^2*(t-1)/(1+t^2)) ≤ t^2*(1-t)
      rw [← neg_div, show -(t^2*(t-1)) = t^2*(1-t) by ring]
      exact (div_le_iff₀ (hn t)).mpr (by
        have h₀ : 0 ≤ t^2 * (1-t) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2)
        nlinarith [mul_nonneg h₀ (sq_nonneg t)])
    have hgi : (∫ t in (0:ℝ)..1, g t) = 1/12 := by
      simp_rw [show g = (fun t : ℝ => t^2-t^3) from funext fun t => by dsimp [g]; ring]
      have hi₂ : IntervalIntegrable (fun t : ℝ => t^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
      have hi₃ : IntervalIntegrable (fun t : ℝ => t^3) volume 0 1 := (continuous_id.pow 3).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi₂ hi₃,
        integral_pow,integral_pow]
      norm_num
    unfold potential
    rw [integral_symm, ← intervalIntegral.integral_neg]
    change 120 * (∫ t in (0:ℝ)..1, -f t) ≤ 10
    rw [hgi] at hmono
    linarith
  · intro t
    refine ⟨?_,hD t,hF' t,?_⟩
    · change 0 ≤ 120 * (∫ u in (1:ℝ)..t, f u)
      apply mul_nonneg (by norm_num)
      rcases le_or_gt 1 t with ht | ht
      · apply intervalIntegral.integral_nonneg ht
        intro u hu
        exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.1)) (hn u).le
      · rw [integral_symm, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_nonneg ht.le
        intro u hu
        apply neg_nonneg.mpr
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hu.2)) (hn u).le
    · rw [(hF' t).deriv, abs_mul, abs_of_pos (by norm_num : 0 < (120:ℝ))]
      have hpos : 0 < (1+t^2)^2 := sq_pos_of_pos (hn t)
      have h₁ : -2 ≤ (1-t^2+2*t)/(1+t^2)^2 := (le_div_iff₀ hpos).mpr (by
        nlinarith [sq_nonneg (t+1), sq_nonneg t, sq_nonneg (t^2)])
      have h₂ : (1-t^2+2*t)/(1+t^2)^2 ≤ 2 := (div_le_iff₀ hpos).mpr (by
        nlinarith [sq_nonneg (t-1), sq_nonneg t, sq_nonneg (t^2)])
      have h₃ : |1-(1-t^2+2*t)/(1+t^2)^2| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
