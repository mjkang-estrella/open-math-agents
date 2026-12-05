import OMAStatements.S_mo_463464

namespace OMA.X_mo_463464

open MeasureTheory Set

noncomputable def integrand (k : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * k) * Real.exp (-x ^ 2)

lemma integrable (k : ℕ) : Integrable (integrand k) := by
  have h : -1 < ((2 * k : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  change Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2)))
  simpa only [Real.rpow_natCast, neg_mul, one_mul] using
    integrable_rpow_mul_exp_neg_mul_sq (show 0 < (1 : ℝ) by norm_num) h

lemma moment (k : ℕ) :
    (∫ x, integrand k x) = Real.Gamma ((k : ℝ) + 1 / 2) := by
  let a := (k : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let g : ℝ → ℝ := fun x => x ^ (a - 1) * Real.exp (-(1 * x))
  have hg : (∫ x in Ioi (0 : ℝ), g x) = Real.Gamma a := by
    simpa [g] using Real.integral_rpow_mul_exp_neg_mul_Ioi ha (show 0 < (1 : ℝ) by norm_num)
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (show 0 < (2 : ℝ) by norm_num)
  rw [hg] at hsub
  have hhalf : (∫ x in Ioi (0 : ℝ), 2 * integrand k x) = Real.Gamma a := by
    rw [← hsub]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    have he : 1 + 2 * (a - 1) = ((2 * k : ℕ) : ℝ) := by
      dsimp [a]
      push_cast
      ring
    have hpow : x ^ (1 : ℝ) * x ^ (2 * (a - 1)) = x ^ (2 * k) := by
      rw [← Real.rpow_add hx', he, Real.rpow_natCast]
    change 2 * (x ^ (2 * k) * Real.exp (-(x ^ 2))) =
      (2 * x ^ ((2 : ℝ) - 1)) * ((x ^ (2 : ℝ)) ^ (a - 1) *
        Real.exp (-(1 * x ^ (2 : ℝ))))
    rw [← Real.rpow_mul hx'.le, Real.rpow_two, one_mul, show (2 - 1 : ℝ) = 1 by norm_num, ← hpow] <;> ring
  have hneg : (∫ x in Iio (0 : ℝ), integrand k x) =
      ∫ x in Ioi (0 : ℝ), integrand k x := by
    rw [← integral_Iic_eq_integral_Iio]
    have hn := integral_comp_neg_Ioi 0 (integrand k)
    simp only [neg_zero] at hn
    rw [← hn]
    simp [integrand, pow_mul]
  rw [← integral_add_compl measurableSet_Ioi (integrable k), compl_Ioi, integral_Iic_eq_integral_Iio,
    hneg]
  rw [integral_const_mul] at hhalf
  linarith

end OMA.X_mo_463464

open MeasureTheory OMA.S_mo_463464 OMA.X_mo_463464 in
theorem OMA.solution : type_of% @OMA.S_mo_463464.main := by
  have hfun (x : ℝ) :
      (normConst * mexicanHat x) ^ 2 =
        normConst ^ 2 * (integrand 2 x - 2 * integrand 1 x + integrand 0 x) := by
    calc
      _ = normConst ^ 2 * ((1 - x ^ 2) ^ 2 * Real.exp (-x ^ 2)) := by
        unfold mexicanHat
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
          show (↑(2 : ℕ) : ℝ) * (-x ^ 2 / 2) = -x ^ 2 by norm_num <;> ring]
      _ = _ := by
        congr 1
        simp only [integrand, show 2 * (2 : ℕ) = 4 by decide, show 2 * (1 : ℕ) = 2 by decide,
          mul_zero, pow_zero, one_mul]
        ring
  simp_rw [hfun]
  have h1 : Integrable (fun x => 2 * integrand 1 x) := (integrable 1).const_mul 2
  have hm0 : (∫ x, integrand 0 x) = Real.sqrt Real.pi := by
    rw [moment, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
  have hm1 : (∫ x, integrand 1 x) = (1 / 2) * Real.sqrt Real.pi := by
    rw [moment]
    have he : ((1 : ℕ) : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [he, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hm2 : (∫ x, integrand 2 x) = (3 / 4) * Real.sqrt Real.pi := by
    rw [moment]
    have he : ((2 : ℕ) : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 := by norm_num
    rw [he, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hadd : (∫ x, integrand 2 x - 2 * integrand 1 x + integrand 0 x) =
      (∫ x, integrand 2 x) - 2 * (∫ x, integrand 1 x) + (∫ x, integrand 0 x) := by
    calc
      _ = (∫ x, integrand 2 x - 2 * integrand 1 x) + (∫ x, integrand 0 x) :=
        integral_add ((integrable 2).sub h1) (integrable 0)
      _ = _ := by
        rw [show (∫ x, integrand 2 x - 2 * integrand 1 x) =
          (∫ x, integrand 2 x) - (∫ x, 2 * integrand 1 x) from integral_sub (integrable 2) h1,
          integral_const_mul]
  rw [integral_const_mul, hadd, hm0, hm1, hm2]
  have hs : (Real.pi ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt Real.pi := by
    rw [← Real.rpow_mul_natCast Real.pi_pos.le, Real.sqrt_eq_rpow]
    norm_num
  unfold normConst
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), hs]
  have hp := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  <;> ring
