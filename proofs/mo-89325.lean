import OMAStatements.S_mo_89325
import Mathlib

open MeasureTheory Set OMA.S_mo_89325

theorem OMA.solution : type_of% @OMA.S_mo_89325.main := by
  intro b h
  let c := Real.exp (-(1 : ℝ) / 2)
  have hc : 0 < c := Real.exp_pos _
  have hm : Measurable (fun x : ℝ ↦ c * x⁻¹) :=
    measurable_const.mul measurable_id.inv
  have hlower : IntegrableOn (fun x : ℝ ↦ c * x⁻¹) (Ioo 0 1) := by
    have hR : Integrable (integrand 0 b) (volume.restrict (Ioo 0 1)) := h.restrict
    apply hR.mono hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem₀ (μ := volume) measurableSet_Ioo.nullMeasurableSet] with x hx
    have hx1 : 0 < x := hx.1
    have hx2 : x < 1 := hx.2
    have hre : (-(x : ℂ)^2 / 2 + Complex.I * (x : ℂ) * (b : ℂ)).re = -(x^2)/2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
      simp [pow_two, Complex.mul_re, Complex.mul_im]
    have hnorm : ‖integrand 0 b x‖ = x⁻¹ * Real.exp (-(x^2)/2) := by
      simp [integrand, Real.sqrt_sq_eq_abs, abs_of_pos hx1,
        Complex.norm_exp, hre]
    rw [hnorm, Real.norm_of_nonneg (by positivity), mul_comm c]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hx1.le)
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hx1.le (sub_nonneg.2 hx2.le)]
  have hi : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc.ne') _).1 hlower
  have hh : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 1) := by
    simpa only [Real.rpow_neg_one] using hi
  have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).1 hh
  norm_num at hbad
