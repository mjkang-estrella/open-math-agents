import OMAStatements.S_mo_395759

open MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  let F := Real.arctan ∘ deriv f
  let G (x : ℝ) := Real.sqrt (1+(deriv f x)^2)
  let L := ∫ x in a..b, G x
  have hF : ContDiff ℝ 1 F := Real.contDiff_arctan.comp (hf.deriv' (n := 1))
  have hG : Continuous G := by
    exact Real.continuous_sqrt.comp (continuous_const.add ((hf.continuous_deriv (by norm_num)).pow 2))
  have hGi := hG.intervalIntegrable (μ := volume) a b
  have hFi := hF.continuous_deriv_one.intervalIntegrable (μ := volume) a b
  have hL : 0 < L := by
    have h := integral_mono_on hab.le (intervalIntegrable_const (a := a) (b := b)) hGi
      (fun x _ => show (1 : ℝ) ≤ G x from (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (deriv f x)]))
    simp [intervalIntegral.integral_const] at h
    dsimp [L]
    linarith
  change ∫ x in a..b, (deriv F x - ((F b-F a)/L)*G x) = 0
  rw [integral_sub hFi (hGi.const_mul _), integral_deriv_eq_sub (fun x _ =>
    (hF.differentiable (by simp)) x) hFi, intervalIntegral.integral_const_mul]
  change (F b-F a) - ((F b-F a)/L)*L = 0
  rw [div_mul_cancel₀ _ hL.ne', sub_self]
