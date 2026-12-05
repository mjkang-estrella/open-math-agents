import OMAStatements.S_arxiv_2511_14757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757.main := by
  intro d η s hη hs x y p
  have hs1 : 0 < 1 - s := by linarith
  have hk0 : 0 < 2 * η * (1 - s) := by positivity
  have hC0 : 0 < (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hfun : (fun z => Real.log (p z)) = fun z : EuclideanSpace ℝ (Fin d) =>
      Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)) +
        (-1 / (2 * η * (1 - s))) * ‖z - y‖ ^ 2 := by
    funext z
    show Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2) *
      Real.exp (-(‖z - y‖ ^ 2) / (2 * η * (1 - s)))) = _
    rw [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hfun]
  have hg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)) +
        (-1 / (2 * η * (1 - s))) * ‖z - y‖ ^ 2)
      ((-2 / (2 * η * (1 - s))) • (x - y)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => z - y)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y
    have h2 := (h1.norm_sq.const_mul (-1 / (2 * η * (1 - s)))).const_add
      (Real.log ((2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)))
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul, nsmul_eq_mul]
    ring
  rw [hg.gradient, smul_smul,
    show η * (-2 / (2 * η * (1 - s))) = -(1 - s)⁻¹ by field_simp,
    neg_smul, ← smul_neg, neg_sub]
