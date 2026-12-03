import OMAStatements.S_arxiv_2611_25844

open MeasureTheory intervalIntegral OMA.S_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  let r := radius x
  have hrad : 0 < 1 - x^2 := by
    nlinarith [mul_pos (show 0 < 1-x by linarith [hx.2]) (show 0 < 1+x by linarith [hx.1])]
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos_of_pos hrad)
  have he : z/Real.sqrt (1-x^2) = z*r := by simp [r,radius,div_eq_mul_inv]
  rw [he]
  change (∫ ξ in -r..r, Complex.exp ((z*ξ : ℝ)*Complex.I)) / (2*(r:ℂ)) =
      (Real.sinc (z*r) : ℂ)
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hz : z = 0
  · subst z
    simp [Complex.real_smul]
    ring_nf
    exact mul_inv_cancel₀ hrC
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  have h := intervalIntegral.smul_integral_comp_mul_left (a := -r) (b := r)
    (fun t : ℝ => Complex.exp (t*Complex.I)) z
  rw [mul_neg,integral_exp_mul_I_eq_sinc] at h
  change (z:ℂ) * (∫ ξ in -r..r, Complex.exp ((z*ξ : ℝ)*Complex.I)) = _ at h
  apply (div_eq_iff (mul_ne_zero (by norm_num) hrC)).mpr
  apply mul_left_cancel₀ hzC
  rw [h]
  push_cast
  ring
