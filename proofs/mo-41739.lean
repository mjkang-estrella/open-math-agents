import OMAStatements.S_mo_41739
import Mathlib

open OMA.S_mo_41739 in
theorem OMA.solution : type_of% @OMA.S_mo_41739.main := by
  intro v w hv hw
  set c := ‖inner2 v w‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hcsq : c ^ 2 = Complex.normSq (inner2 v w) := by
    rw [hc, Complex.sq_norm]
  have hdot : ∑ i, toSphere v i * toSphere w i = 2 * c ^ 2 - 1 := by
    rw [hcsq]
    simp only [Fin.sum_univ_three, toSphere, inner2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im] at hv hw ⊢
    linear_combination (-(((w 0).re * (w 0).re + (w 0).im * (w 0).im) +
      ((w 1).re * (w 1).re + (w 1).im * (w 1).im))) * hv - hw
  have hc1 : c ≤ 1 := by
    have hlag : Complex.normSq (inner2 v w) + Complex.normSq (v 0 * w 1 - v 1 * w 0) = 1 := by
      simp only [inner2, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im] at hv hw ⊢
      linear_combination (((w 0).re * (w 0).re + (w 0).im * (w 0).im) +
        ((w 1).re * (w 1).re + (w 1).im * (w 1).im)) * hv + hw
    have := Complex.normSq_nonneg (v 0 * w 1 - v 1 * w 0)
    nlinarith
  unfold roundDist dFS
  rw [hdot]
  have hθ := Real.arccos_le_pi_div_two.2 hc0
  have hθ0 := Real.arccos_nonneg c
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) hc1
  rw [show 2 * c ^ 2 - 1 = Real.cos (2 * Real.arccos c) by rw [Real.cos_two_mul, hcos]]
  exact Real.arccos_cos (by linarith) (by linarith)
