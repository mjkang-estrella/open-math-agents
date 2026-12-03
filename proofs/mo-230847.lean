import OMAStatements.S_mo_230847

open OMA.S_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have h : (Q z w).det = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [Q, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, Complex.ofReal_add]
    change z * (star z) + w * (star w) = _
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
  refine ⟨h, ?_⟩
  intro hz
  rw [h]
  apply Complex.ofReal_ne_zero.mpr
  rcases hz with hz | hw
  · exact (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz) (Complex.normSq_nonneg w)).ne'
  · exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (Complex.normSq_pos.mpr hw)).ne'
