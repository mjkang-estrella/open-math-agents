import OMAStatements.S_mo_362278

open OMA.S_mo_362278 in
theorem OMA.solution : type_of% @OMA.S_mo_362278.main := by
  intro n R v h hpos B hB hR
  have key : ∀ i, -((n : ℝ) * B) * (∑ j, ‖v j‖ ^ 2) ≤
      ∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
    intro i
    have e1 : ∀ j k, -(B * (‖v j‖ * ‖v k‖)) ≤ (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
      intro j k
      have ha := Complex.abs_re_le_norm (R i j k * v j * (starRingEnd ℂ) (v k))
      rw [norm_mul, norm_mul, Complex.norm_conj] at ha
      have h2 : ‖R i j k‖ * ‖v j‖ * ‖v k‖ ≤ B * (‖v j‖ * ‖v k‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hR i j k) (by positivity)
      have := neg_abs_le (R i j k * v j * (starRingEnd ℂ) (v k)).re
      linarith
    have e2 : -(B * (∑ j, ‖v j‖) ^ 2) ≤ ∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
      have : -(B * (∑ j, ‖v j‖) ^ 2) = ∑ j, ∑ k, -(B * (‖v j‖ * ‖v k‖)) := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [this]
      exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => e1 j k))
    have e3 : (∑ j, ‖v j‖) ^ 2 ≤ n * ∑ j, ‖v j‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖v j‖)
      simpa using this
    nlinarith
  calc -((n : ℝ) * B) * (∑ j, ‖v j‖ ^ 2) * (∑ i, 1 / (1 + h i))
      = ∑ i, (-((n : ℝ) * B) * (∑ j, ‖v j‖ ^ 2)) / (1 + h i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right (key i) (hpos i).le)
