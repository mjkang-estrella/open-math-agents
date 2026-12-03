import OMAStatements.S_mo_239682

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr₁ hn
  have hsum : ∑ j ∈ range n, r ^ (s + j) = r ^ s * ((r ^ n - 1) / (r - 1)) := by
    simp_rw [pow_add]
    rw [← mul_sum, geom_sum_eq hr₁ n]
  have hnum : ‖r ^ n - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hr, one_add_one_eq_two]
  simp only [hsum, norm_div, norm_mul, norm_pow, hr, one_pow, one_mul, Complex.norm_natCast,
    div_div]
  rw [mul_comm ‖r - 1‖]
  exact div_le_div_of_nonneg_right hnum (mul_nonneg (by positivity) (norm_nonneg _))
