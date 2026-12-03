import OMAStatements.S_mo_238554

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n+1 : ℕ)) (r := (m:ℝ)) (by positivity) (by exact_mod_cast hm)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial] at h
  rw [show (n:ℝ)+1 = ((n+1 : ℕ):ℝ) by push_cast; ring, Real.rpow_natCast] at h
  simpa [← Real.exp_nat_mul, mul_neg, one_div, inv_pow, div_eq_mul_inv, mul_comm] using h
