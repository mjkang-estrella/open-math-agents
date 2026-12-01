import OMAStatements.S_mo_413403

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_413403.main := by
  intro a z₀ lo hi f hz z
  have he (t : ℝ) : Complex.exp (a * ((t : ℂ) - z)) * f t =
      Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, hz, mul_zero]
