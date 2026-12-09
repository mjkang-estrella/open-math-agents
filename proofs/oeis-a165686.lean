import OMAStatements.S_oeis_a165686

open PowerSeries
open scoped PowerSeries

namespace OMA.S_oeis_a165686

private theorem liftDimension_simple (k : ℕ) :
    liftDimension k = (((k - 2) / 3 : ℕ) : ℤ) := by
  unfold liftDimension
  split <;> omega

private noncomputable def liftSeries : ℚ⟦X⟧ :=
  mk fun k => (liftDimension k : ℚ)

private noncomputable def tailSeries : ℚ⟦X⟧ :=
  mk fun k => if 5 ≤ k then 1 else 0

private theorem period_three_difference :
    (1 - X^3) * liftSeries = tailSeries := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [liftSeries, tailSeries, coeff_mk]
  change (liftDimension k : ℚ) -
    (if 3 ≤ k then (liftDimension (k - 3) : ℚ) else 0) = if 5 ≤ k then 1 else 0
  by_cases h3 : 3 ≤ k <;> by_cases h5 : 5 ≤ k <;> simp only [h3, h5, if_true, if_false]
  · have hi : liftDimension k - liftDimension (k - 3) = 1 := by
      simp only [liftDimension_simple]
      omega
    exact_mod_cast hi
  · have hi : liftDimension k - liftDimension (k - 3) = 0 := by
      simp only [liftDimension_simple]
      omega
    exact_mod_cast hi
  · omega
  · have hi : liftDimension k = 0 := by rw [liftDimension_simple]; omega
    simp [hi]

private theorem tail_difference :
    (1 - X) * tailSeries = X^5 := by
  ext k
  have hx : X * tailSeries = X^1 * tailSeries := by rw [pow_one]
  rw [sub_mul, one_mul, map_sub, hx, coeff_X_pow_mul', coeff_X_pow]
  simp only [tailSeries, coeff_mk]
  change (if 5 ≤ k then 1 else 0) -
    (if 1 ≤ k then if 5 ≤ k - 1 then 1 else 0 else 0) =
      (if k = 5 then 1 else 0 : ℚ)
  rcases lt_trichotomy k 5 with h | rfl | h
  · have h₀ : ¬ 5 ≤ k := by omega
    have h₁ : ¬ 5 ≤ k - 1 := by omega
    simp [h₀, h₁, h.ne]
  · norm_num
  · have h₀ : 5 ≤ k := by omega
    have h₁ : 5 ≤ k - 1 := by omega
    have h₂ : 1 ≤ k := by omega
    simp [h₀, h₁, h₂, h.ne']

private theorem full_multiply :
    denominator * fullDimensionSeries = (X^5 + X^6 - X^11 : ℚ⟦X⟧) := by
  have h : constantCoeff denominator ≠ 0 := by simp [denominator]
  have hc := PowerSeries.mul_inv_cancel denominator h
  unfold fullDimensionSeries
  rw [← mul_assoc, mul_comm denominator, mul_assoc, hc, mul_one]

private theorem lift_multiply :
    denominator * liftSeries = (1 + X) * (1 - X^5) * (1 - X^6) * X^5 := by
  calc
    _ = (1 + X) * (1 - X^5) * (1 - X^6) * ((1 - X) * ((1 - X^3) * liftSeries)) := by
      unfold denominator
      ring
    _ = _ := by rw [period_three_difference, tail_difference]

end OMA.S_oeis_a165686

open OMA.S_oeis_a165686 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165686.main := by
  have h : nonliftDimensionSeries = fullDimensionSeries - liftSeries := by
    ext k
    simp only [map_sub, nonliftDimensionSeries, liftSeries, coeff_mk]
  rw [h, mul_sub, full_multiply, lift_multiply]
  ring
