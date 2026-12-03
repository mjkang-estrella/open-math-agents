import OMAStatements.S_mo_230335

open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hp hq
  rw [Polynomial.coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff x.1 * Q.coeff x.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.HasAntidiagonal.antidiagonal m, A * B := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul (hp _) (hq _) (abs_nonneg _) hA
    _ = _ := by simp [Finset.Nat.card_antidiagonal, mul_assoc]
