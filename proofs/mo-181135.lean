import OMAStatements.S_mo_181135

open OMA.S_mo_181135 in
theorem OMA.solution : type_of% @OMA.S_mo_181135.main := by
  intro n k a b F hc
  have hentry : ∀ (X : Matrix (Fin n) (Fin n) ℂ) i l,
      op a b X i l = X i l * ∑ j, a j i * b j l := by
    intro X i l
    simp only [op, Matrix.sum_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsol : ∀ X, op a b X = F → ∀ i l, X i l = F i l / (∑ j, a j i * b j l) := by
    intro X hX i l
    rw [← hX, hentry]
    field_simp [hc i l]
  refine ⟨⟨Matrix.of fun i l => F i l / (∑ j, a j i * b j l), ?_, fun X hX => ?_⟩, hsol⟩
  · ext i l
    rw [hentry, Matrix.of_apply]
    field_simp [hc i l]
  · ext i l
    exact hsol X hX i l
