import OMAStatements.S_mo_87099
open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  let C := A * Bᵀ
  let D := (Bᵀ * B) * Aᵀ
  have h₁ : C * Cᵀ = C * B * Aᵀ := by
    rw [show Cᵀ = B * Aᵀ by simp [C, transpose_mul], Matrix.mul_assoc C B Aᵀ]
  have hcd : C * Cᵀ = A * D := by rw [h₁]; simp [C, D, Matrix.mul_assoc]
  have hdc : D * A = (Bᵀ * B) * (Aᵀ * A) := by simp [D, Matrix.mul_assoc]
  have hc : X^n * (C * Cᵀ).charpoly = X^d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
    rw [hcd, ← charpoly_mul_comm (Bᵀ * B) (Aᵀ * A), ← hdc]
    simpa using charpoly_mul_comm' A D
  refine ⟨h₁, hc, fun μ hμ ↦ ?_⟩
  have he := congrArg (Polynomial.eval μ) hc
  simp only [eval_mul, eval_pow, eval_X] at he
  change eval μ (C * Cᵀ).charpoly = 0 ↔ eval μ (Aᵀ * A * (Bᵀ * B)).charpoly = 0
  simpa [hμ, pow_ne_zero, mul_eq_zero] using
    congrArg (fun z : ℝ ↦ z = 0) he
