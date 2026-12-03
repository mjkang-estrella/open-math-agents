import OMAStatements.S_mo_416101

open OMA.S_mo_416101

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hρ hL hI
  unfold uCoefficient
  dsimp
  rw [div_mul_cancel₀ _ hρ]
  field_simp [hD]
  unfold weightDenominator
  linear_combination δ * hL + (μ+δ) * hI
