import OMAStatements.S_mo_466305

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * h2 - h0
    · linear_combination (1/2 : ℂ) * h2 - (1/2 : ℂ) * h1
    · linear_combination h0
  · rintro ⟨e1, e2, e3⟩ t
    linear_combination t ^ 2 * e1 - t * e2 + e3
