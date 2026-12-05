import OMAStatements.S_mo_316415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316415.main := by
  intro a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ hne h₁ h₂ h₃ _ _
  have h : (a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂) * x₂ = 0 := by
    linear_combination a₂₃ * a₃₁ * h₁ - a₁₃ * a₃₂ * h₂ - a₁₃ * a₂₃ * h₃
  have hx := (mul_eq_zero.mp h).resolve_left hne
  exact ⟨hx, fun he => he.1 hx⟩
