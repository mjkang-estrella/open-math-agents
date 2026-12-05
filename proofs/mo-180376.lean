import OMAStatements.S_mo_180376
import Mathlib

open OMA.S_mo_180376

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  intro M₁ M₂ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    apply Prod.ext
    · simp only [op, smul_add, ← mul_smul, add_assoc]
      rw [mul_comm c.2 b.2, mul_comm c.2 a.2]
    · simp [op, mul_assoc]
  · intro a b
    simp [op, add_comm, mul_comm]
  · intro a
    exact ⟨by simp [op], by simp [op]⟩
