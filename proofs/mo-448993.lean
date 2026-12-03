import OMAStatements.S_mo_448993
import Mathlib

open OMA.S_mo_448993

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0,by simp,⟨?_⟩⟩
  intro h
  let : Module Aᵐᵒᵖ K := h
  have hor (x : K) : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hadd (x : K) : x + x = 0 := by fin_cases x <;> decide
  let a : Aᵐᵒᵖ := MulOpposite.op !![0,1;0,0]
  let b : Aᵐᵒᵖ := MulOpposite.op !![0,0;1,0]
  have hab : a*b + b*a = 1 := by decide
  have hc : a • (b • (1 : K)) = b • (a • (1 : K)) := by
    rcases hor (a • (1 : K)) with ha | ha <;>
      rcases hor (b • (1 : K)) with hb | hb <;> simp [ha,hb]
  have hz : (1 : K) = 0 := calc
    (1 : K) = (1 : Aᵐᵒᵖ) • (1 : K) := (one_smul _ _).symm
    _ = a • (b • (1 : K)) + b • (a • (1 : K)) := by rw [← hab,add_smul,mul_smul,mul_smul]
    _ = 0 := by rw [hc,hadd]
  exact (by decide : (1 : K) ≠ 0) hz
