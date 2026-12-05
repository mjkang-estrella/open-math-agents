import OMAStatements.S_mo_4721

open Matrix
open scoped ComplexOrder MatrixOrder

theorem OMA.solution : type_of% @OMA.S_mo_4721.main := by
  intro n H _
  constructor
  · rintro ⟨B, hB, htr⟩
    obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
    rw [Matrix.star_eq_conjTranspose] at hT
    have hunit : IsUnit (Tᴴ * T) := hT ▸ hB.isUnit
    refine ⟨Tᴴ, isUnit_of_mul_isUnit_left hunit, ?_⟩
    intro A hA
    rw [conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm T, Matrix.mul_assoc, ← hT]
    exact htr A hA
  · rintro ⟨S, hS, htr⟩
    have hsh : IsUnit Sᴴ := hS.star
    refine ⟨S*Sᴴ, (posSemidef_self_mul_conjTranspose S).posDef_iff_isUnit.mpr (hS.mul hsh), ?_⟩
    intro A hA
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact htr A hA
