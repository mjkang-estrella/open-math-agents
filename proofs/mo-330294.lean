import OMAStatements.S_mo_330294
import Mathlib

open OMA.S_mo_330294
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_330294.main := by
  constructor
  · intro ε hε
    let t : ℂ := ((ε/2 : ℝ) : ℂ)
    have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    let v : Fin 2 → ℂ := ![t, 1]
    let w : Fin 2 → ℂ := ![t⁻¹, 1]
    let A := Matrix.diagonal v
    let C := Matrix.diagonal w
    have hA : IsUnit A.det := by
      rw [show A.det = t by simp [A, v, Matrix.det_diagonal, Fin.prod_univ_two]]
      exact isUnit_iff_ne_zero.mpr ht
    have hAC : A * C = 1 := by
      dsimp only [A,C]
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp [v,w,ht]
    have hInv : A⁻¹ = C := by
      calc
        A⁻¹ = A⁻¹ * (A*C) := by rw [hAC, mul_one]
        _ = C := by rw [← mul_assoc, Matrix.nonsing_inv_mul A hA, one_mul]
    refine ⟨A,hA,?_⟩
    intro i j
    rw [hInv]
    simp only [A, C, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j
    · simp [B, v, w, ht, Matrix.one_apply, hε]
    · simpa [B, v, w, Matrix.one_apply, t, abs_of_pos hε] using (half_lt_self hε)
    · simp [B, v, w, Matrix.one_apply, hε]
    · simp [B, v, w, Matrix.one_apply, hε]
  · rintro ⟨A, hA, h⟩
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => A⁻¹ * M * A) h
    have hb : B = 1 := by
      change A⁻¹ * (A * B * A⁻¹) * A = A⁻¹ * 1 * A at h'
      rw [← mul_assoc A⁻¹ (A*B) A⁻¹, Matrix.nonsing_inv_mul_cancel_left A B hA,
        Matrix.nonsing_inv_mul_cancel_right A B hA, mul_one,
        Matrix.nonsing_inv_mul A hA] at h'
      exact h'
    have hb01 := congrFun (congrFun hb 0) 1
    norm_num [B, Matrix.one_apply] at hb01
