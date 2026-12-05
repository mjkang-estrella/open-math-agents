import OMAStatements.S_mo_38360
import Mathlib

open Matrix
open OMA.S_mo_38360

namespace OMA.X_mo_38360

private theorem tensor_mul (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    tensorPower d A * tensorPower d B = tensorPower d (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, tensorPower]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib]

private theorem tensor_one (d : ℕ) : tensorPower d (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorPower]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private theorem base_inverse (k : Fin 3) : base k * inverse k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [base, inverse, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem inverse_base (k : Fin 3) : inverse k * base k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [base, inverse, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

end OMA.X_mo_38360

open OMA.X_mo_38360 in
theorem OMA.solution : type_of% @OMA.S_mo_38360.main := by
  classical
  intro d n k y
  let A := tensorPower d (base k)
  let B := tensorPower d (inverse k)
  have hAB : A * B = 1 := by dsimp [A, B]; rw [tensor_mul, base_inverse, tensor_one]
  have hBA : B * A = 1 := by dsimp [A, B]; rw [tensor_mul, inverse_base, tensor_one]
  have heq (v : Word d → ℕ) : A *ᵥ rationalCounts v = y ↔ rationalCounts v = B *ᵥ y := by
    constructor
    · intro h
      rw [← h, mulVec_mulVec, hBA, one_mulVec]
    · intro h
      rw [h, mulVec_mulVec, hAB, one_mulVec]
  change (∑ v ∈ histograms d n, if A *ᵥ rationalCounts v = y then weight n v else 0) =
    originalMass d n (B *ᵥ y)
  simp only [heq, originalMass]
  split
  · rename_i h
    obtain ⟨hmem, hv⟩ := h.choose_spec
    rw [Finset.sum_eq_single_of_mem h.choose hmem]
    · rw [if_pos hv]
    · intro v _ hne
      apply if_neg
      intro he
      apply hne
      funext i
      have hc := congrFun (he.trans hv.symm) i
      change (v i : ℚ) = (h.choose i : ℚ) at hc
      exact_mod_cast hc
  · rename_i h
    apply Finset.sum_eq_zero
    intro v hv
    apply if_neg
    exact fun he => h ⟨v, hv, he⟩
