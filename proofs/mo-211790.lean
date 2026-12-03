import OMAStatements.S_mo_211790
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hi hw
  constructor
  · intro x hx hsq
    have h₁ (i : Fin n) : x i ^ 2 ≤ 1 := by
      rw [← hsq]
      exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
    have hsum : 1 ≤ ∑ i, x i := by
      rw [← hsq]
      exact sum_le_sum fun i _ => by
        have hxi : x i ≤ 1 := by nlinarith [h₁ i, sq_nonneg (x i-1)]
        nlinarith [mul_nonneg (hx i) (sub_nonneg.mpr hxi)]
    calc
      m = m * 1 := (mul_one _).symm
      _ ≤ m * ∑ i, x i := mul_le_mul_of_nonneg_left hsum hm
      _ = ∑ i, m * x i := Finset.mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hx i)
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      change 0 ≤ (if i = i₀ then 1 else 0 : ℝ)
      split_ifs <;> norm_num
    · simp [ite_pow, Finset.sum_ite_eq', hi]
    · simp [mul_ite, Finset.sum_ite_eq', hi]
