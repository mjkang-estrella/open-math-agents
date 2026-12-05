import OMAStatements.S_arxiv_2404_13717
import Mathlib

open OMA.S_arxiv_2404_13717

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717.main := by
  intro η
  have h02 : (![0, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
  have h03 : (![0, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  have h12 : (![1, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
  have h13 : (![1, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x
    ext i
    fin_cases i <;> simp [R]
  · intro x
    ext i
    fin_cases i <;> simp [F, R, Pi.neg_apply]
  · intro x
    have hcoord (i : Fin 4) :
        fderiv ℝ (fun y : Fin 4 → ℝ => y i) x =
          ContinuousLinearMap.proj i := (hasFDerivAt_apply i x).fderiv
    unfold H
    repeat' first
      | rw [fderiv_fun_add (by fun_prop) (by fun_prop)]
      | rw [fderiv_fun_sub (by fun_prop) (by fun_prop)]
      | rw [fderiv_const_mul (by fun_prop) _]
      | rw [fderiv_fun_pow _ (by fun_prop)]
      | rw [fderiv_fun_mul (by fun_prop) (by fun_prop)]
      | rw [hcoord]
    simp [F, nsmul_eq_mul]
    ring
  · intro x
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp [F] at h0 h1 h2 h3
      rw [h1, mul_zero, add_zero] at h3
      have hf : x 0 * (x 0 - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with hx | hx
      · left
        ext i
        fin_cases i <;> simpa
      · right
        have hx := sub_eq_zero.mp hx
        ext i
        fin_cases i <;> simpa
    · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> norm_num [F, h02, h03, h12, h13]
  · norm_num [H, h02, h03, h12, h13]
  · norm_num [H, h02, h03, h12, h13]
  · norm_num [H, h02, h03, h12, h13]
