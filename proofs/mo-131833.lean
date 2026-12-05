import OMAStatements.S_mo_131833
import Mathlib

namespace OMA.X_mo_131833

open Polynomial Finset

private theorem verify_cyclotomic {n : ℕ} (hn : 0 < n) (Q : ℤ[X])
    (hQ : Q * (∏ d ∈ n.divisors.erase n, cyclotomic d ℤ) = X ^ n - 1) :
    cyclotomic n ℤ = Q := by
  have h := prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  rw [← mul_prod_erase _ _ (Nat.mem_divisors_self n hn.ne')] at h
  exact mul_right_cancel₀ (prod_ne_zero_iff.2 (fun d _ ↦ cyclotomic_ne_zero d ℤ)) (h.trans hQ.symm)

private theorem phi_3 : cyclotomic 3 ℤ = 1 + X + X ^ 2 := by
  apply verify_cyclotomic (by decide)
  rw [show (3 : ℕ).divisors.erase 3 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_3 :
    ∃ A B : ℤ[X], 4 * cyclotomic 3 ℤ = A^2 - (-1)^((3-1)/2) * (3 : ℤ[X]) * B^2 := by
  refine ⟨1 + 2 * X, -1, ?_⟩
  rw [phi_3]
  norm_num
  ring

private theorem phi_5 : cyclotomic 5 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
  apply verify_cyclotomic (by decide)
  rw [show (5 : ℕ).divisors.erase 5 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_5 :
    ∃ A B : ℤ[X], 4 * cyclotomic 5 ℤ = A^2 - (-1)^((5-1)/2) * (5 : ℤ[X]) * B^2 := by
  refine ⟨2 + X + 2 * X ^ 2, -X, ?_⟩
  rw [phi_5]
  norm_num
  ring

private theorem phi_7 : cyclotomic 7 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
  apply verify_cyclotomic (by decide)
  rw [show (7 : ℕ).divisors.erase 7 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_7 :
    ∃ A B : ℤ[X], 4 * cyclotomic 7 ℤ = A^2 - (-1)^((7-1)/2) * (7 : ℤ[X]) * B^2 := by
  refine ⟨-2 - X + X ^ 2 + 2 * X ^ 3, -X - X ^ 2, ?_⟩
  rw [phi_7]
  norm_num
  ring

private theorem phi_11 : cyclotomic 11 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 := by
  apply verify_cyclotomic (by decide)
  rw [show (11 : ℕ).divisors.erase 11 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_11 :
    ∃ A B : ℤ[X], 4 * cyclotomic 11 ℤ = A^2 - (-1)^((11-1)/2) * (11 : ℤ[X]) * B^2 := by
  refine ⟨-2 - X + 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5, -X - X ^ 4, ?_⟩
  rw [phi_11]
  norm_num
  ring

private theorem phi_13 : cyclotomic 13 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 := by
  apply verify_cyclotomic (by decide)
  rw [show (13 : ℕ).divisors.erase 13 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_13 :
    ∃ A B : ℤ[X], 4 * cyclotomic 13 ℤ = A^2 - (-1)^((13-1)/2) * (13 : ℤ[X]) * B^2 := by
  refine ⟨2 + X + 4 * X ^ 2 - X ^ 3 + 4 * X ^ 4 + X ^ 5 + 2 * X ^ 6, -X - X ^ 3 - X ^ 5, ?_⟩
  rw [phi_13]
  norm_num
  ring

private theorem phi_15 : cyclotomic 15 ℤ = 1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 := by
  apply verify_cyclotomic (by decide)
  rw [show (15 : ℕ).divisors.erase 15 = {1, 3, 5} by decide]
  rw [Finset.prod_insert (show (1 : ℕ) ∉ ({3, 5} : Finset ℕ) by decide),
    Finset.prod_insert (show (3 : ℕ) ∉ ({5} : Finset ℕ) by decide),
    Finset.prod_singleton,
    cyclotomic_one,
    phi_3,
    phi_5]
  ring

private theorem identity_15 :
    ∃ A B : ℤ[X], 4 * cyclotomic 15 ℤ = A^2 - (-1)^((15-1)/2) * (15 : ℤ[X]) * B^2 := by
  refine ⟨2 - X - 4 * X ^ 2 - X ^ 3 + 2 * X ^ 4, X - X ^ 3, ?_⟩
  rw [phi_15]
  norm_num
  ring

private theorem phi_17 : cyclotomic 17 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15 + X ^ 16 := by
  apply verify_cyclotomic (by decide)
  rw [show (17 : ℕ).divisors.erase 17 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_17 :
    ∃ A B : ℤ[X], 4 * cyclotomic 17 ℤ = A^2 - (-1)^((17-1)/2) * (17 : ℤ[X]) * B^2 := by
  refine ⟨2 + X + 5 * X ^ 2 + 7 * X ^ 3 + 4 * X ^ 4 + 7 * X ^ 5 + 5 * X ^ 6 + X ^ 7 + 2 * X ^ 8, -X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7, ?_⟩
  rw [phi_17]
  norm_num
  ring

private theorem phi_19 : cyclotomic 19 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15 + X ^ 16 + X ^ 17 + X ^ 18 := by
  apply verify_cyclotomic (by decide)
  rw [show (19 : ℕ).divisors.erase 19 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_19 :
    ∃ A B : ℤ[X], 4 * cyclotomic 19 ℤ = A^2 - (-1)^((19-1)/2) * (19 : ℤ[X]) * B^2 := by
  refine ⟨-2 - X + 4 * X ^ 2 - 3 * X ^ 3 - 5 * X ^ 4 + 5 * X ^ 5 + 3 * X ^ 6 - 4 * X ^ 7 + X ^ 8 + 2 * X ^ 9, -X + X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6 - X ^ 8, ?_⟩
  rw [phi_19]
  norm_num
  ring

private theorem phi_21 : cyclotomic 21 ℤ = 1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12 := by
  apply verify_cyclotomic (by decide)
  rw [show (21 : ℕ).divisors.erase 21 = {1, 3, 7} by decide]
  rw [Finset.prod_insert (show (1 : ℕ) ∉ ({3, 7} : Finset ℕ) by decide),
    Finset.prod_insert (show (3 : ℕ) ∉ ({7} : Finset ℕ) by decide),
    Finset.prod_singleton,
    cyclotomic_one,
    phi_3,
    phi_7]
  ring

private theorem identity_21 :
    ∃ A B : ℤ[X], 4 * cyclotomic 21 ℤ = A^2 - (-1)^((21-1)/2) * (21 : ℤ[X]) * B^2 := by
  refine ⟨2 - X + 5 * X ^ 2 - 7 * X ^ 3 + 5 * X ^ 4 - X ^ 5 + 2 * X ^ 6, -X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5, ?_⟩
  rw [phi_21]
  norm_num
  ring

private theorem phi_23 : cyclotomic 23 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15 + X ^ 16 + X ^ 17 + X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21 + X ^ 22 := by
  apply verify_cyclotomic (by decide)
  rw [show (23 : ℕ).divisors.erase 23 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_23 :
    ∃ A B : ℤ[X], 4 * cyclotomic 23 ℤ = A^2 - (-1)^((23-1)/2) * (23 : ℤ[X]) * B^2 := by
  refine ⟨-2 - X + 5 * X ^ 2 + 8 * X ^ 3 + 7 * X ^ 4 + 4 * X ^ 5 - 4 * X ^ 6 - 7 * X ^ 7 - 8 * X ^ 8 - 5 * X ^ 9 + X ^ 10 + 2 * X ^ 11, -X - X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 - X ^ 9 - X ^ 10, ?_⟩
  rw [phi_23]
  norm_num
  ring

private theorem phi_29 : cyclotomic 29 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15 + X ^ 16 + X ^ 17 + X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21 + X ^ 22 + X ^ 23 + X ^ 24 + X ^ 25 + X ^ 26 + X ^ 27 + X ^ 28 := by
  apply verify_cyclotomic (by decide)
  rw [show (29 : ℕ).divisors.erase 29 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_29 :
    ∃ A B : ℤ[X], 4 * cyclotomic 29 ℤ = A^2 - (-1)^((29-1)/2) * (29 : ℤ[X]) * B^2 := by
  refine ⟨2 + X + 8 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - 2 * X ^ 5 + 3 * X ^ 6 + 9 * X ^ 7 + 3 * X ^ 8 - 2 * X ^ 9 + X ^ 10 - 3 * X ^ 11 + 8 * X ^ 12 + X ^ 13 + 2 * X ^ 14, -X - X ^ 3 + X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8 + X ^ 10 - X ^ 11 - X ^ 13, ?_⟩
  rw [phi_29]
  norm_num
  ring

private theorem phi_31 : cyclotomic 31 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15 + X ^ 16 + X ^ 17 + X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21 + X ^ 22 + X ^ 23 + X ^ 24 + X ^ 25 + X ^ 26 + X ^ 27 + X ^ 28 + X ^ 29 + X ^ 30 := by
  apply verify_cyclotomic (by decide)
  rw [show (31 : ℕ).divisors.erase 31 = {1} by decide]
  rw [Finset.prod_singleton,
    cyclotomic_one]
  ring

private theorem identity_31 :
    ∃ A B : ℤ[X], 4 * cyclotomic 31 ℤ = A^2 - (-1)^((31-1)/2) * (31 : ℤ[X]) * B^2 := by
  refine ⟨-2 - X + 7 * X ^ 2 + 11 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 3 * X ^ 6 + 5 * X ^ 7 - 5 * X ^ 8 - 3 * X ^ 9 + 8 * X ^ 10 + 2 * X ^ 11 - 11 * X ^ 12 - 7 * X ^ 13 + X ^ 14 + 2 * X ^ 15, -X - X ^ 2 + X ^ 3 + 2 * X ^ 4 - X ^ 6 + X ^ 7 + X ^ 8 - X ^ 9 + 2 * X ^ 11 + X ^ 12 - X ^ 13 - X ^ 14, ?_⟩
  rw [phi_31]
  norm_num
  ring

private theorem phi_33 : cyclotomic 33 ℤ = 1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 7 + X ^ 9 - X ^ 10 + X ^ 11 - X ^ 13 + X ^ 14 - X ^ 16 + X ^ 17 - X ^ 19 + X ^ 20 := by
  apply verify_cyclotomic (by decide)
  rw [show (33 : ℕ).divisors.erase 33 = {1, 3, 11} by decide]
  rw [Finset.prod_insert (show (1 : ℕ) ∉ ({3, 11} : Finset ℕ) by decide),
    Finset.prod_insert (show (3 : ℕ) ∉ ({11} : Finset ℕ) by decide),
    Finset.prod_singleton,
    cyclotomic_one,
    phi_3,
    phi_11]
  ring

private theorem identity_33 :
    ∃ A B : ℤ[X], 4 * cyclotomic 33 ℤ = A^2 - (-1)^((33-1)/2) * (33 : ℤ[X]) * B^2 := by
  refine ⟨2 - X + 8 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4 + 14 * X ^ 5 + 2 * X ^ 6 + 5 * X ^ 7 + 8 * X ^ 8 - X ^ 9 + 2 * X ^ 10, -X - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 6 - X ^ 7 - X ^ 9, ?_⟩
  rw [phi_33]
  norm_num
  ring

private theorem phi_35 : cyclotomic 35 ℤ = 1 - X + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19 - X ^ 23 + X ^ 24 := by
  apply verify_cyclotomic (by decide)
  rw [show (35 : ℕ).divisors.erase 35 = {1, 5, 7} by decide]
  rw [Finset.prod_insert (show (1 : ℕ) ∉ ({5, 7} : Finset ℕ) by decide),
    Finset.prod_insert (show (5 : ℕ) ∉ ({7} : Finset ℕ) by decide),
    Finset.prod_singleton,
    cyclotomic_one,
    phi_5,
    phi_7]
  ring

private theorem identity_35 :
    ∃ A B : ℤ[X], 4 * cyclotomic 35 ℤ = A^2 - (-1)^((35-1)/2) * (35 : ℤ[X]) * B^2 := by
  refine ⟨2 - X - 9 * X ^ 2 + 13 * X ^ 3 - 5 * X ^ 4 - 13 * X ^ 5 + 24 * X ^ 6 - 13 * X ^ 7 - 5 * X ^ 8 + 13 * X ^ 9 - 9 * X ^ 10 - X ^ 11 + 2 * X ^ 12, X - X ^ 2 - X ^ 3 + 3 * X ^ 4 - 3 * X ^ 5 + 3 * X ^ 7 - 3 * X ^ 8 + X ^ 9 + X ^ 10 - X ^ 11, ?_⟩
  rw [phi_35]
  norm_num
  ring

theorem result : type_of% @OMA.S_mo_131833.main := by
  intro n hn ho hf
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.1 hn
  interval_cases n
  · exact identity_3
  · exact ((by decide : ¬ Odd 4) ho).elim
  · exact identity_5
  · exact ((by decide : ¬ Odd 6) ho).elim
  · exact identity_7
  · exact ((by decide : ¬ Odd 8) ho).elim
  · exact ((Nat.squarefree_iff_prime_squarefree.1 hf) 3 (by decide) (by decide)).elim
  · exact ((by decide : ¬ Odd 10) ho).elim
  · exact identity_11
  · exact ((by decide : ¬ Odd 12) ho).elim
  · exact identity_13
  · exact ((by decide : ¬ Odd 14) ho).elim
  · exact identity_15
  · exact ((by decide : ¬ Odd 16) ho).elim
  · exact identity_17
  · exact ((by decide : ¬ Odd 18) ho).elim
  · exact identity_19
  · exact ((by decide : ¬ Odd 20) ho).elim
  · exact identity_21
  · exact ((by decide : ¬ Odd 22) ho).elim
  · exact identity_23
  · exact ((by decide : ¬ Odd 24) ho).elim
  · exact ((Nat.squarefree_iff_prime_squarefree.1 hf) 5 (by decide) (by decide)).elim
  · exact ((by decide : ¬ Odd 26) ho).elim
  · exact ((Nat.squarefree_iff_prime_squarefree.1 hf) 3 (by decide) (by decide)).elim
  · exact ((by decide : ¬ Odd 28) ho).elim
  · exact identity_29
  · exact ((by decide : ¬ Odd 30) ho).elim
  · exact identity_31
  · exact ((by decide : ¬ Odd 32) ho).elim
  · exact identity_33
  · exact ((by decide : ¬ Odd 34) ho).elim
  · exact identity_35

end OMA.X_mo_131833

theorem OMA.solution : type_of% @OMA.S_mo_131833.main := OMA.X_mo_131833.result
