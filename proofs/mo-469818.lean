import OMAStatements.S_mo_469818
import Mathlib

namespace OMA.X_mo_469818

open Matrix

private theorem det_conj {n : ℕ} (U P : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (Uᴴ * P * U).det = P.det := by
  have h := congrArg det (Matrix.mem_unitaryGroup_iff'.1 hU)
  change (Uᴴ * U).det = _ at h
  simp only [det_mul, det_one] at h
  simp only [det_mul]
  calc
    Uᴴ.det * P.det * U.det = (Uᴴ.det * U.det) * P.det := by ring
    _ = _ := by rw [h, one_mul]

theorem result : type_of% @OMA.S_mo_469818.main := by
  constructor
  · intro n hn P hP U₁ h₁ U₂ h₂ hz
    have he := congrArg det (eq_neg_of_add_eq_zero_right hz)
    rw [det_conj _ _ h₂, det_neg, det_conj _ _ h₁, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at he
    exact hP (by linear_combination (1/2 : ℂ) * he)
  · intro U₁ h₁ U₂ h₂ h
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]
    have hXZ : X * Z = Y := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [X,Z,Y,Matrix.mul_apply,Fin.sum_univ_two]
    let C₁ (A : Matrix (Fin 2) (Fin 2) ℂ) := U₁ᴴ * A * U₁
    let C₂ (A : Matrix (Fin 2) (Fin 2) ℂ) := U₂ᴴ * A * U₂
    have hmul (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
        (A B : Matrix (Fin 2) (Fin 2) ℂ) :
        Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
      have he : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, he, one_mul]
    have hx : C₁ X = -C₂ X := eq_neg_of_add_eq_zero_left (h X (by simp [X]))
    have hz : C₁ Z = -C₂ Z := eq_neg_of_add_eq_zero_left (h Z (by simp [Z]))
    have hy : C₁ Y + C₂ Y = 0 := h Y (by simp [Y])
    have he : C₁ Y = C₂ Y := by
      rw [← hXZ]
      change U₁ᴴ * (X*Z) * U₁ = U₂ᴴ * (X*Z) * U₂
      rw [hmul _ h₁, hmul _ h₂]
      change C₁ X * C₁ Z = C₂ X * C₂ Z
      rw [hx, hz, neg_mul_neg]
    have hzero : C₁ Y = 0 := by
      rw [← he] at hy
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hy
      simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
      linear_combination (1/2 : ℂ) * hij
    have hd := det_conj U₁ Y h₁
    change (C₁ Y).det = _ at hd
    rw [hzero] at hd
    norm_num [Y, det_fin_two] at hd

end OMA.X_mo_469818

theorem OMA.solution : type_of% @OMA.S_mo_469818.main := OMA.X_mo_469818.result
