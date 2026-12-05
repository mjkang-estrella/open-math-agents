import OMAStatements.S_mo_474694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  open Matrix in
  intro K _ h₂ m A ho hs
  have ht : A.transpose = -A := by
    calc
      A.transpose = (- (A * A)) * A.transpose := by rw [hs,neg_neg,one_mul]
      _ = -(A * (A * A.transpose)) := by rw [neg_mul,mul_assoc]
      _ = -A := by rw [ho,mul_one]
  have hdet : A.det ≠ 0 := by
    have h := congrArg det ho
    rw [det_mul, det_one] at h
    intro hz
    simp [hz] at h
  have hs' := congrArg det ht
  rw [det_transpose, det_neg, Fintype.card_fin] at hs'
  have hp : (-1 : K) ^ m = 1 := by
    apply mul_right_cancel₀ hdet
    simpa using hs'.symm
  apply (neg_one_pow_eq_one_iff_even ?_).mp hp
  intro he
  apply h₂
  calc
    (2 : K) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by rw [he]
    _ = 0 := neg_add_cancel 1
