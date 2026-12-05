import OMAStatements.S_mo_395961
import Mathlib

open Polynomial OMA.S_mo_395961

theorem OMA.solution : type_of% @OMA.S_mo_395961.main := by
  intro R _ p
  constructor
  · unfold L at *
    simp only [derivative_add, derivative_neg, derivative_mul, derivative_X, one_mul]
    ring
  · simp only [B, derivative_neg, derivative_mul, derivative_X, one_mul]
    ring
