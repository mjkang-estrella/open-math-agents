import OMAStatements.S_mo_164689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164689.main := by
  intro q a hq ha N
  exact Nat.forall_exists_prime_gt_and_modEq N hq.ne' ha
