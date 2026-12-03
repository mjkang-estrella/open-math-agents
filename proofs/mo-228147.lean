import OMAStatements.S_mo_228147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  rw [show (r ^ 3 * y) ^ 2 = r ^ 6 * y ^ 2 by ring,
    show (r ^ 2 * x) ^ 3 + (r ^ 2) ^ 2 * b * (r ^ 2 * x) + (r ^ 2) ^ 3 * c =
      r ^ 6 * (x ^ 3 + b * x + c) by ring]
  exact mul_right_inj' (pow_ne_zero 6 hr)
