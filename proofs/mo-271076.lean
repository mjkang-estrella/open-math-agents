import OMAStatements.S_mo_271076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271076.main := by
  intro n
  exact catalan_eq_centralBinom_div n
