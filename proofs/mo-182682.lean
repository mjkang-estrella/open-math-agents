import OMAStatements.S_mo_182682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182682.main := by
  intro f f' a b hab hc hfab hd
  exact exists_hasDerivAt_eq_zero hab hc hfab hd
