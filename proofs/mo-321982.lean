import OMAStatements.S_mo_321982
import Mathlib.Topology.Separation.NotNormal

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_321982.main := by
  intro X _ _ _ hh D hD _
  apply le_aleph0_iff_set_countable.mp
  by_contra! hn
  have hD' : aleph 1 ≤ Cardinal.mk D := aleph_one_le_iff.mpr hn
  have hlarge := power_le_power_left (two_ne_zero : (2 : Cardinal) ≠ 0) hD'
  have hsmall := hD.two_pow_mk_lt_continuum
  rw [← two_power_aleph0] at hsmall
  exact (not_lt_of_ge (hlarge.trans hsmall)) hh
