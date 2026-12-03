import OMAStatements.S_mo_217402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn he
  exact (hq.mul_left hn).isUnit_of_dvd' ⟨m, by rw [he, mul_comm]⟩ dvd_rfl
