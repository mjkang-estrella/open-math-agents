import OMAStatements.S_mo_439386
import Mathlib

open OMA.S_mo_439386

theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hH x hx hn g hg
  have hc : x * g = g * x := (Subgroup.mem_centralizer_singleton_iff.mp hg).symm
  have hfix : (MulAut.conj g) x = x := by
    change g * x * g⁻¹ = x
    rw [← hc, mul_assoc, mul_inv_cancel, mul_one]
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  rcases hH g with h | h
  · have hmem : x ∈ H ⊓ conjSub g H := ⟨hx, ⟨x, hx, hfix⟩⟩
    rw [h, Subgroup.mem_bot] at hmem
    exact (hn hmem).elim
  · exact h
