import OMAStatements.S_mo_350643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350643.main := by
  intro X _ _ _ hX A hA hnegative
  have hzero : (0 : ℂ) ∈ spectrum ℂ A := (spectrum.zero_mem_iff ℂ).mpr (by
    rintro ⟨u, rfl⟩
    apply hX
    apply isCompactOperator_id_iff_finiteDimensional.mp
    have hcomp : IsCompactOperator ((↑(u⁻¹) : X →L[ℂ] X) * (↑u : X →L[ℂ] X)) :=
      hA.clm_comp _
    convert hcomp using 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rfl)
  have hbdd : BddAbove (Complex.re '' spectrum ℂ A) :=
    ((spectrum.isCompact A).image Complex.continuous_re).bddAbove
  have hmem : (0 : ℝ) ∈ Complex.re '' spectrum ℂ A := ⟨0, hzero, by simp⟩
  exact (hnegative.not_ge (le_csSup hbdd hmem)).elim
