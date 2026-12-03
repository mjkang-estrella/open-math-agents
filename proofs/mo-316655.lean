import OMAStatements.S_mo_316655

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_316655.main := by
  intro X Y f hf
  exact (IsImmersion.isImmersion_iff_exists (f := f)).symm.trans
    ((isImmersion_iff f).trans (and_iff_right hf))
