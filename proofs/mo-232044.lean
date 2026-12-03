import OMAStatements.S_mo_232044

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  let Q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let T := CochainComplex.mappingCone.triangleh f
  have ht : T ∈ distTriang _ := HomotopyCategory.mappingCone_triangleh_distinguished f
  change (∃ e : HomotopyEquiv C D, e.hom = f) ↔
    Nonempty (Homotopy (𝟙 (CochainComplex.mappingCone f)) 0)
  calc
    _ ↔ IsIso (Q.map f) :=
      (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences f).symm
    _ ↔ IsZero (Q.obj (CochainComplex.mappingCone f)) := (Triangle.isZero₃_iff_isIso₁ T ht).symm
    _ ↔ _ := by
      rw [IsZero.iff_id_eq_zero, ← Q.map_id]
      exact HomotopyCategory.quotient_map_eq_zero_iff _
