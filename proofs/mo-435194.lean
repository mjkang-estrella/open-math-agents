import OMAStatements.S_mo_435194

open Set Metric Module
theorem OMA.solution : type_of% @OMA.S_mo_435194.main := by
  intro n H _ _ ρ _
  let d := Module.finrank ℝ ρ.invariants
  let e : ρ.invariants ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ ρ.invariants).equivFun.toContinuousLinearEquiv
  let B := closedBall (0 : ρ.invariants) 1
  let S := e '' B
  have compact : IsCompact S := (isCompact_closedBall _ _).image e.continuous
  have convex : Convex ℝ S := (convex_closedBall (0 : ρ.invariants) 1).linear_image e.toLinearMap
  have int : (interior S).Nonempty := by
    rw [show S=e.toHomeomorph '' B from rfl,←e.toHomeomorph.image_interior]
    exact ⟨_,0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one),rfl⟩
  obtain ⟨g,_,himage,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex int compact.isBounded
  rw [compact.isClosed.closure_eq] at himage
  refine ⟨d,?_,⟨(e.toHomeomorph.image B).trans ((g.image S).trans (Homeomorph.setCongr himage))⟩⟩
  exact (FDRep.average_char_eq_finrank_invariants (FDRep.of ρ)).symm
