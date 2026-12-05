import OMAStatements.S_mo_181400

open OMA.S_mo_181400 MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_181400.main := by
  intro V H _ _ _ _ _ _ i hd
  refine ⟨?_, i.isometry_iff_adjoint_comp_self.symm, ?_⟩
  · intro u du
    simp only [weakTimeDerivative, ContinuousLinearMap.comp_apply, adjoint_inner_left]
  · intro hns
    by_contra! h
    have hi : Isometry i :=
      i.isometry_iff_adjoint_comp_self.mpr (i.inner_map_map_iff_adjoint_comp_self.mp h)
    apply hns
    intro y
    have hy : y ∈ closure (Set.range i) := hd y
    rw [hi.isClosedEmbedding.isClosed_range.closure_eq] at hy
    exact hy
