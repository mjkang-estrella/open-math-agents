import OMAStatements.S_arxiv_2309_10466

open OMA.S_arxiv_2309_10466 ContinuousMap in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_10466.main := by
  have hz : edgeBoundary.range = ⊥ := by
    rw [LinearMap.range_eq_bot]
    ext x
    simp [edgeBoundary, edgeRestriction]
  let E : IntervalH0 ≃ₗ[ℤ] ℤ := (edgeBoundary.range.quotEquivOfEqBot hz).trans LinearEquiv.prodUnique
  refine ⟨?_, ⟨E⟩, ?_⟩
  · refine ⟨{ toFun := ContinuousMap.const _ 1
              invFun := ContinuousMap.const _ PUnit.unit
              left_inv := ?_
              right_inv := ?_ }, fun _ => rfl⟩
    · exact Homotopic.refl _
    · refine ⟨{ toFun := fun p => max (unitInterval.symm p.1) p.2
                continuous_toFun := by fun_prop
                map_zero_left := ?_
                map_one_left := ?_ }⟩
      · intro x; simp [show x ≤ 1 from x.2.2]
      · intro x; simp
  · intro hs
    obtain ⟨u,hu⟩ := hs (E.symm 1)
    have h : u = 0 := Subsingleton.elim _ _
    rw [h, map_zero] at hu
    have := congrArg E hu
    simpa using this
