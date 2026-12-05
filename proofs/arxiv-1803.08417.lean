import OMAStatements.S_arxiv_1803_08417

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08417.main := by
  intro A R G _ _ _ _ _ _ _ _ _
  let S := FixedPoints.subalgebra A R G
  have : Algebra.IsInvariant S R G :=
    ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have : Algebra.IsIntegral S R := Algebra.IsInvariant.isIntegral S R G
  have : Algebra.FiniteType S R := Algebra.FiniteType.of_restrictScalars_finiteType A S R
  exact Algebra.IsIntegral.finite
