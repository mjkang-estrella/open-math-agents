import OMAStatements.S_mo_99679

theorem OMA.solution : type_of% @OMA.S_mo_99679.main := by
  intro R S M _ _ _ _ _ _ hflat hfinite
  letI := hflat
  letI := hfinite
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
