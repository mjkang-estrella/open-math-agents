import OMAStatements.S_mo_370427

theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Polynomial.IsRoot.dvd_coeff_zero hx, hx⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
