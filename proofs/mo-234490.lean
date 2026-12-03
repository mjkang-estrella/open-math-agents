import OMAStatements.S_mo_234490

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH h1 h2
  have hd := (((hasDerivAt_id v).rpow_const (p := θ) (Or.inl hv.ne')).const_mul A).mul hH.hasDerivAt
  have e2 := hd.deriv.symm.trans h2
  simp only [id, one_mul] at e2
  have hvθ : v ^ θ = v ^ (θ - 1) * v := by
    rw [← Real.rpow_add_one hv.ne']; ring_nf
  rw [hvθ] at h1 e2
  linear_combination (-(v * deriv H v) - θ * H v) * h1 + v * H v * e2
