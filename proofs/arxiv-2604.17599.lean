import OMAStatements.S_arxiv_2604_17599

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17599.main := by
  intro p q hp hq hpq
  set θ := InnerProductGeometry.angle p q with hθdef
  have hc : Real.cos θ = inner ℝ p q := by
    rw [hθdef, InnerProductGeometry.cos_angle, hp, hq]; simp
  have hsq : dist p q ^ 2 = 2 - 2 * Real.cos θ := by
    rw [dist_eq_norm, norm_sub_sq_real, hp, hq, hc]; ring
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg p q
  have hne : θ ≠ 0 := by
    intro h0
    rw [h0, Real.cos_zero] at hsq
    have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
    exact hpq (dist_eq_zero.1 this)
  have hlt := Real.one_sub_sq_div_two_lt_cos hne
  have h2 : dist p q ^ 2 < θ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hθ0 h2
