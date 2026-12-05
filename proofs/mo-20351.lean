import OMAStatements.S_mo_20351

open OMA.S_mo_20351

theorem OMA.solution : type_of% @OMA.S_mo_20351.main := by
  intro E _ _ _ π hp
  obtain ⟨x, hx⟩ := hp (ContinuousMap.const (dualUnitBall E) (1 : ℝ))
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (-x)
  let a : dualUnitBall E := ⟨g.toWeakDual, by
    change dist g 0 ≤ 1
    simpa only [dist_zero_right] using hg⟩
  have hga : g x = -‖x‖ := by
    simpa [map_neg, norm_neg, neg_eq_iff_eq_neg] using hgx
  have hval : ((π - canonicalEmbedding E) x) a = 1 + ‖x‖ := by
    change (π x) a - g x = _
    rw [hx, hga]
    change 1 - -‖x‖ = _
    ring
  have hn := ((π - canonicalEmbedding E) x).norm_coe_le_norm a
  rw [hval, Real.norm_of_nonneg (by positivity)] at hn
  have hb := hn.trans ((π - canonicalEmbedding E).le_opNorm x)
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right h (norm_nonneg x)
  linarith
