import OMAStatements.S_arxiv_2312_14875

open Filter Topology
open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main := by
  intro n G
  constructor
  · intro hl
    have h : Tendsto (fun k : ℕ => ‖G^k‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hl
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const (by norm_num : (0:ℝ) < 1))).exists
    have ht : spectralRadius ℂ (G^k) < 1 :=
      (spectrum.spectralRadius_le_nnnorm (G^k)).trans_lt (by exact_mod_cast hk')
    by_contra he
    have hr : 1 ≤ (spectralRadius ℂ G)^k := one_le_pow₀ (le_of_not_gt he)
    exact ht.not_ge (hr.trans (spectrum.spectralRadius_pow_le G k hk.ne'))
  · intro h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    obtain ⟨r,hr₁,hr₂⟩ := exists_between h
    have ht : r ≠ ⊤ := (hr₂.trans ENNReal.one_lt_top).ne
    have hr : 0 ≤ r.toReal := ENNReal.toReal_nonneg
    have hr' : r.toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hr₂
    have hrpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
      (.of_forall fun k => norm_nonneg (G^k)) ?_
    filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius G).eventually_lt_const hr₁,
      eventually_gt_atTop (0 : ℕ)] with k hk hk'
    rw [← ENNReal.ofReal_toReal ht] at hk
    have hk₂ := (ENNReal.ofReal_lt_ofReal_iff'.mp hk).1
    have hkk : (k : ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
    have e := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (G^k)) _) hk₂.le (by positivity : (0:ℝ) ≤ k)
    rw [← Real.rpow_mul (norm_nonneg (G^k)), one_div_mul_cancel hkk, Real.rpow_one, Real.rpow_natCast] at e
    exact e
