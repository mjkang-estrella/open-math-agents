import OMAStatements.S_arxiv_2201_04832

open MeasureTheory Set

open OMA.S_arxiv_2201_04832 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04832.main := by
  intro f b y α₀ hy hα₀ hfpos hfmono hb hint
  have hr : ∀ x ∈ Ioo 0 y, 0 < f x / f y ∧ f x / f y ≤ 1 := by
    intro x hx
    have hxp : 0 < f x := hfpos x hx.1
    have hyp : 0 < f y := hfpos y hy
    refine ⟨div_pos hxp hyp, (div_le_one hyp).mpr ?_⟩
    exact hfmono (mem_Ioi.mpr hx.1) (mem_Ioi.mpr hy) hx.2.le
  refine ⟨?_, ?_⟩
  · intro α1 h1 α2 h2 hle
    unfold normalizedMoment
    apply setIntegral_mono_on (hint α2 h2) (hint α1 h1) measurableSet_Ioo
    intro x hx
    unfold momentDensity
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (hr x hx).1 (hr x hx).2 hle) (hb x hx)
  · refine ⟨convex_Ioi _, ?_⟩
    intro α1 h1 α2 h2 a c ha hc hac
    have hmem : a • α1 + c • α2 ∈ Ioi α₀ := (convex_Ioi α₀) h1 h2 ha hc hac
    unfold normalizedMoment
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint α1 h1).const_mul a) ((hint α2 h2).const_mul c)]
    apply setIntegral_mono_on (hint _ hmem)
      (((hint α1 h1).const_mul a).add ((hint α2 h2).const_mul c)) measurableSet_Ioo
    intro x hx
    unfold momentDensity
    obtain ⟨hr0, hr1⟩ := hr x hx
    set r := f x / f y
    have key : r ^ (a * α1 + c * α2) ≤ a * r ^ α1 + c * r ^ α2 := by
      rw [Real.rpow_add hr0, mul_comm a α1, mul_comm c α2, Real.rpow_mul hr0.le,
        Real.rpow_mul hr0.le]
      exact Real.geom_mean_le_arith_mean2_weighted ha hc (Real.rpow_nonneg hr0.le _)
        (Real.rpow_nonneg hr0.le _) hac
    have hbx := hb x hx
    simp only [Pi.add_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_right key hbx
    linarith
