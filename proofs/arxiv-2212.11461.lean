import OMAStatements.S_arxiv_2212_11461

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11461.main := by
  intro d _
  let n := d - 3
  let f (x : ℝ) := Real.cos x * Real.sin x ^ n
  let g (x : ℝ) := Real.cos x ^ 2 * Real.sin x ^ n
  let F (x : ℝ) := Real.sin x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hF (x : ℝ) : HasDerivAt F (f x) x := by
    have hd := ((Real.hasDerivAt_sin x).pow (n + 1)).div_const (((n + 1 : ℕ) : ℝ))
    change HasDerivAt (fun t : ℝ => Real.sin t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) _ x at hd
    convert hd using 1 <;> first | rfl | (dsimp [f]; simp <;> field_simp <;> ring)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hzero : (∫ x in (0 : ℝ)..Real.pi, f x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)]
    simp [F]
  have hhalf : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hp : 0 < ∫ x in (0 : ℝ)..(Real.pi / 2), g x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _) (fun x hx => ?_)
      (by positivity)
    have hs := Real.sin_pos_of_mem_Ioo ⟨hx.1, hx.2.trans hhalf⟩
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    dsimp [g]
    positivity
  have hnon : 0 ≤ ∫ x in (Real.pi / 2)..Real.pi, g x := by
    apply intervalIntegral.integral_nonneg hhalf.le
    intro x hx
    have hs := Real.sin_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    exact mul_nonneg (sq_nonneg _) (pow_nonneg hs _)
  have hpos : 0 < ∫ x in (0 : ℝ)..Real.pi, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 (Real.pi / 2)) (hg.intervalIntegrable (Real.pi / 2) Real.pi)]
    linarith
  refine ⟨hzero, ?_⟩
  simp_rw [show ∀ x : ℝ, Real.cos x * Real.sin x ^ (d - 3) * (1 - Real.cos x) = f x - g x
    from fun x => by dsimp [f,g,n]; ring]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), hzero]
  linarith
