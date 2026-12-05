import OMAStatements.S_arxiv_2608_09327

open OMA.S_arxiv_2608_09327 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hconc : ConcaveOn ℝ Set.univ (margin (d := d)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [margin, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    have h1 : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
      calc ‖a • x.1 + b • y.1‖ ≤ ‖a • x.1‖ + ‖b • y.1‖ := norm_add_le _ _
        _ = a * ‖x.1‖ + b * ‖y.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  refine ⟨hconc, ?_, ?_⟩
  · have hc1 : Continuous fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => U.1 0 := by fun_prop
    have hc2 : Continuous (margin (d := d)) := by unfold margin; fun_prop
    exact (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with h | h
      · subst h; simp at hab; subst hab; simpa using hy1
      · nlinarith [mul_pos h hx1, mul_nonneg hb hy1.le]
    · have := hconc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at this
      rcases eq_or_lt_of_le ha with h | h
      · subst h; simp at hab; subst hab; simpa using hy2
      · nlinarith [mul_pos h hx2, mul_nonneg hb hy2.le]
