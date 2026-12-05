import OMAStatements.S_arxiv_2609_02795

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02795.main := by
  intro h hc _ hpos
  let c := h (0,0)
  have hc0 : 0 < c := hpos
  obtain ⟨r,hr,hrb⟩ := Metric.continuousAt_iff.mp (hc.continuous.continuousAt (x := (0,0))) (c/2) (by positivity)
  let δ := min 1 (r/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have localBound (x t : ℝ) (hx : |x| ≤ δ) (ht : |t| ≤ δ) : c/2 ≤ h (x,t) ∧ h (x,t) ≤ 2*c := by
    have hb := hrb (x := (x,t)) (by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      have hd : δ ≤ r/2 := min_le_right _ _
      constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hb
    dsimp [c] at *
    constructor <;> linarith
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro x s hx hs
  refine ⟨localBound _ _ hx hs,?_,?_⟩
  · apply (le_abs_self _).trans
    have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := fun t => x * h (x,t)) (C := 2*c*|x|) (by
        intro t ht
        have ht' : |t| ≤ δ := by
          rcases le_total 0 s with h | h
          · rw [Set.uIoc_of_le h] at ht
            rw [abs_of_nonneg ht.1.le]
            exact ht.2.trans ((le_abs_self _).trans hs)
          · rw [Set.uIoc_of_ge h] at ht
            rw [abs_of_nonpos ht.2,abs_of_nonpos h] at *
            linarith [ht.1]
        obtain ⟨hl,hu⟩ := localBound x t hx ht'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0≤h (x,t)),mul_comm]
        exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    simpa [OMA.S_arxiv_2609_02795.H₁,Real.norm_eq_abs] using h'
  · have cont : Continuous (fun t : ℝ => t * h (x,t)) :=
      continuous_id.mul (hc.continuous.comp (continuous_const.prodMk continuous_id))
    have int (k a b : ℝ) : (∫ t in a..b, t*k) = ((b^2-a^2)/2)*k := by
      rw [intervalIntegral.integral_mul_const,integral_id]
    have lin (k : ℝ) : Continuous (fun t : ℝ => t*k) := continuous_id.mul continuous_const
    unfold OMA.S_arxiv_2609_02795.H₂
    rcases le_total 0 s with h | h
    · have hb (t : ℝ) (ht : t ∈ Icc 0 s) := localBound x t hx (by
        rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self _).trans hs))
      have lo := intervalIntegral.integral_mono_on h ((lin (c/2)).intervalIntegrable (μ := volume) _ _) (cont.intervalIntegrable (μ := volume) _ _)
        (fun t ht => mul_le_mul_of_nonneg_left (hb t ht).1 ht.1)
      have up := intervalIntegral.integral_mono_on h (cont.intervalIntegrable (μ := volume) _ _) ((lin (2*c)).intervalIntegrable (μ := volume) _ _)
        (fun t ht => mul_le_mul_of_nonneg_left (hb t ht).2 ht.1)
      rw [int] at lo up
      dsimp [c] at *
      constructor <;> nlinarith
    · have hb (t : ℝ) (ht : t ∈ Icc s 0) := localBound x t hx (by
        rw [abs_of_nonpos ht.2]; rw [abs_of_nonpos h] at hs; linarith [ht.1])
      have lo := intervalIntegral.integral_mono_on h (cont.intervalIntegrable (μ := volume) _ _) ((lin (c/2)).intervalIntegrable (μ := volume) _ _)
        (fun t ht => mul_le_mul_of_nonpos_left (hb t ht).1 ht.2)
      have up := intervalIntegral.integral_mono_on h ((lin (2*c)).intervalIntegrable (μ := volume) _ _) (cont.intervalIntegrable (μ := volume) _ _)
        (fun t ht => mul_le_mul_of_nonpos_left (hb t ht).2 ht.2)
      rw [int] at lo up
      rw [intervalIntegral.integral_symm]
      dsimp [c] at *
      constructor <;> nlinarith
