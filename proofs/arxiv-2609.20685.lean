import OMAStatements.S_arxiv_2609_20685

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20685.main := by
  intro N hN s ω hs hω u v hu hv
  let a (i : Fin N) := s i / (ω ^ 2 - s i ^ 2)
  have hω₀ : 0 < ω := (hs ⟨0, hN⟩).trans_lt (hω ⟨0, hN⟩)
  have hd (i : Fin N) : 0 < ω ^ 2 - s i ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr (hω i)) (show 0 < ω + s i by linarith [hs i])]
  rw [norm_mul, norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg N)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hinner : ‖inner ℂ (u i) (v i)‖ ≤ 1 := by
    simpa [hu.norm_eq_one i, hv.norm_eq_one i] using
      (norm_inner_le_norm (𝕜 := ℂ) (u i) (v i))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hs i) (hd i).le)]
  exact (mul_le_of_le_one_right (div_nonneg (hs i) (hd i).le) hinner).trans
    (div_le_div_of_nonneg_right (hω i).le (hd i).le)
