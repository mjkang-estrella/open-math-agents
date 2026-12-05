import OMAStatements.S_arxiv_2601_07453

open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_07453.main := by
  intro d a ha ξ
  let b : ℂ := (a : ℂ) * (Real.pi : ℂ)
  have hb : 0 < b.re := by
    simpa [b, Complex.mul_re] using mul_pos ha Real.pi_pos
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hα : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hfirst : (Real.pi : ℂ) / b = (a : ℂ)⁻¹ := by
    dsimp [b]
    field_simp
  have harg : Complex.arg (a : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha.le]
    exact Real.pi_ne_zero.symm
  have he (x : EuclideanSpace ℝ (Fin d)) :
      -(Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / b = -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 / (a : ℂ) := by
    dsimp [b]
    field_simp
  have hneg : -(a : ℂ) * (Real.pi : ℂ) = -b := by simp [b]
  simp only [hneg]
  rw [fourier_gaussian_innerProductSpace hb, finrank_euclideanSpace_fin, hfirst,
    Complex.inv_cpow _ _ harg, he, one_div]
