import OMAStatements.S_arxiv_2109_13835

open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835.main := by
  intro G _ dilate hdilate γ blowDown hγ scale hscale _ hlim
  let f (n : ℕ) (t : ℝ) := dilate (scale n)⁻¹ (γ (scale n * t))
  have hd (n : ℕ) (x y : ℝ) : dist (f n x) (f n y) = dist x y := by
    change dist (dilate (scale n)⁻¹ (γ (scale n * x))) (dilate (scale n)⁻¹ (γ (scale n * y))) = _
    rw [hdilate _ (inv_pos.mpr (hscale n)), hγ.dist_eq]
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (hscale n), ← mul_assoc,
      inv_mul_cancel₀ (hscale n).ne', one_mul]
  have hf (x : ℝ) : Tendsto (fun n => f n x) atTop (nhds (blowDown x)) :=
    (hlim x x).tendsto_at ⟨le_rfl, le_rfl⟩
  apply Isometry.of_dist_eq
  intro x y
  have h := (hf x).dist (hf y)
  simp only [hd] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
