import OMAStatements.S_arxiv_2510_20533

open OMA.S_arxiv_2510_20533 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_20533.main := by
  have hf {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
      curvatureFactor z = 1 / (1 + Real.sqrt (1-z)) := by
    unfold curvatureFactor
    apply (div_eq_div_iff hz.1.ne' (by positivity)).mpr
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hz.2.le)]
  have hb {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 0 < curvatureFactor z ∧ curvatureFactor z < 1 := by
    rw [hf hz]
    have hs := Real.sqrt_pos.2 (sub_pos.mpr hz.2)
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨?_, fun z hz => hb hz, ?_⟩
  · intro x hx y hy hxy
    rw [hf hx, hf hy]
    apply one_div_lt_one_div_of_lt (by positivity)
    have h := Real.sqrt_lt_sqrt (sub_nonneg.mpr hy.2.le) (show 1-y < 1-x by linarith)
    linarith
  · intro L R κ hL hR hκ h
    have hz x (hx : x ∈ Icc 0 L) : (κ x * R)^2 ∈ Ioo (0:ℝ) 1 := by
      obtain ⟨hp,hl⟩ := h x hx
      rw [← sq_abs]
      exact ⟨by positivity, by nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 1+|κ x*R| by positivity)]⟩
    have hcont : ContinuousOn (fun x => curvatureFactor ((κ x*R)^2)) (Icc 0 L) := by
      unfold curvatureFactor
      fun_prop (disch := intro x hx; exact (hz x hx).1.ne')
    have hi := intervalIntegral.integral_mono_on (μ := volume) hL.le
      (hcont.intervalIntegrable_of_Icc hL.le) (g := fun _ => (1:ℝ)) (intervalIntegrable_const)
      (fun x hx => (hb (hz x hx)).2.le)
    simp at hi
    calc
      _ ≤ (2 * Real.pi * R^2 / L^2) * L := by gcongr
      _ = _ := by field_simp
