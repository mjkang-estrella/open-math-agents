import OMAStatements.S_mo_142323

open MeasureTheory OMA.S_mo_142323

private theorem diracDistance (x y : ℝ) :
    W1 (Measure.dirac x) (Measure.dirac y) = dist x y := by
  unfold W1
  have h (r : ℝ) (hr : ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ z, g z ∂Measure.dirac x) - (∫ z, g z ∂Measure.dirac y)|) : r ≤ dist x y := by
    obtain ⟨g, hg, rfl⟩ := hr
    rw [integral_dirac, integral_dirac, ← Real.dist_eq]
    simpa using hg.dist_le_mul x y
  have hm : dist x y ∈ {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ z, g z ∂Measure.dirac x) - (∫ z, g z ∂Measure.dirac y)|} := by
    refine ⟨id, LipschitzWith.id, ?_⟩
    rw [integral_dirac, integral_dirac, Real.dist_eq]
    rfl
  exact le_antisymm (csSup_le ⟨_, hm⟩ h) (le_csSup ⟨_, h⟩ hm)

theorem OMA.solution : type_of% @OMA.S_mo_142323.main := by
  intro M κ hM hκ hκ'
  let e := (1 - κ) * M / 2
  have he : 0 < e := by dsimp [e]; positivity
  let f (x : ℝ) := if x = e then e else 0
  let m (x : ℝ) := Measure.dirac (f x)
  have h₀ : f 0 = 0 := by simp [f, ne_of_lt he]
  have h₁ : f e = e := by simp [f]
  refine ⟨m, fun _ => inferInstance, ?_, Measure.dirac 0, Measure.dirac e,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    change κ ≤ 1 - W1 (Measure.dirac (f x)) (Measure.dirac (f y)) / dist x y
    rw [diracDistance]
    have hD : 0 < dist x y := hM.trans_le hxy
    have hf : dist (f x) (f y) ≤ e := by
      rw [Real.dist_eq]
      by_cases hx : x = e <;> by_cases hy : y = e <;>
        simp [f, hx, hy, abs_of_nonneg he.le, he.le]
    have hdo : dist (f x) (f y) / dist x y ≤ 1 - κ := by
      apply (div_le_iff₀ hD).2
      refine hf.trans ?_
      calc
        e ≤ (1 - κ) * M := by dsimp [e]; nlinarith
        _ ≤ (1 - κ) * dist x y := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hκ'.le)
    linarith
  · intro A _
    rw [lintegral_dirac]
    simp [m, h₀]
  · intro A _
    rw [lintegral_dirac]
    simp [m, h₁]
  · intro h
    have h' := congrArg (fun μ : Measure ℝ => μ {0}) h
    simp [Measure.dirac_apply', he.ne'] at h'
  · rw [diracDistance, Real.dist_eq]
    simp [he.ne']
