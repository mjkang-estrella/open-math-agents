import OMAStatements.S_arxiv_2608_18402

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P hP β c r hsym hmass
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => (2 : ℝ) • β - x
  let B := Metric.closedBall c r
  have hT : Measurable T := measurable_const.sub measurable_id
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBc : P (T ⁻¹' B) = P B := by
    rw [← Measure.map_apply hT hB]
    exact congrArg (fun μ => μ B) hsym
  by_contra! hn
  have hd : Disjoint B (T ⁻¹' B) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have h₁ : ‖x - c‖ ≤ r := by simpa only [dist_eq_norm] using (show dist x c ≤ r from hx)
    have h₂ : ‖T x - c‖ ≤ r := by simpa only [dist_eq_norm] using (show dist (T x) c ≤ r from hx')
    have he : (c - x) + (c - T x) = (2 : ℝ) • (c - β) := by dsimp [T]; module
    have hh := norm_add_le (c - x) (c - T x)
    rw [he, norm_smul, norm_sub_rev c x, norm_sub_rev c (T x)] at hh
    norm_num at hh
    linarith
  have hbnd : P (B ∪ T ⁻¹' B) ≤ 1 := by
    simpa using (measure_mono (subset_univ (B ∪ T ⁻¹' B)) : P (B ∪ T ⁻¹' B) ≤ P univ)
  rw [measure_union hd (hT hB), hBc] at hbnd
  have hfin : P B ≠ ⊤ := measure_ne_top P B
  have hp := ENNReal.toReal_mono (by norm_num : (1 : ENNReal) ≠ ⊤) hbnd
  have hhalf := (ENNReal.toReal_lt_toReal (by norm_num : (1 : ENNReal) / 2 ≠ ⊤) hfin).mpr hmass
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at hp
  norm_num [ENNReal.toReal_div] at hhalf
  linarith
