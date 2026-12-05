import OMAStatements.S_mo_324440

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_324440.main := by
  intro F hF
  have : ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal ((F x) ^ 2) ∂volume = ∫⁻ x in Set.Ici (1 : ℝ), 1 ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ici
    intro x hx
    simp only
    rw [hF x hx]; simp
  rw [this, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ici]
