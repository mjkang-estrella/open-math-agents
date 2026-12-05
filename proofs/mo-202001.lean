import OMAStatements.S_mo_202001

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_202001.main := by
  intro M _ vol h f K p hh hf hp hK hmass
  have hf' : AEMeasurable (fun y => ‖f y‖ₑ) vol := hf.enorm
  rw [eLpNorm'_eq_lintegral_enorm]
  rcases eq_or_lt_of_le hp with rfl | hp
  · simp only [div_one, ENNReal.rpow_one]
    calc
      _ ≤ ∫⁻ y, K * ‖f y‖ₑ ∂vol :=
        lintegral_mono fun y => by gcongr; exact hK y
      _ = _ := lintegral_const_mul'' _ hf'
  · let ν := vol.withDensity h
    let q := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have hν : ν Set.univ ≤ 1 := by
      change vol.withDensity h Set.univ ≤ 1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hmass
    have hfν : AEMeasurable (fun y => ‖f y‖ₑ) ν :=
      hf'.mono_ac (withDensity_absolutelyContinuous vol h)
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hfν
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hH
    have hq : (ν Set.univ) ^ (1 / q) ≤ 1 := by
      simpa using ENNReal.rpow_le_rpow hν (one_div_nonneg.mpr hpq.symm.nonneg)
    have hbound : (∫⁻ y, ‖f y‖ₑ ^ p ∂ν) ≤ K * (∫⁻ y, ‖f y‖ₑ ^ p ∂vol) := by
      change (∫⁻ y, ‖f y‖ₑ ^ p ∂(vol.withDensity h)) ≤ _
      rw [lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable (hf'.pow_const _),
        ← lintegral_const_mul'' _ (hf'.pow_const p)]
      refine lintegral_mono fun y => ?_
      simp only [Pi.mul_apply]
      gcongr
      exact hK y
    calc
      _ = ∫⁻ y, ‖f y‖ₑ ∂ν :=
        (lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable hf').symm
      _ ≤ (∫⁻ y, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) * (ν Set.univ) ^ (1 / q) := hH
      _ ≤ (K * (∫⁻ y, ‖f y‖ₑ ^ p ∂vol)) ^ (1 / p) * 1 :=
        mul_le_mul' (ENNReal.rpow_le_rpow hbound (by positivity)) hq
      _ = _ := by rw [mul_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
