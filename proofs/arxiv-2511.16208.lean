import OMAStatements.S_arxiv_2511_16208
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16208.main := by
  intro Ω _ μ Y hY a ha haT p hp
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg' ha haT)]
  refine lintegral_mono fun ω => ?_
  by_cases h : a ≤ Y ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | a ≤ Y ω} from h)]
    have hY0 : 0 < Y ω := lt_of_lt_of_le ha h
    have hapos : 0 < a ^ (1 - p) := ENNReal.rpow_pos ha haT
    by_cases hT : Y ω = ⊤
    · rw [hT, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top hapos.ne']
    · have hA0 : a ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos ha haT).ne'
      have hAT : a ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) haT
      have e1 : a ^ (1 - p) = (a ^ (p - 1))⁻¹ := by
        rw [← ENNReal.rpow_neg]; congr 1; ring
      have e2 : Y ω ^ p = Y ω ^ (p - 1) * Y ω := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ hY0.ne' hT, ENNReal.rpow_one]
      calc Y ω = (a ^ (p - 1))⁻¹ * (a ^ (p - 1) * Y ω) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAT, one_mul]
        _ ≤ (a ^ (p - 1))⁻¹ * (Y ω ^ (p - 1) * Y ω) := by
            gcongr
        _ = a ^ (1 - p) * Y ω ^ p := by rw [e1, e2]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | a ≤ Y ω} from h)]; exact zero_le
