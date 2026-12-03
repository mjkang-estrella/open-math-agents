import OMAStatements.S_arxiv_2605_16906
import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal
open OMA.S_arxiv_2605_16906

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbdd x y hxy s hs
  set Δ := sSup (neighborDistances adj f) with hΔ
  have hΔ0 : 0 ≤ Δ := le_csSup hbdd (Set.mem_insert 0 _)
  have hxyΔ : l1Dist (f x) (f y) ≤ Δ :=
    le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨x, y, hxy, rfl⟩)
  have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
  rcases eq_or_lt_of_le hΔ0 with h0 | hpos
  · -- zero sensitivity: f x = f y
    have hfe : f x = f y := by
      have hz : l1Dist (f x) (f y) = 0 := le_antisymm (h0 ▸ hxyΔ) (Finset.sum_nonneg fun i _ => abs_nonneg _)
      unfold l1Dist at hz
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp hz i (Finset.mem_univ _)
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    rw [hfe]
    exact le_mul_of_one_le_left zero_le hexp
  · set b := Δ / ε with hb
    have hb0 : 0 < b := div_pos hpos hε
    have hΔb : Δ / b = ε := by rw [hb]; field_simp
    unfold laplaceRelease
    rw [if_neg hb0.ne', if_neg hb0.ne', withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    unfold laplaceDensity
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    apply ENNReal.ofReal_le_ofReal
    have htri : l1Dist z (f y) ≤ l1Dist z (f x) + l1Dist (f x) (f y) := by
      unfold l1Dist
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
    have h1 : -l1Dist z (f x) / b ≤ ε + -l1Dist z (f y) / b := by
      have k1 : (l1Dist z (f y) - l1Dist z (f x)) / b ≤ Δ / b :=
        div_le_div_of_nonneg_right (by linarith) hb0.le
      have k2 : -l1Dist z (f x) / b = (l1Dist z (f y) - l1Dist z (f x)) / b + -l1Dist z (f y) / b := by
        ring
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_add] at h2
    have hc : 0 ≤ (2 * b)⁻¹ ^ d := by positivity
    calc (2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f x) / b)
        ≤ (2 * b)⁻¹ ^ d * (Real.exp ε * Real.exp (-l1Dist z (f y) / b)) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = Real.exp ε * ((2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f y) / b)) := by ring
