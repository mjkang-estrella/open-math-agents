import OMAStatements.S_mse_4507749

open scoped ENNReal
open OMA.S_mse_4507749

namespace OMA.X_mse_4507749

private lemma sum_exp_tail (x : ℝ) :
    (∑' n : ℕ, x ^ (n+2) / ((n+2).factorial : ℝ)) = Real.exp x - 1 - x := by
  have h := (NormedSpace.expSeries_div_summable x).sum_add_tsum_nat_add 2
  rw [(NormedSpace.expSeries_div_hasSum_exp x).tsum_eq, ← Real.exp_eq_exp_ℝ] at h
  simp [Finset.sum_range_succ] at h
  linarith

end OMA.X_mse_4507749

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have hz (n : ℕ) : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (n+2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < n+2 by omega))
  have hx (k : ℕ) : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  calc
    (∑' n : ℕ, ENNReal.ofReal (zeta (n+2) / ((n+2).factorial : ℝ))) =
        ∑' n : ℕ, ∑' k : ℕ,
          ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n+2) / ((n+2).factorial : ℝ)) := by
      apply tsum_congr
      intro n
      rw [zeta, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg
        (fun k => by positivity) ((hz n).div_const _)]
      simp only [div_pow, one_pow]
    _ = ∑' k : ℕ, ∑' n : ℕ,
          ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n+2) / ((n+2).factorial : ℝ)) :=
      ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((summable_nat_add_iff 2).mpr (NormedSpace.expSeries_div_summable (1 / ((k : ℝ)+1))))]
      rw [X_mse_4507749.sum_exp_tail]
