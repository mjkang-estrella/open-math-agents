import OMAStatements.S_mo_44528
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_44528.main := by
  intro H hH _ h
  let p : ℝ := 2 * H
  have hp : 1 < p := by dsimp [p]; linarith
  let d : ℝ := (1 / 4 : ℝ) ^ (1 / (p - 1))
  have hd : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  have hdp : d ^ p = d / 4 := by
    have hh : d ^ (p - 1) = 1 / 4 := by
      dsimp [d]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        show 1 / (p - 1) * (p - 1) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
        Real.rpow_one]
    calc
      d ^ p = d ^ (p - 1 + 1) := by congr 1; ring
      _ = d / 4 := by rw [Real.rpow_add hd, hh, Real.rpow_one]; ring
  have hlower : 1 + d ≤ (1 + d) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + d by linarith) hp.le
  let t : Fin 2 → ℝ := ![1, 1 + d]
  let c : Fin 2 → ℝ := ![1, -1]
  have ht (i : Fin 2) : 0 ≤ t i := by fin_cases i <;> simp [t] <;> linarith
  have hh := h 2 t c ht
  have hm₁ : max (1 : ℝ) (1 + d) = 1 + d := max_eq_right (by linarith)
  have hm₂ : max (1 + d) (1 : ℝ) = 1 + d := max_eq_left (by linarith)
  have ha₁ : |1 + d - 1| = d := by rw [show 1 + d - 1 = d by ring, abs_of_pos hd]
  have ha₂ : |1 - (1 + d)| = d := by rw [show 1 - (1 + d) = -d by ring, abs_neg, abs_of_pos hd]
  change 0 ≤ ∑ i, ∑ j, c i * c j * ((max (t i) (t j) ^ p - |t j - t i| ^ p) / 2) at hh
  norm_num [Fin.sum_univ_two, t, c, hm₁, hm₂, ha₁, ha₂, Real.zero_rpow (show p ≠ 0 by linarith),
    Real.one_rpow, hdp] at hh
  rw [abs_of_pos hd, hdp] at hh
  linarith
