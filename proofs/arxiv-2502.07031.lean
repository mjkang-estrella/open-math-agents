import OMAStatements.S_arxiv_2502_07031

open Finset OMA.S_arxiv_2502_07031

namespace OMA.X_arxiv_2502_07031

private theorem lower (n : ℕ) : 2 ≤ sylvester n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sylvester]
    have h := Nat.mul_le_mul ih (show 1 ≤ sylvester n - 1 by omega)
    omega

private theorem d2_succ (n : ℕ) : d2 (n+1) = sylvester n * d2 n := by
  simp [d2, sylvester]

private theorem dvd_d2 {n i : ℕ} (hi : i < n) : sylvester i ∣ d2 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [d2_succ]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · exact dvd_mul_right _ _
    · exact (ih h).trans (dvd_mul_left _ _)

private theorem d2_pos (n : ℕ) : 0 < d2 n := by
  have := lower n
  unfold d2
  omega

private theorem sum_d2 (n : ℕ) : ∑ i ∈ range n, d2 n / sylvester i = d2 n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, d2_succ, Nat.mul_div_cancel_left _ (by have := lower n; omega)]
    have hscale : (∑ i ∈ range n, sylvester n * d2 n / sylvester i) =
        sylvester n * ∑ i ∈ range n, d2 n / sylvester i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => Nat.mul_div_assoc _ (dvd_d2 (mem_range.mp hi))
    rw [hscale, ih, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hpos := d2_pos n
    have hd : d2 n + 1 = sylvester n := by unfold d2; have := lower n; omega
    have hle : sylvester n ≤ sylvester n * d2 n := by
      simpa using Nat.mul_le_mul_left (sylvester n) (show 1 ≤ d2 n by omega)
    omega

private theorem quotient_dvd {a b : ℕ} (h : b ∣ a) : a / b ∣ a :=
  ⟨b, (Nat.div_mul_cancel h).symm⟩

end OMA.X_arxiv_2502_07031

open OMA.X_arxiv_2502_07031

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07031.main := by
  constructor
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have h1 : d1 (m+1) = 2 * d2 m := by
      have := lower m
      simp only [d1, d2, Nat.add_one_sub_one]
      omega
    have hdiv1 (i : ℕ) (hi : i < m) : sylvester i ∣ d1 (m+1) :=
      h1 ▸ (dvd_d2 hi).trans (dvd_mul_left _ _)
    refine ⟨fun _ hi => dvd_d2 hi, sum_d2 _, ?_, ?_, ?_, ?_⟩
    · rw [sum_range_succ, sum_range_succ]
      have hsplit :
          (∑ i ∈ range m, w1 (m+1) i) = 2 * ∑ i ∈ range m, d2 m / sylvester i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hil := mem_range.mp hi
        rw [w1, if_pos (by omega), h1, Nat.mul_div_assoc _ (dvd_d2 hil)]
      rw [hsplit, sum_d2, w1, if_neg (by omega), w1, if_neg (by omega), h1]
      have := d2_pos m
      omega
    · intro i _
      unfold w1
      split_ifs with hi
      · exact quotient_dvd (hdiv1 i (by omega))
      · exact one_dvd _
    · rw [sum_range_succ, w2, if_neg (by omega)]
      rw [show (∑ i ∈ range (m+1), w2 (m+1) i) =
          ∑ i ∈ range (m+1), d2 (m+1) / sylvester i from
        sum_congr rfl fun i hi => if_pos (mem_range.mp hi)]
      rw [sum_d2]
      change d2 (m+1) - 1 + 1 = d2 (m+1)
      exact Nat.sub_add_cancel (d2_pos (m+1))
    · intro i _
      unfold w2
      split_ifs with hi
      · exact quotient_dvd (dvd_d2 hi)
      · exact one_dvd _
  · decide
