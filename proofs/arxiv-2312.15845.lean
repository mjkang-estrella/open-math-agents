import OMAStatements.S_arxiv_2312_15845

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  intro T
  let a (t : ℕ) := ((t : ℝ)+4)^2*(1/4 : ℝ)^t
  have ha (t : ℕ) : a (t+1) ≤ a t*(1/2) := by
    have h : ((t : ℝ)+5)^2 ≤ 2*((t : ℝ)+4)^2 := by
      nlinarith [sq_nonneg (t : ℝ), Nat.cast_nonneg (α := ℝ) t]
    have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) t)
    dsimp [a]
    push_cast
    rw [pow_succ]
    rw [show (t : ℝ) + 1 + 4 = (t : ℝ) + 5 by ring]
    calc
      _ = (((t : ℝ)+5)^2*(1/4 : ℝ)^t)*(1/4) := by ring
      _ ≤ _ := by linarith only [hh]
  have hle (t : ℕ) : a (t+1) ≤ (25/4)*(1/2 : ℝ)^t := by
    induction t with
    | zero => norm_num [a]
    | succ t ih =>
      rw [pow_succ, ← mul_assoc]
      exact (ha (t+1)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).mul_left (25/4)
  have hs : (∑ t ∈ range (T-1), (25/4)*(1/2 : ℝ)^t) ≤ 25/2 := by
    have h := hg.summable.sum_le_tsum (range (T-1)) (fun _ _ => by positivity)
    rw [hg.tsum_eq] at h
    norm_num at h ⊢
    exact h
  change (∑ t ∈ Ico 1 T, a t) ≤ _
  rw [sum_Ico_eq_sum_range]
  exact (sum_le_sum fun t _ => by rw [Nat.add_comm 1 t]; exact hle t).trans (hs.trans (show (25/2:ℝ) ≤ 14 by norm_num))
