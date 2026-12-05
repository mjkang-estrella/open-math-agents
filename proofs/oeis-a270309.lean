import OMAStatements.S_oeis_a270309

namespace OMA.X_oeis_a270309
open OMA.S_oeis_a270309 Finset

theorem icc_range (g : ℕ → ℕ) (N : ℕ) : ∑ k ∈ Icc 1 N, g k = ∑ i ∈ range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem pairs (f : ℕ → ℕ) (m : ℕ) : ∑ x ∈ range (2 * m), f x = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem row (n : ℕ) : rowSum n = 2 * ∑ x ∈ range n, t n (x + 1) ^ 2 := by
  unfold rowSum
  rw [icc_range, two_mul n, Finset.sum_range_add]
  have h1 : ∑ x ∈ range n, T n (x + 1) = ∑ x ∈ range n, t n (x + 1) ^ 2 := by
    apply Finset.sum_congr rfl; intro x hx; simp at hx; unfold T; rw [if_pos (by omega)]
  have h2 : ∑ x ∈ range n, T n (n + x + 1) = ∑ x ∈ range n, t n (x + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun x => t n (x + 1) ^ 2) n]
    apply Finset.sum_congr rfl; intro x hx; simp at hx; unfold T; rw [if_neg (by omega)]
    congr 2; omega
  rw [h1, h2]; ring

theorem sq_sum (m : ℕ) : 6 * ∑ i ∈ range m, (i + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem even_inner (m : ℕ) : ∑ x ∈ range (2 * m), t (2 * m) (x + 1) ^ 2 = 2 * ∑ i ∈ range m, (i + 1) ^ 2 := by
  rw [pairs]
  have : ∀ i ∈ range m, t (2 * m) (2 * i + 1) ^ 2 + t (2 * m) (2 * i + 1 + 1) ^ 2 =
      (m - 1 - i + 1) ^ 2 + (i + 1) ^ 2 := by
    intro i hi; simp at hi
    have e1 : t (2 * m) (2 * i + 1) = m - 1 - i + 1 := by unfold t; split_ifs <;> omega
    have e2 : t (2 * m) (2 * i + 1 + 1) = i + 1 := by unfold t; split_ifs <;> omega
    rw [e1, e2]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun i => (i + 1) ^ 2) m]; ring

theorem odd_sum (j : ℕ) : 3 * (1 + ∑ i ∈ range j, ((2 * i + 3) ^ 2 + (2 * i + 2) ^ 2)) =
    (j + 1) * (2 * j + 1) * (4 * j + 3) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]; ring

theorem odd_inner (j : ℕ) : ∑ x ∈ range (2 * j + 1), t (2 * j + 1) (x + 1) ^ 2 =
    1 + ∑ i ∈ range j, ((2 * i + 3) ^ 2 + (2 * i + 2) ^ 2) := by
  rw [Finset.sum_range_succ, pairs]
  have hl : t (2 * j + 1) (2 * j + 1) = 1 := by
    unfold t; split_ifs <;> omega
  have : ∀ i ∈ range j, t (2 * j + 1) (2 * i + 1) ^ 2 + t (2 * j + 1) (2 * i + 1 + 1) ^ 2 =
      (2 * (j - 1 - i) + 3) ^ 2 + (2 * i + 2) ^ 2 := by
    intro i hi; simp at hi
    have e1 : t (2 * j + 1) (2 * i + 1) = 2 * (j - 1 - i) + 3 := by unfold t; split_ifs <;> omega
    have e2 : t (2 * j + 1) (2 * i + 1 + 1) = 2 * i + 2 := by unfold t; split_ifs <;> omega
    rw [e1, e2]
  rw [hl, Finset.sum_congr rfl this, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun i => (2 * i + 3) ^ 2) j, ← Finset.sum_add_distrib]; ring

end OMA.X_oeis_a270309

open OMA.X_oeis_a270309 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270309.main := by
  constructor
  · intro m _
    rw [row, even_inner]
    unfold OMA.S_oeis_a270309.A002492
    have := sq_sum m
    symm; apply Nat.div_eq_of_eq_mul_left (by norm_num); linarith
  · intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, row, odd_inner]
    unfold OMA.S_oeis_a270309.A100157
    have := odd_sum j
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 4 * (j + 1) - 1 = 4 * j + 3 by omega]
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    symm; apply Nat.div_eq_of_eq_mul_left (by norm_num); linarith
