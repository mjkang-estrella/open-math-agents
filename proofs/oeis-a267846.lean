import OMAStatements.S_oeis_a267846

open OMA.S_oeis_a267846

namespace OMA.X_oeis_a267846

def g (d : ℤ) : Bool := !(decide (d = -2) || decide (d = 0))

def h1 (i : ℤ) : Bool := !(decide (i = 0) || decide (i = 1))

theorem cell1 (i : ℤ) : cell 227 1 i = h1 i := by
  by_cases hi : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨hl, hu⟩ := hi
    interval_cases i <;> decide
  · simp only [cell, h1, show i - 1 ≠ 0 by omega, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega,
      show i ≠ 1 by omega, decide_false, Bool.or_false, Bool.not_false]
    decide

theorem cell2 (i : ℤ) : cell 227 2 i = g (i - 2) := by
  show ruleOut 227 (cell 227 1 (i - 1)) (cell 227 1 i) (cell 227 1 (i + 1)) = g (i - 2)
  rw [cell1, cell1, cell1]
  by_cases hi : -1 ≤ i ∧ i ≤ 3
  · obtain ⟨hl, hu⟩ := hi
    interval_cases i <;> decide
  · simp only [h1, g, show i - 1 ≠ 0 by omega, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega,
      show i - 1 ≠ 1 by omega, show i ≠ 1 by omega, show i + 1 ≠ 1 by omega,
      show i - 2 ≠ -2 by omega, show i - 2 ≠ 0 by omega, decide_false, Bool.or_false, Bool.not_false]
    decide

theorem gstep (d : ℤ) : ruleOut 227 (g d) (g (d + 1)) (g (d + 2)) = g d := by
  by_cases hd : -4 ≤ d ∧ d ≤ 0
  · obtain ⟨hl, hu⟩ := hd
    interval_cases d <;> decide
  · simp only [g, show d ≠ -2 by omega, show d ≠ 0 by omega, show d + 1 ≠ -2 by omega,
      show d + 1 ≠ 0 by omega, show d + 2 ≠ -2 by omega, show d + 2 ≠ 0 by omega,
      decide_false, Bool.or_false, Bool.not_false]
    decide

theorem cellt (t : ℕ) (i : ℤ) : cell 227 (t + 2) i = g (i - (t + 2)) := by
  induction t generalizing i with
  | zero => simpa using cell2 i
  | succ t ih =>
    show ruleOut 227 (cell 227 (t + 2) (i - 1)) (cell 227 (t + 2) i) (cell 227 (t + 2) (i + 1)) = _
    rw [ih, ih, ih]
    have := gstep (i - 1 - (t + 2))
    rw [show i - 1 - ((t : ℤ) + 2) + 1 = i - (t + 2) by ring,
      show i - 1 - ((t : ℤ) + 2) + 2 = i + 1 - (t + 2) by ring] at this
    rw [this]
    congr 1
    push_cast
    ring

theorem geo (k : ℕ) :
    9 * ∑ j ∈ Finset.range k, (10 : ℤ) ^ (k + 2 - j) = 10 ^ (k + 3) - 1000 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have : ∑ j ∈ Finset.range k, (10 : ℤ) ^ (k + 1 + 2 - (j + 1)) =
        ∑ j ∈ Finset.range k, (10 : ℤ) ^ (k + 2 - j) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    rw [this, mul_add, ih]
    simp only [Nat.sub_zero]
    ring

theorem closed (m : ℕ) : 9 * a (m + 2) = 10 ^ (2 * m + 5) - 910 := by
  unfold a
  rw [show 2 * (m + 2) + 1 = (2 * m + 2) + 1 + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hs : ∑ j ∈ Finset.range (2 * m + 2),
      (if cell 227 (m + 2) ((j : ℤ) - ((m + 2 : ℕ) : ℤ)) then (10 : ℤ) ^ (2 * (m + 2) - j) else 0) =
      ∑ j ∈ Finset.range (2 * m + 2), (10 : ℤ) ^ (2 * m + 2 + 2 - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [cellt]
    have hg : g ((j : ℤ) - ((m + 2 : ℕ) : ℤ) - ((m : ℤ) + 2)) = true := by
      simp only [g]
      push_cast
      simp only [show (j : ℤ) - (m + 2) - (m + 2) ≠ -2 by omega,
        show (j : ℤ) - (m + 2) - (m + 2) ≠ 0 by omega, decide_false, Bool.or_false, Bool.not_false]
    rw [hg, if_pos rfl]
    congr 1
  rw [hs]
  have e1 : g (((2 * m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) - ((m : ℤ) + 2)) = false := by
    simp only [g]; push_cast
    simp only [show (2 * (m : ℤ) + 2) - (m + 2) - (m + 2) = -2 by ring, decide_true, Bool.true_or,
      Bool.not_true]
  have e2 : g (((2 * m + 2 + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) - ((m : ℤ) + 2)) = true := by
    simp only [g]; push_cast
    simp only [show (2 * (m : ℤ) + 2 + 1) - (m + 2) - (m + 2) = -1 by ring]
    decide
  have e3 : g (((2 * m + 2 + 1 + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) - ((m : ℤ) + 2)) = false := by
    simp only [g]; push_cast
    simp only [show (2 * (m : ℤ) + 2 + 1 + 1) - (m + 2) - (m + 2) = 0 by ring, decide_true,
      Bool.or_true, Bool.not_true]
  rw [cellt, cellt, cellt, e1, e2, e3]
  simp only [Bool.false_eq_true, if_false, if_true, add_zero]
  rw [show 2 * (m + 2) - (2 * m + 2 + 1) = 1 by omega, mul_add, geo]
  ring

end OMA.X_oeis_a267846

open OMA.X_oeis_a267846 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267846.main := by
  have cq : ∀ m : ℕ, 9 * (a (m + 2) : ℚ) = 10 ^ (2 * m + 5) - 910 := fun m => by
    exact_mod_cast closed m
  have hrec : ∀ m : ℕ, (a (m + 4) : ℚ) = 101 * a (m + 3) - 100 * a (m + 2) := fun m => by
    have h0 := cq m
    have h1 := cq (m + 1)
    have h2 := cq (m + 2)
    linear_combination (h2 - 101 * h1 + 100 * h0) / 9
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
    exact hrec m
  · have a0 : a 0 = 1 := by decide
    have a1 : a 1 = 100 := by decide
    have a2 : (a 2 : ℚ) = 11010 := by have := cq 0; norm_num at this; linarith
    have a3 : (a 3 : ℚ) = 1111010 := by have := cq 1; norm_num at this; linarith
    set c := PowerSeries.mk (fun n => (a n : ℚ)) with hc
    rw [show c * ((1 - X) * (1 - 100 * X) : PowerSeries ℚ) =
        c - C 101 * (c * X ^ 1) + C 100 * (c * X ^ 2) by simp only [map_ofNat]; ring]
    rw [show (1 - X + 1010 * X ^ 2 + 9000 * X ^ 3 : PowerSeries ℚ) =
        C 1 - X ^ 1 + C 1010 * X ^ 2 + C 9000 * X ^ 3 by simp only [map_ofNat, map_one]; ring]
    ext n
    simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C_mul, hc, coeff_mk,
      coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp (disch := omega) only [if_pos, if_neg]
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, hrec m]
      ring
