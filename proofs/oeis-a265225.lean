import OMAStatements.S_oeis_a265225

/-!
Proof of the five formulas for A265225 (Rule 54 started from one ON cell).

Row `2k` of the automaton has exactly the cells `i` with `|i| ≤ 2k` and `i ≡ 2k (mod 4)` ON,
and row `2k+1` has exactly the cells with `|i| ≤ 2k+1` and `i ≢ 2k+2 (mod 4)` ON; both are
proved together by induction on `k`, using that Rule 54 sends `(l, c, r)` to `!l && !r` when
`c` is ON and to `l || r` otherwise. Hence rows `2k` and `2k+1` have `k+1` and `3k+3` ON cells,
so `a(2k) = (2k+1)(k+1)` and `a(2k+1) = 2(k+1)(k+2)`, i.e. `4 a(n) = (n+1)(2n+5) - (n+1)(-1)^n`.
The recurrence, the generating function (coefficientwise, from the recurrence and
`a(0..4) = 1, 4, 6, 12, 15`), the floor formula and the A093353 identity follow.
-/

namespace OMA.X_oeis_a265225

open OMA.S_oeis_a265225

theorem ruleOut_eq (l c r : Bool) : ruleOut l c r = if c then (!l && !r) else (l || r) := by
  cases l <;> cases c <;> cases r <;> decide

/-- One step of the automaton, as a statement about the three cells above. -/
theorem step (m : ℕ) (i : ℤ) (Q : ℤ → Prop) (R : Prop) (hQ : ∀ j, cell m j = true ↔ Q j)
    (h : (Q i → (R ↔ ¬ Q (i - 1) ∧ ¬ Q (i + 1))) ∧ (¬ Q i → (R ↔ Q (i - 1) ∨ Q (i + 1)))) :
    cell (m + 1) i = true ↔ R := by
  rw [cell, ruleOut_eq]
  by_cases hi : Q i
  · rw [if_pos ((hQ i).mpr hi), (h.1 hi)]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, hQ]
  · have : cell m i = false := by
      cases hc : cell m i
      · rfl
      · exact absurd ((hQ i).mp hc) hi
    rw [this, if_neg (by simp), (h.2 hi)]
    simp only [Bool.or_eq_true, hQ]

theorem cell_even_odd (k : ℕ) :
    (∀ i, cell (2 * k) i = true ↔ (-(2 * k : ℤ) ≤ i ∧ i ≤ 2 * k ∧ (i - 2 * k) % 4 = 0)) ∧
    (∀ i, cell (2 * k + 1) i = true ↔
      (-(2 * k + 1 : ℤ) ≤ i ∧ i ≤ 2 * k + 1 ∧ (i - 2 * k - 2) % 4 ≠ 0)) := by
  induction k with
  | zero =>
    have h0 : ∀ i, cell (2 * 0) i = true ↔ (-(2 * (0 : ℕ) : ℤ) ≤ i ∧ i ≤ 2 * (0 : ℕ) ∧
        (i - 2 * (0 : ℕ)) % 4 = 0) := by
      intro i; simp only [cell, decide_eq_true_eq]; push_cast; omega
    refine ⟨h0, fun i => step 0 i _ _ h0 ?_⟩
    push_cast
    constructor <;> intro _ <;> omega
  | succ k ih =>
    have hE : ∀ i, cell (2 * (k + 1)) i = true ↔ (-(2 * (k + 1 : ℕ) : ℤ) ≤ i ∧
        i ≤ 2 * (k + 1 : ℕ) ∧ (i - 2 * (k + 1 : ℕ)) % 4 = 0) := by
      intro i
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
      refine step _ i _ _ ih.2 ?_
      push_cast
      constructor <;> intro _ <;> omega
    refine ⟨hE, fun i => ?_⟩
    rw [show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 by rfl]
    refine step _ i _ _ hE ?_
    push_cast
    constructor <;> intro _ <;> omega


theorem cnt0 (k : ℕ) :
    ∑ j ∈ Finset.range (4 * k + 1), (if j % 4 = 0 then (1 : ℤ) else 0) = k + 1 := by
  induction k with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]; norm_num
  | succ k ih =>
    rw [show 4 * (k + 1) + 1 = 4 * k + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    split_ifs <;> push_cast <;> omega

theorem cnt3 (k : ℕ) :
    ∑ j ∈ Finset.range (4 * k + 3), (if j % 4 ≠ 3 then (1 : ℤ) else 0) = 3 * k + 3 := by
  induction k with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = 4 * k + 3 + 1 + 1 + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    split_ifs <;> push_cast <;> omega

theorem on_even (k : ℕ) : onCount (2 * k) = k + 1 := by
  unfold onCount
  rw [show 2 * (2 * k) + 1 = 4 * k + 1 by ring, ← cnt0 k]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hc := (cell_even_odd k).1 ((j : ℤ) - ((2 * k : ℕ) : ℤ))
  push_cast at hc ⊢
  by_cases h : j % 4 = 0
  · rw [if_pos h, if_pos (hc.mpr (by omega))]
  · rw [if_neg h, if_neg (fun h' => h (by have := hc.mp h'; omega))]

theorem on_odd (k : ℕ) : onCount (2 * k + 1) = 3 * k + 3 := by
  unfold onCount
  rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, ← cnt3 k]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hc := (cell_even_odd k).2 ((j : ℤ) - ((2 * k + 1 : ℕ) : ℤ))
  push_cast at hc ⊢
  by_cases h : j % 4 ≠ 3
  · rw [if_pos h, if_pos (hc.mpr (by omega))]
  · rw [if_neg h, if_neg (fun h' => h (by have := hc.mp h'; omega))]

theorem a_succ (n : ℕ) : a (n + 1) = a n + onCount (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

theorem a_eo (k : ℕ) :
    a (2 * k) = (2 * k + 1) * (k + 1) ∧ a (2 * k + 1) = 2 * (k + 1) * (k + 2) := by
  induction k with
  | zero =>
    have h0 : a 0 = 1 := by
      unfold a
      rw [Finset.sum_range_one, show (0 : ℕ) = 2 * 0 by rfl, on_even]
      norm_num
    refine ⟨by simpa using h0, ?_⟩
    rw [show 2 * 0 + 1 = 0 + 1 by rfl, a_succ, h0, show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, on_odd]
    norm_num
  | succ k ih =>
    have hE : a (2 * (k + 1)) = (2 * ((k + 1 : ℕ) : ℤ) + 1) * ((k + 1 : ℕ) + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, a_succ, ih.2,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, on_even]
      push_cast; ring
    refine ⟨hE, ?_⟩
    rw [a_succ, hE, on_odd]
    push_cast; ring

theorem a4 (n : ℕ) : 4 * a n = ((n : ℤ) + 1) * (2 * n + 5) - ((n : ℤ) + 1) * (-1) ^ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(a_eo k).1, pow_mul]
    push_cast; ring
  · rw [(a_eo k).2, pow_succ, pow_mul]
    push_cast; ring


theorem part_rec (n : ℕ) (hn : 5 ≤ n) :
    a n = a (n-1) + 2*a (n-2) - 2*a (n-3) - a (n-4) + a (n-5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
  have h0 := a4 m
  have h1 := a4 (m + 1)
  have h2 := a4 (m + 2)
  have h3 := a4 (m + 3)
  have h4 := a4 (m + 4)
  have h5 := a4 (m + 5)
  simp only [pow_add] at h1 h2 h3 h4 h5
  push_cast at h0 h1 h2 h3 h4 h5
  have key : 4 * a (m + 5) = 4 * (a (m + 4) + 2 * a (m + 3) - 2 * a (m + 2) - a (m + 1) + a m) := by
    linear_combination h5 - h4 - 2 * h3 + 2 * h2 + h1 - h0
  omega

theorem a_val0 : a 0 = 1 := by simpa using (a_eo 0).1
theorem a_val1 : a 1 = 4 := by simpa using (a_eo 0).2
theorem a_val2 : a 2 = 6 := by simpa using (a_eo 1).1
theorem a_val3 : a 3 = 12 := by simpa using (a_eo 1).2
theorem a_val4 : a 4 = 15 := by simpa using (a_eo 2).1

open PowerSeries in
theorem part_gf :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1-X)^3*(1+X)^2 : ℚ⟦X⟧) = 1+3*X := by
  have hp : ((1-X)^3*(1+X)^2 : ℚ⟦X⟧) =
      1 - X^1 - X^2 - X^2 + X^3 + X^3 + X^4 - X^5 := by ring
  have hr : (1+3*X : ℚ⟦X⟧) = 1 + X^1 + X^1 + X^1 := by ring
  rw [hp, hr]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
    coeff_one, coeff_X_pow]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [a_val0, a_val1, a_val2, a_val3, a_val4] <;> norm_num
  · have hr := part_rec n h
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have : ((a n : ℤ) : ℚ) = ((a (n-1) + 2*a (n-2) - 2*a (n-3) - a (n-4) + a (n-5) : ℤ) : ℚ) := by
      rw [hr]
    push_cast at this
    rw [this]
    ring

theorem part_floor (n : ℕ) : a n = (n : ℤ)+1+((n : ℤ)+1)*(((n+1)/2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(a_eo k).1, show (2 * k + 1) / 2 = k by omega]
    push_cast; ring
  · rw [(a_eo k).2, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    push_cast; ring

theorem part_093353 (n : ℕ) : a n = (a093353 n : ℤ) + n + 1 := by
  unfold a093353
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(a_eo k).1, show (2 * k) % 2 = 0 by omega, Nat.add_zero,
      show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast; ring
  · rw [(a_eo k).2, show (2 * k + 1) % 2 = 1 by omega,
      show (2 * k + 1 + 1) * (2 * k + 1 + 1) = 2 * (2 * (k + 1) * (k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast; ring

theorem part_closed (n : ℕ) : (a n : ℚ) = ((n : ℚ)+1)*(2*(n : ℚ)-(-1 : ℚ)^n+5)/4 := by
  have h := a4 n
  have h' : ((4 * a n : ℤ) : ℚ) = ((((n : ℤ) + 1) * (2 * n + 5) - ((n : ℤ) + 1) * (-1) ^ n : ℤ) : ℚ) := by
    rw [h]
  push_cast at h'
  linear_combination h' / 4

end OMA.X_oeis_a265225

theorem OMA.solution : type_of% @OMA.S_oeis_a265225.main :=
  ⟨OMA.X_oeis_a265225.part_closed, OMA.X_oeis_a265225.part_rec, OMA.X_oeis_a265225.part_gf,
    OMA.X_oeis_a265225.part_floor, OMA.X_oeis_a265225.part_093353⟩
