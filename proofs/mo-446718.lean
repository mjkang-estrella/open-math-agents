import OMAStatements.S_mo_446718
import Mathlib

theorem OMA.X_mo_446718.greedy : ∀ p q m : ℕ, 0 < m → (p : ℚ) / q < 1 / m →
    ∃ S : Finset ℕ, (∀ n ∈ S, m < n) ∧ (p : ℚ) / q = ∑ n ∈ S, 1 / (n : ℚ) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro q m hm hlt
  rcases Nat.eq_zero_or_pos p with hp | hp
  · exact ⟨∅, by simp, by simp [hp]⟩
  rcases Nat.eq_zero_or_pos q with hq | hq
  · exact ⟨∅, by simp, by simp [hq]⟩
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hpm : p * m < q := by
    rw [div_lt_div_iff₀ hqQ hmQ] at hlt
    exact_mod_cast (by linarith : (p : ℚ) * m < q)
  by_cases hdvd : p ∣ q
  · obtain ⟨t, rfl⟩ := hdvd
    have hmt : m < t := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_left p h
      omega
    refine ⟨{t}, by simpa using hmt, ?_⟩
    have ht : (0 : ℚ) < t := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le m) hmt)
    rw [Finset.sum_singleton]
    push_cast
    field_simp
  · set n := q / p + 1 with hn
    have hr : q % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    have hdiv := Nat.div_add_mod q p
    have hrlt := Nat.mod_lt q hp
    have hpn : q < p * n := by rw [hn, Nat.mul_add, Nat.mul_one]; omega
    have hpn2 : p * n - q < p := by rw [hn, Nat.mul_add, Nat.mul_one]; omega
    have hmn : m < n := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_left p h
      omega
    have hpq : p < q := by
      have : p * 1 ≤ p * m := Nat.mul_le_mul_left p hm
      omega
    have hnpos : 0 < n := by omega
    have hnQ : (0 : ℚ) < n := by exact_mod_cast hnpos
    obtain ⟨S, hS, hsum⟩ := ih (p * n - q) hpn2 (q * n) n hnpos (by
      rw [div_lt_div_iff₀ (by positivity) hnQ]
      have h1 : p * n - q < q := by omega
      have h2 : ((p * n - q : ℕ) : ℚ) < q := by exact_mod_cast h1
      push_cast
      nlinarith)
    have hnS : n ∉ S := fun h => lt_irrefl n (hS n h)
    refine ⟨insert n S, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hmn
      · exact lt_trans hmn (hS k hk)
    · rw [Finset.sum_insert hnS, ← hsum]
      rw [Nat.cast_sub hpn.le]
      push_cast
      field_simp
      ring

open OMA.S_mo_446718 in
theorem OMA.solution : type_of% @OMA.S_mo_446718.main := by
  intro r hr
  let H : ℕ → ℚ := fun N => ∑ i ∈ Finset.range N, 1 / ((i : ℚ) + 1)
  have hunb : ∃ N, r < H N := by
    have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop (r : ℝ)).exists
    refine ⟨N, ?_⟩
    have : ((H N : ℚ) : ℝ) = ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) := by
      simp only [H]
      push_cast
      rfl
    exact_mod_cast (this ▸ hN)
  classical
  let N0 := Nat.find hunb
  have hN0 : r < H N0 := Nat.find_spec hunb
  have hN0pos : N0 ≠ 0 := by
    intro h
    rw [h] at hN0
    simp [H] at hN0
    linarith
  set N := N0 - 1 with hNdef
  have hN1 : N0 = N + 1 := by omega
  have hle : H N ≤ r := by
    have := Nat.find_min hunb (show N < N0 by omega)
    push Not at this
    exact this
  have hlt : r - H N < 1 / ((N + 1 : ℕ) : ℚ) := by
    rw [hN1] at hN0
    simp only [H, Finset.sum_range_succ] at hN0
    push_cast
    simp only [H] at *
    linarith
  set x := r - H N with hx
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hxnum : (0 : ℤ) ≤ x.num := Rat.num_nonneg.2 hx0
  have hxpq : ((x.num.toNat : ℕ) : ℚ) / (x.den : ℕ) = x := by
    rw [show ((x.num.toNat : ℕ) : ℚ) = ((x.num : ℤ) : ℚ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hxnum]]
    exact Rat.num_div_den x
  obtain ⟨S', hS', hsum'⟩ := OMA.X_mo_446718.greedy x.num.toNat x.den (N + 1) (Nat.succ_pos N)
    (by rw [hxpq]; exact hlt)
  let S0 : Finset ℕ := (Finset.range N).image (· + 1)
  have hdisj : Disjoint S0 S' := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    have := hS' _ hk'
    rw [Finset.mem_range] at hi
    omega
  refine ⟨S0 ∪ S', ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hk
      omega
    · have := hS' k hk
      omega
  · rw [Finset.sum_union hdisj, ← hsum', hxpq, Finset.sum_image (fun a _ b _ h => by omega)]
    simp only [H] at hx
    push_cast
    rw [hx]
    ring
