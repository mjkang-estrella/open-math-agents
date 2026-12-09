import OMAStatements.S_oeis_a347529

namespace OMA.S_oeis_a347529

open Finset

private theorem label_le_triangular {d : ℕ} (hd : 0 < d) : d ≤ triangular d := by
  unfold triangular
  have h : d * 2 ≤ d * (d + 1) := Nat.mul_le_mul_left d (by omega)
  omega

private theorem triangular_lt {d e : ℕ} (h : d < e) : triangular d < triangular e := by
  unfold triangular
  have h₁ : d * (d + 1) + 2 ≤ (d + 1) * (d + 2) := by nlinarith
  have h₂ : (d + 1) * (d + 2) ≤ e * (e + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

-- Only odd staircases that passed debugging can contribute surviving steps.
private theorem columnSteps_sound {n x b d : ℕ} (h : d ∈ columnSteps n x b) :
    0 < d ∧ d ≤ b ∧ d % 2 = 1 ∧ triangular d + d * x ≤ n ∧ d ∣ n - triangular d := by
  induction b with
  | zero => simp [columnSteps] at h
  | succ b ih =>
    have hold (hm : d ∈ columnSteps n x b) :
        0 < d ∧ d ≤ b + 1 ∧ d % 2 = 1 ∧ triangular d + d * x ≤ n ∧ d ∣ n - triangular d := by
      obtain ⟨hd, hdb, ho, hlevel, hdiv⟩ := ih hm
      exact ⟨hd, by omega, ho, hlevel, hdiv⟩
    by_cases hstep : triangular (b + 1) + (b + 1) * x ≤ n ∧ b + 1 ∣ n - triangular (b + 1)
    · by_cases ho : (b + 1) % 2 = 1
      · simp only [columnSteps, if_pos hstep, if_pos ho, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨by omega, le_rfl, ho, hstep.1, hstep.2⟩
        · exact hold h
      · simp only [columnSteps, if_pos hstep, if_neg ho] at h
        exact hold (List.mem_of_mem_drop h)
    · apply hold
      simpa only [columnSteps, if_neg hstep] using h

-- A bottom step is the lowest step in its column, so no later label can pop it.
private theorem bottom_step_survives {n x b d : ℕ} (hdb : d ≤ b) (hd : 0 < d)
    (ho : d % 2 = 1) (hlevel : triangular d + d * x = n) :
    d ∈ columnSteps n x b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : d = b + 1
    · subst d
      have hdiv : b + 1 ∣ n - triangular (b + 1) := ⟨x, by omega⟩
      simp [columnSteps, hlevel, hdiv, ho]
    · have hlt : d < b + 1 := by omega
      have hhigh : n < triangular (b + 1) + (b + 1) * x := by
        rw [← hlevel]
        exact add_lt_add_of_lt_of_le (triangular_lt hlt) (Nat.mul_le_mul_right x hlt.le)
      have hstep : ¬ (triangular (b + 1) + (b + 1) * x ≤ n ∧
          b + 1 ∣ n - triangular (b + 1)) := fun h => (not_le_of_gt hhigh) h.1
      simpa only [columnSteps, if_neg hstep] using ih (by omega)

private theorem entry_positive {n k : ℕ} (hk : 1 ≤ k) :
    0 < entry n k ↔ ∃ x : ℕ, triangular (2 * k - 1) + (2 * k - 1) * x = n := by
  let d := 2 * k - 1
  have hd : 0 < d := by dsimp [d]; omega
  have ho : d % 2 = 1 := by dsimp [d]; omega
  change 0 < entry n k ↔ ∃ x : ℕ, triangular d + d * x = n
  constructor
  · intro hpos
    have hmem : ∃ x ∈ range n, d ∈ columnSteps n x n := by
      by_contra! hnone
      have hz : entry n k = 0 := sum_eq_zero fun x hx => by
        change (if d ∈ columnSteps n x n then if x = 0 then 1 else 2 else 0) = 0
        rw [if_neg (hnone x hx)]
      omega
    obtain ⟨x, _, hx⟩ := hmem
    obtain ⟨_, _, _, hh, y, hy⟩ := columnSteps_sound hx
    exact ⟨y, by omega⟩
  · rintro ⟨x, hx⟩
    have ht := label_le_triangular hd
    have hdn : d ≤ n := by omega
    have hxd : x ≤ d * x := by
      simpa using Nat.mul_le_mul_right x hd
    have hxn : x ∈ range n := mem_range.mpr (by omega)
    have hm := bottom_step_survives hdn hd ho hx
    have hb : 0 < (if d ∈ columnSteps n x n then if x = 0 then 1 else 2 else 0) := by
      rw [if_pos hm]
      split <;> decide
    have hl : (if d ∈ columnSteps n x n then if x = 0 then 1 else 2 else 0) ≤ entry n k :=
      single_le_sum (f := fun j => if d ∈ columnSteps n j n then if j = 0 then 1 else 2 else 0)
        (fun _ _ => Nat.zero_le _) hxn
    exact hb.trans_le hl

private theorem triangular_odd {d k : ℕ} (h : d + 1 = 2 * k) : triangular d = d * k := by
  unfold triangular
  rw [h, show d * (2 * k) = d * k * 2 by ring]
  omega

private theorem row_count (n : ℕ) :
    (nonzeroColumns n).card = (consecutiveLengths n).card := by
  classical
  refine Finset.card_bij (fun k _ => 2 * k - 1) ?_ ?_ ?_
  · intro k hk
    simp only [nonzeroColumns, mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk, _⟩, _, he⟩ := hk
    obtain ⟨x, hx⟩ := (entry_positive hk).mp he
    let d := 2 * k - 1
    change triangular d + d * x = n at hx
    have hd : 0 < d := by dsimp [d]; omega
    have ht := label_le_triangular hd
    have hxd : x ≤ d * x := by simpa using Nat.mul_le_mul_right x hd
    have htri : triangular d = d * k := triangular_odd (by dsimp [d]; omega)
    have hn : n = d * (k + x) := by rw [Nat.mul_add, ← htri, hx]
    have hfactor : 2 * (x + 1) + d - 1 = 2 * (k + x) := by dsimp [d]; omega
    simp only [consecutiveLengths, mem_filter]
    exact ⟨mem_Icc.mpr ⟨hd, by omega⟩, ⟨k + x, hn⟩, x + 1,
      mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [hfactor, hn, Nat.mul_left_comm 2 d]⟩
  · intro k hk l hl h
    omega
  · intro d hd
    simp only [consecutiveLengths, mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd, hdn⟩, ⟨q, hq⟩, s, hs, he⟩ := hd
    have heq : d * (2 * q) = d * (2 * s + d - 1) := by
      rw [← Nat.mul_left_comm, ← hq, he]
    have hq' : 2 * q = 2 * s + d - 1 := Nat.eq_of_mul_eq_mul_left hd heq
    let k := (d + 1) / 2
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hkn : k ≤ n := by dsimp [k]; omega
    have hd' : 2 * k - 1 = d := by dsimp [k]; omega
    have htri : triangular d = d * k := triangular_odd (by dsimp [k]; omega)
    have hsum : q = k + (s - 1) := by
      have h : 2 * k = d + 1 := by dsimp [k]; omega
      omega
    have hx : triangular d + d * (s - 1) = n := by
      rw [htri, ← Nat.mul_add, ← hsum, ← hq]
    have hfirst : firstRow k ≤ n := by
      unfold firstRow
      rw [hd']
      omega
    have hpos : 0 < entry n k := (entry_positive hk).mpr ⟨s - 1, by simpa only [hd'] using hx⟩
    exact ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, hkn⟩, hfirst, hpos⟩, hd'⟩

private theorem column_support {k n : ℕ} (hk : 0 < k) :
    0 < entry n k ↔ ∃ t : ℕ, n = firstRow k + (2 * k - 1) * t := by
  simpa only [firstRow, eq_comm] using (entry_positive (n := n) (k := k) hk)

private theorem column_gap {k i j : ℕ} (hk : 0 < k) (hij : i < j)
    (hi : 0 < entry i k) (hj : 0 < entry j k)
    (hzero : ∀ m ∈ Ioo i j, entry m k = 0) : j - i - 1 = 2 * k - 2 := by
  obtain ⟨s, rfl⟩ := (column_support hk).mp hi
  obtain ⟨t, rfl⟩ := (column_support hk).mp hj
  let d := 2 * k - 1
  have hd : 0 < d := by dsimp [d]; omega
  change firstRow k + d * s < firstRow k + d * t at hij
  have hst : s < t := by
    by_contra! h
    exact (not_le_of_gt hij) (Nat.add_le_add_left (Nat.mul_le_mul_left d h) _)
  have hnext : t = s + 1 := by
    by_contra h
    have hlt : s + 1 < t := by omega
    let m := firstRow k + d * (s + 1)
    have hm : m ∈ Ioo (firstRow k + d * s) (firstRow k + d * t) :=
      mem_Ioo.mpr ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hd) _,
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt hd) _⟩
    have hmpos : 0 < entry m k := (column_support hk).mpr ⟨s + 1, rfl⟩
    exact (Nat.ne_of_gt hmpos) (hzero m hm)
  change firstRow k + d * t - (firstRow k + d * s) - 1 = 2 * k - 2
  rw [hnext, Nat.mul_succ]
  dsimp [d] at *
  omega

end OMA.S_oeis_a347529

open OMA.S_oeis_a347529 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347529.main :=
  ⟨fun n _ => row_count n, fun _ _ => column_support, fun _ _ _ => column_gap⟩
