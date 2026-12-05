import OMAStatements.S_oeis_a114847

namespace OMA.X_oeis_a114847
open OMA.S_oeis_a114847

lemma pow_bound (k : ℕ) (hk : 2 ≤ k) : 20 * k ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma dc_eq (p k : ℕ) (h1 : 10 ^ k ≤ p) (h2 : p < 10 ^ (k + 1)) : digitCount p = k + 1 := by
  unfold digitCount
  have a : (Nat.digits 10 p).length ≤ k + 1 := (Nat.digits_length_le_iff (by norm_num) p).mpr h2
  have b : ¬ (Nat.digits 10 p).length ≤ k := fun h => by
    have := (Nat.digits_length_le_iff (by norm_num) p).mp h
    omega
  omega

lemma big (hW : WeakGoldbach) (p : ℕ) (hp : p.Prime) (h100 : 100 ≤ p) :
    HasPrimePartition p (digitCount p) := by
  have hk3 : 3 ≤ digitCount p := by
    unfold digitCount
    by_contra h
    have h2 : (Nat.digits 10 p).length ≤ 2 := by omega
    have := (Nat.digits_length_le_iff (by norm_num) p).mp h2
    omega
  have hle : 10 ^ digitCount p ≤ 10 * p :=
    Nat.base_pow_length_digits_le 10 p (by norm_num) (by omega)
  have hb := pow_bound (digitCount p) (by omega)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  generalize digitCount p = k at *
  obtain ⟨a, b, c, ha, hb', hc, hsum⟩ := hW (p - 2 * (k - 3)) (by omega) (by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m - (k - 3), by omega⟩)
  refine ⟨List.replicate (k - 3) 2 ++ [a, b, c], ?_, ?_, ?_⟩
  · simp; omega
  · intro q hq
    simp at hq
    rcases hq with ⟨-, rfl⟩ | rfl | rfl | rfl <;> first | exact Nat.prime_two | assumption
  · simp; omega

lemma no_part (p : ℕ) (hp : p ∈ exceptions) : ¬ HasPrimePartition p 2 := by
  rintro ⟨parts, hlen, hprime, hsum⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
  have ha : a.Prime := hprime a (by simp)
  have hb : b.Prime := hprime b (by simp)
  simp at hsum
  have key : (p - 2).Prime ∨ Even p := by
    rcases ha.eq_two_or_odd' with rfl | hao
    · left
      have : p - 2 = b := by omega
      rw [this]; exact hb
    · rcases hb.eq_two_or_odd' with rfl | hbo
      · left
        have : p - 2 = a := by omega
        rw [this]; exact ha
      · right
        rw [← hsum]; exact hao.add_odd hbo
  simp [exceptions] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert key <;> norm_num

end OMA.X_oeis_a114847

open OMA.S_oeis_a114847 OMA.X_oeis_a114847 in
theorem OMA.solution : type_of% @OMA.S_oeis_a114847.main := by
  intro hW
  ext p
  constructor
  · rintro ⟨n, hn, hnp, hpart⟩
    have hp : p.Prime := hnp ▸ Nat.prime_nth_prime _
    refine ⟨hp, ?_⟩
    intro hex
    have hex' : p ∈ exceptions := hex
    have h2 : digitCount p = 2 := by
      apply dc_eq p 1
      · simp [exceptions] at hex'; omega
      · simp [exceptions] at hex'; omega
    rw [h2] at hpart
    exact no_part p hex' hpart
  · rintro ⟨hp, hnex⟩
    have hp' : p.Prime := hp
    refine ⟨Nat.count Nat.Prime p + 1, by omega, by simp [prime, Nat.nth_count hp'], ?_⟩
    by_cases h100 : 100 ≤ p
    · exact big hW p hp' h100
    · by_cases h10 : p < 10
      · have h1 : digitCount p = 1 := dc_eq p 0 (by have := hp'.two_le; omega) (by omega)
        rw [h1]
        exact ⟨[p], rfl, by simpa using hp', by simp⟩
      · have h2 : digitCount p = 2 := dc_eq p 1 (by omega) (by omega)
        rw [h2]
        have hlt : p < 100 := by omega
        have hge : 10 ≤ p := by omega
        have hgen : (p - 2).Prime → HasPrimePartition p 2 := fun h =>
          ⟨[2, p - 2], rfl, by
            intro q hq
            simp at hq
            rcases hq with rfl | rfl
            · exact Nat.prime_two
            · exact h, by simp; omega⟩
        clear h100 h10 h2 hp
        interval_cases p <;>
          first
          | (exfalso; revert hp'; norm_num; done)
          | (exfalso; apply hnex; simp [exceptions]; done)
          | (apply hgen; norm_num; done)
