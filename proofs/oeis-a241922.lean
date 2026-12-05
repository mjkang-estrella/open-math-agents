import OMAStatements.S_oeis_a241922

open ArithmeticFunction OMA.S_oeis_a241922

namespace OMA.X_oeis_a241922

lemma square_sub (m k : ℕ) (hk : k ≤ m) :
    m ^ 2 - k ^ 2 = (m - k) * (m + k) := by
  have hpow : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hk _
  zify [hk, hpow]
  ring

lemma prime_pair {m p q : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (h : p + q = 2 * m) :
    let k := (q - p) / 2
    k < m ^ 2 ∧ cardFactors (m ^ 2 - k ^ 2) = 2 := by
  let k := (q - p) / 2
  change k < m ^ 2 ∧ _
  have hpm : 2 ≤ p := hp.two_le
  have hmk : m - k = p := by dsimp [k]; omega
  have hmk' : m + k = q := by dsimp [k]; omega
  have hk : k < m := by dsimp [k]; omega
  have hmsq : m ≤ m ^ 2 := by nlinarith
  refine ⟨hk.trans_le hmsq, ?_⟩
  rw [square_sub m k hk.le, hmk, hmk', cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]

end OMA.X_oeis_a241922

open OMA.X_oeis_a241922

theorem OMA.solution : type_of% @OMA.S_oeis_a241922.main := by
  intro m hm
  let prop (k : ℕ) := k < m ^ 2 ∧ cardFactors (m ^ 2 - k ^ 2) = 2
  have hex : (∃ k, prop k) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ∨ Nat.IsSemiprime (2 * m - 1) := by
    constructor
    · rintro ⟨k, _, hk⟩
      have hnonzero : m ^ 2 - k ^ 2 ≠ 0 := by
        intro h
        simp [h] at hk
      have hlt : k < m := by
        by_contra! h
        exact hnonzero (Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h _))
      rw [square_sub m k hlt.le] at hk
      by_cases h : m - k = 1
      · right
        have hh : m + k = 2 * m - 1 := by omega
        rw [h, one_mul, hh] at hk
        exact ⟨by omega, hk⟩
      · left
        have h₁ : 1 < m - k := by omega
        have h₂ : 1 < m + k := by omega
        have ho₁ := cardFactors_pos_iff_one_lt.2 h₁
        have ho₂ := cardFactors_pos_iff_one_lt.2 h₂
        rw [cardFactors_mul (by omega) (by omega)] at hk
        exact ⟨m - k, m + k, cardFactors_eq_one_iff_prime.1 (by omega),
          cardFactors_eq_one_iff_prime.1 (by omega), by omega⟩
    · intro h
      rcases h with ⟨p, q, hp, hq, hsum⟩ | hs
      · rcases le_total p q with hl | hl
        · exact ⟨_, prime_pair hm hp hq hl hsum⟩
        · exact ⟨_, prime_pair hm hq hp hl (by omega)⟩
      · have hlt : m - 1 < m := by omega
        refine ⟨m - 1, hlt.trans_le (by nlinarith), ?_⟩
        change cardFactors (m ^ 2 - (m - 1) ^ 2) = 2
        rw [square_sub m (m - 1) hlt.le, show m - (m - 1) = 1 by omega,
          one_mul, show m + (m - 1) = 2 * m - 1 by omega]
        exact hs.2
  constructor
  · rw [← hex]
    unfold a
    split
    · rename_i h
      refine iff_of_true ?_ h
      intro hsq
      have hh : Nat.find h ≤ 1 := by nlinarith
      interval_cases hh' : Nat.find h <;> simp [hh'] at hsq
    · rename_i h
      exact iff_of_false (by simp) h
  · intro p q hp hq hpq hsum
    let k := (q - p) / 2
    have hk : prop k := prime_pair hm hp hq hpq hsum
    have h : ∃ j, j < m ^ 2 ∧ cardFactors (m ^ 2 - j ^ 2) = 2 := ⟨k, hk⟩
    unfold a
    rw [dif_pos h]
    exact Nat.pow_le_pow_left (Nat.find_min' h hk) 2
