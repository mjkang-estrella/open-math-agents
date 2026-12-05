import OMAStatements.S_arxiv_2509_22390

namespace OMA.X_arxiv_2509_22390

theorem minimal (n r0 m r : ℤ) (hlt : 2 * r0 < n) (hpos : 0 < r) (hr0r : r < r0)
    (e0 : ℤ) (he0 : e0 = 1 ∨ e0 = -1) (h0 : r0 * m ≡ e0 [ZMOD n])
    (e : ℤ) (he : e = 1 ∨ e = -1) (h1 : r * m ≡ e [ZMOD n]) : False := by
  have d0 := Int.ModEq.dvd h0
  have d1 := Int.ModEq.dvd h1
  have d2 : n ∣ r * e0 - r0 * e := by
    have := dvd_sub (dvd_mul_of_dvd_right d0 r) (dvd_mul_of_dvd_right d1 r0)
    have eq : r * (e0 - r0 * m) - r0 * (e - r * m) = r * e0 - r0 * e := by ring
    rwa [eq] at this
  have habs : |r * e0 - r0 * e| < n := by
    rcases he0 with rfl | rfl <;> rcases he with rfl | rfl <;> rw [abs_lt] <;>
      constructor <;> linarith
  have := Int.eq_zero_of_abs_lt_dvd d2 habs
  rcases he0 with rfl | rfl <;> rcases he with rfl | rfl <;> linarith

theorem least (n r0 m : ℤ) (hlt : 2 * r0 < n) (hpos : 0 < r0) (e0 : ℤ) (he0 : e0 = 1 ∨ e0 = -1)
    (h0 : r0 * m ≡ e0 [ZMOD n]) :
    IsLeast {r : ℤ | 0 < r ∧ (r * m ≡ 1 [ZMOD n] ∨ r * m ≡ -1 [ZMOD n])} r0 := by
  refine ⟨⟨hpos, ?_⟩, ?_⟩
  · rcases he0 with rfl | rfl
    · exact Or.inl h0
    · exact Or.inr h0
  · rintro r ⟨hr, hrm⟩
    by_contra h
    push_neg at h
    rcases hrm with h1 | h1
    · exact minimal n r0 m r hlt hr h e0 he0 h0 1 (Or.inl rfl) h1
    · exact minimal n r0 m r hlt hr h e0 he0 h0 (-1) (Or.inr rfl) h1

end OMA.X_arxiv_2509_22390

open OMA.X_arxiv_2509_22390 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_22390.main := by
  intro N hN
  unfold OMA.S_arxiv_2509_22390.m
  rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hdiv : N / 2 = t := by omega
    rw [if_pos ⟨t, ht⟩, hdiv]
    subst ht
    push_cast
    apply least _ _ _ (by omega) (by omega) (-1) (Or.inr rfl)
    exact Int.modEq_iff_dvd.mpr ⟨-(t : ℤ), by ring⟩
  · have hdiv : N / 2 = t := by omega
    have hdiv2 : (N + 1) / 2 = t + 1 := by omega
    have hne : ¬ Even N := by
      rw [Nat.not_even_iff_odd]
      exact ⟨t, ht⟩
    rw [if_neg hne, hdiv, hdiv2]
    subst ht
    push_cast
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hp : ((-1 : ℤ)) ^ (t + 1) = -1 := by
        rw [pow_succ, Even.neg_one_pow ⟨s, hs⟩]
        norm_num
      rw [hp]
      have hm : (3 * (2 * (t : ℤ) + 1) + -1) / 2 = 3 * t + 1 := by omega
      rw [hm]
      subst hs
      push_cast
      apply least _ _ _ (by omega) (by omega) 1 (Or.inl rfl)
      exact Int.modEq_iff_dvd.mpr ⟨-(3 * (s : ℤ) - 1), by ring⟩
    · have hp : ((-1 : ℤ)) ^ (t + 1) = 1 := by
        rw [pow_succ, Odd.neg_one_pow ⟨s, hs⟩]
        norm_num
      rw [hp]
      have hm : (3 * (2 * (t : ℤ) + 1) + 1) / 2 = 3 * t + 2 := by omega
      rw [hm]
      subst hs
      push_cast
      apply least _ _ _ (by omega) (by omega) (-1) (Or.inr rfl)
      exact Int.modEq_iff_dvd.mpr ⟨-(3 * (s : ℤ) + 1), by ring⟩
