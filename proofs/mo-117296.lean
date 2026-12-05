import OMAStatements.S_mo_117296

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p ℓ hp hℓ
  haveI := Fact.mk hℓ
  have hdvd_iff : ∀ n : ℤ, (ℓ : ℤ) ∣ ∑ i ∈ Finset.range p, n ^ i ↔
      ∑ i ∈ Finset.range p, ((n : ZMod ℓ)) ^ i = 0 := by
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rfl
  constructor
  · rintro ⟨n, hn⟩
    rw [hdvd_iff] at hn
    set a : ZMod ℓ := (n : ZMod ℓ)
    by_cases ha : a = 1
    · left
      rw [ha] at hn
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hn
      rw [ZMod.natCast_eq_zero_iff] at hn
      exact ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hn)
    · right
      have hpow : a ^ p = 1 := by
        have := geom_sum_mul a p
        rw [hn, zero_mul] at this
        exact (sub_eq_zero.mp this.symm)
      have ha0 : a ≠ 0 := by
        intro h0; rw [h0, zero_pow hp.ne_zero] at hpow; exact zero_ne_one hpow
      have hord : orderOf a = p := by
        rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) ha
        · exact h
      have h2 := ZMod.orderOf_dvd_card_sub_one ha0
      rw [hord] at h2
      exact ((Nat.modEq_iff_dvd' hℓ.one_le).mpr h2).symm
  · rintro (rfl | h)
    · refine ⟨1, ?_⟩
      simp
    · have h2 : p ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp h.symm
      have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := ZMod.card_units ℓ
      haveI := Fact.mk hp
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p (hcard ▸ h2)
      set a : ZMod ℓ := (g : ZMod ℓ)
      have hord : orderOf a = p := by rw [orderOf_units]; exact hg
      have ha1 : a ≠ 1 := by
        intro h1; rw [h1, orderOf_one] at hord; exact hp.one_lt.ne hord
      have hpow : a ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one a
      have hsum : ∑ i ∈ Finset.range p, a ^ i = 0 := by
        have := geom_sum_mul a p
        rw [hpow, sub_self] at this
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr ha1)
      refine ⟨(a.val : ℤ), ?_⟩
      rw [hdvd_iff]
      have : (((a.val : ℤ)) : ZMod ℓ) = a := by simp
      rw [this]; exact hsum
