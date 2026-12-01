import OMAStatements.S_mo_316151

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  classical
  have hne : 2 ^ k - 1 ≠ 0 := by have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hk); omega
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆
      ((2 ^ k - 1).primeFactors : Set ℕ) := by
    rintro p ⟨hp, ho⟩
    haveI := Fact.mk hp
    have h1 : (2 : ZMod p) ^ k = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
    have h2 : ((2 ^ k - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, h1]
      simp
    rw [ZMod.natCast_eq_zero_iff] at h2
    simp only [Finset.mem_coe, Nat.mem_primeFactors]
    exact ⟨hp, h2, hne⟩
  calc {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard
      ≤ ((2 ^ k - 1).primeFactors : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (2 ^ k - 1).primeFactors.card := Set.ncard_coe_finset _
    _ ≤ k := by
        have h1 := Finset.pow_card_le_prod (2 ^ k - 1).primeFactors id 2
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.prod_primeFactors_dvd (2 ^ k - 1))
        have h3 : 2 ^ (2 ^ k - 1).primeFactors.card < 2 ^ k := by
          have : (2 ^ k - 1).primeFactors.prod id = ∏ p ∈ (2 ^ k - 1).primeFactors, p := rfl
          have h4 : 0 < 2 ^ k := pow_pos (by norm_num) k
          omega
        exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp h3).le
