import OMAStatements.S_mo_486512

open OMA.S_mo_486512

theorem OMA.solution : type_of% @OMA.S_mo_486512.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro d m n ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    refine ⟨a * c + d * b * e, Int.natAbs ((a : ℤ) * e - b * c), ?_⟩
    zify
    rw [sq_abs]
    ring
  · intro m x y _ hm hxy p hp hpm
    have : Fact p.Prime := ⟨hp⟩
    have hsq := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime
      (n := (m : ℤ)) (x := (x : ℤ)) (y := (y : ℤ)) (by rw [hm]; push_cast; ring)
      (Nat.isCoprime_iff_coprime.mpr hxy)
    rw [Int.natAbs_natCast] at hsq
    have hp4 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd hpm hsq)
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hp4
    exact ⟨a, b, by rw [← hab]; ring⟩
  · refine ⟨Nat.prime_five.prime.squarefree, (show (6 : ℕ) = 2 * 3 by norm_num) ▸
      (Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_two.prime.squarefree,
        Nat.prime_three.prime.squarefree⟩), 1, 1, by norm_num, by norm_num, 2, Nat.prime_two, by norm_num, ?_⟩
    rintro ⟨a, b, h⟩
    have hb : b = 0 := by
      by_contra hb
      have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
      nlinarith
    subst hb
    have ha : a ≤ 1 := by nlinarith
    interval_cases a <;> omega
