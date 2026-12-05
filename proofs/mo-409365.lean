import OMAStatements.S_mo_409365

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_409365.main := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 21)
  have hz : IsPrimitiveRoot z 21 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 21 (by decide)
  have hz3 : IsPrimitiveRoot (z ^ 7) 3 := hz.pow (by decide : 0 < 21) (by decide : 21 = 7 * 3)
  have hz7 : IsPrimitiveRoot (z ^ 3) 7 := hz.pow (by decide : 0 < 21) (by decide : 21 = 3 * 7)
  have h21 := hz.geom_sum_eq_zero (by decide : 1 < 21)
  have h3 := hz3.geom_sum_eq_zero (by decide : 1 < 3)
  have h7 := hz7.geom_sum_eq_zero (by decide : 1 < 7)
  norm_num [Finset.sum_range_succ, ← pow_mul] at h21 h3 h7
  have hsum : z ^ 1 + z ^ 2 + z ^ 4 + z ^ 5 + z ^ 8 + z ^ 10 +
      z ^ 11 + z ^ 13 + z ^ 16 + z ^ 17 + z ^ 19 + z ^ 20 = 1 := by
    linear_combination h21 - h3 - h7
  have hp (k : ℕ) : (z ^ k).re = Real.cos (2 * k * Real.pi / 21) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have he : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 21) =
        ((2 * k * Real.pi / 21 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
  have hsymm (k : ℕ) (hk : k ≤ 21) : (z ^ (21 - k)).re = (z ^ k).re := by
    rw [hp, hp, Nat.cast_sub hk]
    norm_num only [Nat.cast_ofNat]
    have he : 2 * (21 - (k : ℝ)) * Real.pi / 21 =
        2 * Real.pi - 2 * k * Real.pi / 21 := by ring
    rw [he, Real.cos_sub]
    simp
  have hneg (k : ℕ) (hk : 2 * k ≤ 21) :
      (z ^ k).re = -Real.cos ((21 - 2 * k : ℕ) * Real.pi / 21) := by
    rw [hp, Nat.cast_sub hk]
    push_cast
    have he : (21 - 2 * (k : ℝ)) * Real.pi / 21 = Real.pi - 2 * k * Real.pi / 21 := by ring
    rw [he, Real.cos_pi_sub, neg_neg]
  have hreal := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.one_re] at hreal
  rw [← show 21 - 10 = 11 by decide, hsymm 10 (by decide),
      ← show 21 - 8 = 13 by decide, hsymm 8 (by decide),
      ← show 21 - 5 = 16 by decide, hsymm 5 (by decide),
      ← show 21 - 4 = 17 by decide, hsymm 4 (by decide),
      ← show 21 - 2 = 19 by decide, hsymm 2 (by decide),
      ← show 21 - 1 = 20 by decide, hsymm 1 (by decide)] at hreal
  rw [hneg 1 (by decide), hneg 2 (by decide), hneg 4 (by decide),
    hneg 5 (by decide), hneg 8 (by decide), hneg 10 (by decide)] at hreal
  norm_num at hreal
  linarith
