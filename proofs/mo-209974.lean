import OMAStatements.S_mo_209974

open OMA.S_mo_209974

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have hg := hasSum_geometric_of_norm_lt_one
      (ξ := (2 / 3 : ℂ)) (by norm_num [norm_div, Complex.norm_natCast])
    have hval : (1 - (2 / 3 : ℂ))⁻¹ = 3 := by norm_num
    simpa only [pow_zero, mul_one, hval] using hg
  · exact fun _ => hasSum_geometric_of_norm_lt_one
  · intro z hz
    apply (analyticAt_const.sub analyticAt_id).inv
    exact sub_ne_zero.mpr (Ne.symm hz)
  · have hrow (k : ℕ) : row k (1 / 2 : ℂ) = 1 := by
      rw [row, show (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (1 / 2 : ℂ) ^ j) =
          (1 / 2 + 1 : ℂ) ^ k by
        rw [add_pow]
        simp only [one_pow, mul_one, one_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring]
      rw [← mul_pow]
      norm_num
    simp only [hrow, summable_const_iff, one_ne_zero, not_false_eq_true]
