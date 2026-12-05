import OMAStatements.S_mo_476798

namespace OMA.X_mo_476798

open OMA.S_mo_476798

private noncomputable def e (n : ℕ) : H := lp.single 2 n (1 : ℂ)

private theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  unfold e
  rw [lp.norm_single (by norm_num), norm_one]

private theorem weak_e (n : ℕ) : weakSq (e n) = 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold weakSq
  rw [tsum_eq_single n]
  · simp [e]
  · intro j hj
    rw [show e n j = 0 from lp.single_apply_ne _ _ _ hj]
    simp

end OMA.X_mo_476798

open OMA.S_mo_476798 OMA.X_mo_476798 in
theorem OMA.solution : type_of% @OMA.S_mo_476798.main := by
  constructor
  · intro D C lam h u
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [h u]
  · let D : H →L⋆[ℂ] H →L[ℂ] ℂ := -innerSL ℂ
    have hD (u : H) : D u u = -((‖u‖ : ℂ) ^ 2) := by
      simp [D, innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
    refine ⟨D, fun u => ?_, ?_, ?_⟩
    · simp [hD, norm_pow]
    · rintro ⟨C, hC, lam, hl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max 1 lam)
      have hn' := (le_max_left (1 : ℝ) lam).trans_lt hn
      have hdenom : lam < ((n : ℝ) + 1) ^ 2 := by
        nlinarith [(le_max_right (1 : ℝ) lam).trans_lt hn, sq_nonneg (n : ℝ)]
      have hlt : lam / ((n : ℝ) + 1) ^ 2 < 1 :=
        (div_lt_one (by positivity)).mpr hdenom
      have h := hl (e n)
      rw [hD, weak_e, norm_e] at h
      norm_num at h
      rw [← div_eq_mul_inv] at h
      linarith
    · intro R
      obtain ⟨n, hn⟩ := exists_nat_gt (max 1 R)
      have hpos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
      refine ⟨((n : ℝ) + 1) ^ 2, ?_, hpos, e n, norm_e n, ?_⟩
      · nlinarith [(le_max_right (1 : ℝ) R).trans_lt hn, sq_nonneg (n : ℝ)]
      · have hmul : ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) = 1 := by
          field_simp
        rw [hD, norm_e, weak_e, hmul]
        norm_num
