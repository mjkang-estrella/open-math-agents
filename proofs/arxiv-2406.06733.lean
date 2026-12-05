import OMAStatements.S_arxiv_2406_06733

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06733.main := by
  intro E _ _ _ J H hh
  have hb (a : E) (ha : a ≠ 0) : ‖H a‖ < ‖a‖ := by
    have he := (hh a ha).trans_le (real_inner_le_norm a (-J (H a)))
    rw [norm_neg, J.norm_map] at he
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn (norm_nonneg (H a))]
  refine ⟨hb, fun he => ?_⟩
  obtain ⟨a,ha⟩ := exists_ne (0:E)
  have hv : H (H a) = -a := LinearMap.congr_fun he a
  have hna : H a ≠ 0 := by intro hz; simp [hz] at hv; exact ha (by simpa using hv)
  have ht := (hb (H a) hna).trans (hb a ha)
  simpa [hv] using ht
