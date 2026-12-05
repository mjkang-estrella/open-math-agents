import OMAStatements.S_arxiv_2403_09876

open OMA.S_arxiv_2403_09876 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09876.main := by
  intro m t ht x
  have posAt (z : ℝ) (hz : 0 < z) : 0 < heatPolynomial m t z := by
    unfold heatPolynomial
    exact Finset.sum_pos (fun _ _ => by positivity) (by simp)
  have negRel (z : ℝ) : heatPolynomial m t (-z) = (-1:ℝ)^m * heatPolynomial m t z := by
    simp only [heatPolynomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : 2*k ≤ m := by simp only [Finset.mem_range] at hk; omega
    have he : (-1:ℝ)^m = (-1:ℝ)^(m-2*k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, pow_mul]
      norm_num
    rw [neg_pow, he]
    ring
  have zeroAt : heatPolynomial m t 0 = 0 ↔ Odd m := by
    unfold heatPolynomial
    by_cases hm : Odd m
    · simp only [hm,iff_true]
      apply Finset.sum_eq_zero
      intro k hk
      have h := hm
      obtain ⟨j,hj⟩ := h
      simp only [Finset.mem_range] at hk
      simp [zero_pow (by omega : m-2*k ≠ 0)]
    · simp only [hm,iff_false]
      apply ne_of_gt
      apply Finset.sum_pos'
      · intro k hk; positivity
      · refine ⟨m/2, by simp, ?_⟩
        have h := Nat.even_or_odd m
        have hh : m - 2*(m/2) = 0 := by
          obtain ⟨j,hj⟩ := h.resolve_right hm
          omega
        rw [hh,pow_zero]
        positivity
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have hneg := negRel (-x)
    rw [neg_neg] at hneg
    have hn : heatPolynomial m t x ≠ 0 := hneg.trans_ne
      (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) (posAt (-x) (by linarith)).ne')
    simp [hn, hx.ne]
  · simpa using zeroAt
  · simp [(posAt x hx).ne',hx.ne']
