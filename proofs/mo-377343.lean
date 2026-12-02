import OMAStatements.S_mo_377343

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  have pointwise (f g : Fin n → ℚ) (h : ∀ i, f i ≤ g i)
      (he : ∑ i, f i = ∑ i, g i) : ∀ i, f i = g i := by
    have hz : ∑ i, (g i - f i) = 0 := by
      rw [Finset.sum_sub_distrib, he, sub_self]
    intro i
    exact (sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (h j))).mp
        hz i (Finset.mem_univ i))).symm
  let upper (i : Fin n) := if 0 < c i then c i else 0
  let lower (i : Fin n) := if c i < 0 then c i else 0
  have hu (i : Fin n) : c i * x i ≤ upper i := by
    rcases hx i with h | h <;> simp only [h, mul_zero, mul_one, upper] <;>
      split_ifs <;> linarith
  have hl (i : Fin n) : lower i ≤ c i * x i := by
    rcases hx i with h | h <;> simp only [h, mul_zero, mul_one, lower] <;>
      split_ifs <;> linarith
  have zero (i : Fin n) (hi : c i ≠ 0) (he : c i * x i = 0) : x i = 0 :=
    (mul_eq_zero.mp he).resolve_left hi
  have one (i : Fin n) (hi : c i ≠ 0) (he : c i * x i = c i) : x i = 1 := by
    rcases hx i with h | h
    · simp [h] at he
      exact (hi he.symm).elim
    · exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have he := pointwise _ upper hu (by rw [hr, h, Finset.sum_filter])
    exact ⟨fun i hi => one i hi.ne' (by simpa [upper, hi] using he i),
      fun i hi => zero i hi.ne (by simpa [upper, not_lt_of_gt hi] using he i)⟩
  · intro h
    have he := pointwise lower _ hl (by rw [hr, h, Finset.sum_filter])
    exact ⟨fun i hi => one i hi.ne (by simpa [lower, hi] using (he i).symm),
      fun i hi => zero i hi.ne' (by simpa [lower, not_lt_of_gt hi] using (he i).symm)⟩
  · intro h hnon i hi
    have hproduct (j : Fin n) : 0 ≤ c j * x j :=
      mul_nonneg (hnon j) (by rcases hx j with h | h <;> simp [h])
    exact zero i hi.ne'
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hproduct j)).mp (hr.trans h) i (Finset.mem_univ i))
  · intro h hnon i hi
    have hproduct (j : Fin n) : 0 ≤ -(c j * x j) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hnon j)
        (by rcases hx j with h | h <;> simp [h]))
    have hz : ∑ j, -(c j * x j) = 0 := by rw [Finset.sum_neg_distrib, hr, h, neg_zero]
    exact zero i hi.ne (neg_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hproduct j)).mp hz i (Finset.mem_univ i)))
