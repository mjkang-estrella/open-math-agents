import OMAStatements.S_mo_468423

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hmul hsub
  have e1 : e 1 = 1 := by
    have h : e 1 * e 1 = e 1 := by rw [← hmul, mul_one]
    by_contra hne
    have h0 : e 1 = 0 := by
      have : e 1 * (e 1 - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd (sub_eq_zero.mp h') hne
    have : e 0 = e 1 := by
      rw [show e 0 = e (0 * 1) by rw [zero_mul], hmul, h0, mul_zero]
    exact zero_ne_one (e.injective this)
  have e0 : e 0 = 0 := by
    have := hsub 1
    rw [sub_self, e1, sub_self] at this
    exact this
  have sq : ∀ {K : Type} [DivisionRing K] (z : K), z * z = 1 → z = 1 ∨ z = -1 := by
    intro K _ z hz
    have : (z - 1) * (z + 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, hz, mul_one, one_mul, mul_one]; abel
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have em1 : e (-1) = -1 := by
    set x := e.symm (-1) with hxdef
    have hx : e x = -1 := e.apply_symm_apply _
    have hxx : x * x = 1 := e.injective (by rw [hmul, hx, neg_one_mul, neg_neg, e1])
    rcases sq x hxx with h | h
    · rw [h, e1] at hx
      have h2 : e (-1) * e (-1) = 1 := by rw [← hmul, neg_one_mul, neg_neg, e1]
      rcases sq (e (-1)) h2 with h3 | h3
      · rw [h3]; exact hx
      · exact h3
    · rw [← h]; exact hx
  intro x y
  by_cases hy : y = 0
  · rw [hy, add_zero, e0, add_zero]
  · have hey : e y ≠ 0 := fun h => hy (e.injective (by rw [h, e0]))
    have hxy : x + y = y * (1 - (-1) * (y⁻¹ * x)) := by
      rw [neg_one_mul, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hy, one_mul,
        add_comm]
    have hinv : e y⁻¹ = (e y)⁻¹ := by
      have h : e y * e y⁻¹ = 1 := by rw [← hmul, mul_inv_cancel₀ hy, e1]
      exact eq_inv_of_mul_eq_one_right h
    rw [hxy, hmul, hsub, hmul, hmul, em1, hinv, neg_one_mul, sub_neg_eq_add, mul_add, mul_one,
      ← mul_assoc, mul_inv_cancel₀ hey, one_mul, add_comm]
