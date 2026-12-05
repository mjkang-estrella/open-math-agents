import OMAStatements.S_mo_84604

namespace OMA.X_mo_84604

theorem lo (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b / (a + b) ≤ min a b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · rw [← h, div_zero]; exact le_min ha hb
  · rw [div_le_iff₀ h]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; nlinarith
    · rw [min_eq_right hab]; nlinarith

theorem hi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ 2 * (a * b / (a + b)) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have ha0 : a = 0 := by linarith
    rw [ha0]; simp
  · rw [mul_div_assoc', le_div_iff₀ h]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; nlinarith
    · rw [min_eq_right hab]; nlinarith

end OMA.X_mo_84604

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ a b ha hb
  refine ⟨⟨Finset.sum_le_sum fun x _ => OMA.X_mo_84604.lo _ _ (ha x) (hb x), ?_⟩, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => OMA.X_mo_84604.hi _ _ (ha x) (hb x)
  · intro c hc
    simp
    linarith
