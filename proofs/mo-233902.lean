import OMAStatements.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have hm : 0 ≤ min w v := le_min hw hv
  have ht : y - x ≤ |t - x| + |t - y| := by
    have h := abs_add_le (t - x) (y - t)
    rw [show t - x + (y - t) = y - x by ring, abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_sub_comm y t] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ min w v * (|t - x| + |t - y|) := mul_le_mul_of_nonneg_left ht hm
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  · intro h
    rw [min_eq_right h, sub_self, abs_zero, mul_zero, zero_add,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · intro h
    rw [min_eq_left h, sub_self, abs_zero, mul_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hxy)]
