import OMAStatements.S_mo_440451

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have hi : (1:ℤ) ≤ |a-b| := by have := abs_pos.mpr (sub_ne_zero.mpr h); omega
    have hr : (1:ℝ) ≤ |(a:ℝ)-b| := by exact_mod_cast hi
    linarith
  · intro a
    simp
