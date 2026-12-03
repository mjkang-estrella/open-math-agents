import OMAStatements.S_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, Pi.single 0 1, ?_, ?_⟩
    · intro h0; have := congrFun h0 0; simp at this
    · simp [Fin.sum_univ_three, Pi.single_apply, h.1]
  · refine ⟨B 0 0, A 0 0, ?_, Pi.single 0 1, ?_, ?_⟩
    · rcases not_and_or.mp h with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · intro h0; have := congrFun h0 0; simp at this
    · simp [Fin.sum_univ_three, Pi.single_apply]
      ring
