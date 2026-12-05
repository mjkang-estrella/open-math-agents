import OMAStatements.S_arxiv_1807_09640

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t1, t2⟩
    simp [OMA.S_arxiv_1807_09640.inverseBaseChange, OMA.S_arxiv_1807_09640.baseChange]
  · ext p
    constructor
    · rintro ⟨⟨t1, t2⟩, rfl⟩
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (t1 ^ 2 / 2 - 4 * t2)
      obtain ⟨z1, hz1⟩ := IsAlgClosed.exists_eq_mul_self ((t1 + d) / 2)
      obtain ⟨z2, hz2⟩ := IsAlgClosed.exists_eq_mul_self ((t1 - d) / 2)
      refine ⟨(z1, z2), ?_⟩
      have e1 : z1 ^ 2 = (t1 + d) / 2 := by rw [sq, ← hz1]
      have e2 : z2 ^ 2 = (t1 - d) / 2 := by rw [sq, ← hz2]
      simp only [OMA.S_arxiv_1807_09640.restrictedQuotient, OMA.S_arxiv_1807_09640.baseChange,
        Prod.mk.injEq]
      refine ⟨by rw [e1, e2]; ring, ?_, ?_, trivial⟩
      · rw [e1, e2]; linear_combination (1 / 4 : ℂ) * hd
      · have : z1 ^ 2 * z2 ^ 2 = (t1 ^ 2 - d ^ 2) / 4 := by rw [e1, e2]; ring
        have hs : z1 ^ 2 + z2 ^ 2 = t1 := by rw [e1, e2]; ring
        rw [mul_assoc (-(z1 ^ 2 + z2 ^ 2)), this, hs]
        linear_combination (-t1 / 24 : ℂ) * hd
    · rintro ⟨⟨z1, z2⟩, rfl⟩
      refine ⟨(z1 ^ 2 + z2 ^ 2, -(z1 ^ 2 - z2 ^ 2) ^ 2 / 4 + (z1 ^ 2 + z2 ^ 2) ^ 2 / 8), ?_⟩
      simp only [OMA.S_arxiv_1807_09640.restrictedQuotient, OMA.S_arxiv_1807_09640.baseChange,
        Prod.mk.injEq]
      refine ⟨trivial, by ring, by ring, trivial⟩
