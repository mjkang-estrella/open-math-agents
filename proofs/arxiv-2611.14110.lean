import OMAStatements.S_arxiv_2611_14110

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hn hn'
  constructor
  · intro a b v hv
    apply sub_eq_zero.mp
    apply hn
    intro c
    rw [sub_mul,map_sub,hv,sub_self]
  · intro Φ h₂ h₃
    have hm (a b : V) : Φ (a*b) = Φ a * Φ b := by
      apply sub_eq_zero.mp
      apply hn'
      intro d
      obtain ⟨c,rfl⟩ := Φ.surjective d
      rw [sub_mul,map_sub,h₂,h₃,sub_self]
    refine ⟨hm,?_⟩
    obtain ⟨x,hx⟩ := Φ.surjective 1
    have he := hm 1 x
    simpa [hx] using he.symm
