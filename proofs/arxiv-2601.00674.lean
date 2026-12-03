import OMAStatements.S_arxiv_2601_00674

open OMA.S_arxiv_2601_00674

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f habcd hae hec hbf hfd
  have one (a b c d : ℤ) (h : LinkedBefore a b c d) (r : Multisegment) :
      Below (merged a b c d + r) (seg a b + seg c d + r) :=
    Relation.ReflTransGen.single (Step.merge a b c d r h)
  obtain ⟨hac, hcb, hbd⟩ := habcd
  constructor
  · intro habef
    have haee : a < e := habef.1
    refine ⟨?_, ?_⟩
    · by_cases hec' : e = c
      · subst e
        by_cases hfd' : f = d
        · subst f
          exact Relation.ReflTransGen.refl
        · have h : LinkedBefore a f c d := ⟨hac, by omega, by omega⟩
          simpa only [merged, add_assoc, add_left_comm, add_comm] using one a f c d h (seg c b)
      · have h₁ : LinkedBefore e b c d := ⟨by omega, hcb, hbd⟩
        have s₁ : Below (merged e b c d + seg a f) (merged a b e f + seg c d) := by
          simpa only [merged, add_assoc, add_left_comm, add_comm] using one e b c d h₁ (seg a f)
        by_cases hfd' : f = d
        · subst f
          simpa only [merged, add_assoc, add_left_comm, add_comm] using s₁
        · have h₂ : LinkedBefore a f e d := ⟨haee, by omega, by omega⟩
          have s₂ : Below (merged a b c d + seg e f) (merged e b c d + seg a f) := by
            simpa only [merged, add_assoc, add_left_comm, add_comm] using one a f e d h₂ (seg c b)
          exact Relation.ReflTransGen.trans s₁ s₂
    · simpa only [add_assoc, add_left_comm, add_comm] using one a b e f habef (seg c d)
  · intro hefcd
    have hech : e < c := hefcd.1
    refine ⟨?_, ?_⟩
    · by_cases hae' : a = e
      · subst e
        by_cases hbf' : b = f
        · subst f
          simpa only [Below, merged, add_assoc, add_left_comm, add_comm] using
            (Relation.ReflTransGen.refl : Below (seg a d + seg c b + seg a b) _)
        · have h : LinkedBefore a b c f := ⟨hac, hcb, by omega⟩
          simpa only [merged, add_assoc, add_left_comm, add_comm] using one a b c f h (seg a d)
      · have h₁ : LinkedBefore a b e d := ⟨by omega, by omega, hbd⟩
        have s₁ : Below (merged a b e d + seg c f) (merged e f c d + seg a b) := by
          simpa only [merged, add_assoc, add_left_comm, add_comm] using one a b e d h₁ (seg c f)
        by_cases hbf' : b = f
        · subst f
          simpa only [merged, add_assoc, add_left_comm, add_comm] using s₁
        · have h₂ : LinkedBefore e b c f := ⟨hech, hcb, by omega⟩
          have s₂ : Below (merged a b c d + seg e f) (merged a b e d + seg c f) := by
            simpa only [merged, add_assoc, add_left_comm, add_comm] using one e b c f h₂ (seg a d)
          exact Relation.ReflTransGen.trans s₁ s₂
    · simpa only [add_assoc, add_left_comm, add_comm] using one e f c d hefcd (seg a b)
