import OMAStatements.S_arxiv_2003_14199

open OMA.S_arxiv_2003_14199

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred dist localCost
  dsimp only
  intro x
  refine ⟨rfl,?_⟩
  simp only [isMinOn_iff]
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨⟨hx,rfl⟩,?_⟩
    rintro ⟨z,p⟩ ⟨hz,he⟩
    change positions z = p at he
    subst p
    exact hm z hz
  · rintro ⟨⟨hx,_⟩,hm⟩
    refine ⟨hx,?_⟩
    intro z hz
    exact hm (z,positions z) ⟨hz,rfl⟩
