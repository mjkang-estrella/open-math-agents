import OMAStatements.S_arxiv_2105_00737

open OMA.S_arxiv_2105_00737 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00737.main := by
  intro n m a b α κ t x y _ _ _ _ _ _
  dsimp only
  have he : interaction n m a b α κ t x y m n = interaction n m a b α κ t x y n m := by
    funext z
    unfold interaction
    ring
  simp [he, hasSum_zero]
