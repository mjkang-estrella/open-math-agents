import OMAStatements.S_arxiv_2503_13692

open OMA.S_arxiv_2503_13692

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13692.main := by
  intro A B _ M hminor
  funext n
  ext f
  constructor
  · intro hf k r hr
    choose α hα using hr
    have he : (fun y => f (fun i => r i y)) = fun y => f (y ∘ α) := by
      funext y
      congr 1
      funext i
      exact (congrFun (hα i) y).symm
    rw [he]
    exact hminor n k f hf α
  · intro hf
    exact hf n (fun i x => x i) fun i => ⟨i,rfl⟩
