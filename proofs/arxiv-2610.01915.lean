import OMAStatements.S_arxiv_2610_01915

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01915.main := by
  intro V _ _ H hH
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ H) x hx
    exact mem_iUnion.mpr ⟨⟨y, hmin⟩, hy⟩
  · intro hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp hx
    exact hH hy y.2.1
