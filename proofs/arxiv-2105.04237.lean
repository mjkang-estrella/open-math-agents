import OMAStatements.S_arxiv_2105_04237

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04237.main := by
  intros
  exact ⟨BraidedCategory.rightRigidCategoryOfLeftRigidCategory⟩
