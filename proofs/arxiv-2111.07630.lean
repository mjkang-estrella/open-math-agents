import OMAStatements.S_arxiv_2111_07630

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630.main := by
  intro u a b hu hub
  have h₁ : (crossProduct u b) ⬝ᵥ (crossProduct u b) = b ⬝ᵥ b := by
    rw [cross_dot_cross, hu, hub, dotProduct_comm b u, hub]
    ring
  have h₂ : a ⬝ᵥ (crossProduct u b) = -(u ⬝ᵥ (crossProduct a b)) := by
    simp [cross_apply, Matrix.vecHead, Matrix.vecTail]
    ring
  have h₃ : (crossProduct u b) ⬝ᵥ a = -(u ⬝ᵥ (crossProduct a b)) :=
    (dotProduct_comm _ _).trans h₂
  constructor
  · simp only [sub_dotProduct, dotProduct_sub, h₁, h₂, h₃]
    ring
  · simp only [add_dotProduct, dotProduct_add, h₁, h₂, h₃]
    ring
