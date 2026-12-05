import OMAStatements.S_arxiv_1807_02388

open OMA.S_arxiv_1807_02388 Function

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02388.main := by
  intro I L _ _ X _ f θ γ i j hi hfix m _
  let D := fun x : L => ⁅f i,x⁆
  have hD (x y : L) (a : ℂ) : D (x+a • θ y) = D x + a • θ (D y) := by
    dsimp [D]
    rw [lie_add, lie_smul, θ.map_lie, hfix]
  have H (m : ℕ) (x y : L) (a : ℂ) :
      D^[m] (x+a • θ y) = D^[m] x + a • θ (D^[m] y) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [iterate_succ_apply', ih, hD]
  unfold decoratedGenerator
  rw [dif_pos hi]
  by_cases hj : j ∈ X
  · simp [hj]
  · rw [dif_neg hj, dif_neg hj]
    exact H m _ _ _
