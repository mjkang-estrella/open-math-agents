import OMAStatements.S_arxiv_2607_24637

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := by
  open OMA.S_arxiv_2607_24637 Matrix Finset in
  intro X Y _ _ _ _ P Q f π _ _ _ hL hπ
  let F (y : Y) := univ.filter (fun x => f x = y)
  let μ (y : Y) : ℝ := ∑ x ∈ F y, π x
  change Stationary Q μ ∧ _ ∧ _
  have hsum (g : X → ℝ) : (∑ y, ∑ x ∈ F y, g x) = ∑ x, g x := sum_fiberwise univ f g
  have hμ : Stationary Q μ := by
    refine ⟨fun y => sum_nonneg fun x _ => hπ.1 x,(hsum π).trans hπ.2.1,?_⟩
    funext y
    calc
      (μ ᵥ* Q) y = ∑ a, ∑ x ∈ F a, π x * Q a y := by simp [vecMul,dotProduct,μ,sum_mul]
      _ = ∑ x, π x * Q (f x) y := by
        rw [← hsum (fun x => π x * Q (f x) y)]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.1 hx).2]
      _ = ∑ x, ∑ z ∈ F y, π x * P x z := by
        apply sum_congr rfl
        intro x _
        rw [← hL, mul_sum]
      _ = ∑ z ∈ F y, ∑ x, π x * P x z := sum_comm
      _ = μ y := by
        apply sum_congr rfl
        intro z _
        exact congrFun hπ.2.2 z
  refine ⟨hμ,?_,?_⟩
  · intro h y
    change (∑ x ∈ F y, π x) = (F y).card / (Fintype.card X : ℝ)
    simp [h,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  · exact fun ν hν hunique => hunique μ hμ
