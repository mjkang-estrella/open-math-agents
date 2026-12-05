import OMAStatements.S_arxiv_2112_02247

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_02247.main := by
  intro a b γ hab hcont hend hcross t ht x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  by_contra hcon
  rw [not_le] at hcon
  have hsub : Set.Icc t b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ht.1
  have hf : ContinuousOn (fun s => γ y s - γ x s) (Set.Icc t b) :=
    ((hcont y).mono hsub).sub ((hcont x).mono hsub)
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun s => γ y s - γ x s) t) ((fun s => γ y s - γ x s) b) := by
    simp only [Set.mem_Ioo, hend]; constructor <;> linarith
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo ht.2 hf h0
  have hu' : u ∈ Set.Ioo a b := ⟨lt_of_le_of_lt ht.1 hu.1, hu.2⟩
  exact hcross x y hlt.ne u hu' (by simp only at hu0; linarith)
