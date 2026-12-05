import OMAStatements.S_arxiv_2211_02778

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B p₁ p₂ hp hlt x₁ x₂ h₁ h₂
  have he : (p₂-p₁)*(B x₂-B x₁) ≤ 0 := by linarith [h₁ x₂,h₂ x₁]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (sub_pos.mpr hlt))
