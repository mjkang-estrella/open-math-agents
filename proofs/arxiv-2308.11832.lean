import OMAStatements.S_arxiv_2308_11832

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11832.main := by
  intro V _ _ Q hQ hQ2 Φ₂ Ψ
  intro a b Φ Φdual
  have hb : b ^ 2 = (4 - Q ^ 2) / 4 := by
    simp only [b, div_pow]; rw [Real.sq_sqrt (by nlinarith)]; norm_num
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [hb]; simp only [a]; ring
  constructor
  · calc a • Φ + b • Φdual = (a ^ 2 + b ^ 2) • Φ₂ := by simp only [Φ, Φdual]; module
      _ = Φ₂ := by rw [hab, one_smul]
  · calc b • Φ - a • Φdual = (a ^ 2 + b ^ 2) • Ψ := by simp only [Φ, Φdual]; module
      _ = Ψ := by rw [hab, one_smul]
