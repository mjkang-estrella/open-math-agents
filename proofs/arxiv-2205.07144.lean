import OMAStatements.S_arxiv_2205_07144

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144.main := by
  intro α ρ q₀ q₁ hα0 hα1 hρ0 hρ1 hαρ hq₀ h1 h2
  have he : 0 < Real.exp (-α) := Real.exp_pos _
  have hq₁ : 0 ≤ q₁ := le_trans (mul_nonneg he.le hq₀) h1
  nlinarith [mul_nonneg hq₁ hρ0, mul_nonneg hq₀ (sub_nonneg.mpr hρ1)]
