import OMAStatements.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have h : f / g - z = (f - z * g) / g := by field_simp
  rw [h, Complex.normSq_div, Complex.normSq_div]
  have hp : 0 < Complex.normSq g := Complex.normSq_pos.mpr hg
  have hf := Complex.normSq_nonneg f
  have hz := Complex.normSq_nonneg z
  have ha : 0 < 1 + Complex.normSq f / Complex.normSq g := by positivity
  have hb : 0 < Complex.normSq f + Complex.normSq g := by positivity
  have hc : 0 < 1 + Complex.normSq z := by positivity
  field_simp
  <;> ring
