import OMAStatements.S_arxiv_2307_02515

open OMA.S_arxiv_2307_02515 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hbound hx hy hz ε hε
  have hδ : 0 < ε / (3 * C) := by positivity
  have hU : {n | ε / (3 * C) < ‖x n - x₀‖} ⊔ {n | ε / (3 * C) < ‖y n - y₀‖} ⊔
      {n | ε / (3 * C) < ‖z n - z₀‖} ∈ I :=
    I.sup_mem (I.sup_mem (hx _ hδ) (hy _ hδ)) (hz _ hδ)
  apply I.lower _ hU
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  simp only [Set.sup_eq_union, Set.mem_union, Set.mem_setOf_eq]
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
  have := hbound n
  have hsum : C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖) ≤ C * (3 * (ε / (3 * C))) := by
    apply mul_le_mul_of_nonneg_left _ hC.le; linarith
  have e : C * (3 * (ε / (3 * C))) = ε := by field_simp
  linarith
