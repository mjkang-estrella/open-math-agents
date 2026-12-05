import OMAStatements.S_arxiv_2101_00482

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00482.main := by
  intro k ι _ _ w e F hF
  have hE := hF.sum_weight_X_mul_pderiv
  refine ⟨hE, fun he => ?_⟩
  apply Submodule.span_insert_eq_span
  have hmem : (e • F : MvPolynomial ι k) ∈ Ideal.span (Set.range fun i ↦ pderiv i F) := by
    rw [← hE]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [nsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have : F = C ((e : k)⁻¹) * (e • F) := by
    rw [nsmul_eq_mul, ← mul_assoc, show ((e : MvPolynomial ι k)) = C (e : k) by simp, ← C_mul,
      inv_mul_cancel₀ he, C_1, one_mul]
  have h2 := Ideal.mul_mem_left _ (C ((e : k)⁻¹)) hmem
  rw [← this] at h2
  exact h2
