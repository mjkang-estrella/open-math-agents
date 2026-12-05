import OMAStatements.S_arxiv_2403_04911

open OMA.S_arxiv_2403_04911 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911.main := by
  intro d k hk
  have hdot : k ⬝ᵥ k ≠ 0 := by
    intro h
    apply hk
    ext i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun j _ => mul_self_nonneg (k j))).mp h i (Finset.mem_univ i)
    exact (mul_self_eq_zero.mp hz)
  have eval (v : Fin d → ℝ) : leray k v = v - ((k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ v)) • k := by
    ext i
    simp [leray, dotProductBilin, mul_assoc]
  have hker : LinearMap.ker (leray k) = Submodule.span ℝ {k} := by
    apply le_antisymm
    · intro v hv
      have h := LinearMap.mem_ker.mp hv
      rw [eval, sub_eq_zero] at h
      exact Submodule.mem_span_singleton.mpr ⟨_, h.symm⟩
    · apply Submodule.span_le.mpr
      intro v hv
      rcases Set.mem_singleton_iff.mp hv with rfl
      apply LinearMap.mem_ker.mpr
      rw [eval, inv_mul_cancel₀ hdot, one_smul, sub_self]
  refine ⟨hker, ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker (leray k)
  rw [hker, finrank_span_singleton hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega
