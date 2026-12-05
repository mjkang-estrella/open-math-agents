import OMAStatements.S_mo_188432

open OMA.S_mo_188432
open scoped Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188432.main) := by
  intro h
  obtain ⟨inst, h⟩ := h 2 1 (by decide) (by decide)
  letI : MetricSpace (SubspaceK 2 1) := inst
  let e : Fin 2 → ℝ := ![1, 0]
  let f : Fin 2 → ℝ := ![0, 1]
  let U : SubspaceK 2 1 :=
    ⟨Submodule.span ℝ {e}, finrank_span_singleton (by intro he; have hh := congrFun he 0; norm_num [e] at hh)⟩
  let V : SubspaceK 2 1 :=
    ⟨Submodule.span ℝ {f}, finrank_span_singleton (by intro hf; have hh := congrFun hf 1; norm_num [f] at hh)⟩
  have hUV : U ≠ V := by
    intro he
    have he' : (U : SubspaceK 2 1).val = V.val := congrArg Subtype.val he
    have hm : e ∈ U.val := Submodule.subset_span (by simp)
    rw [he'] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc' := congrFun hc 0
    norm_num [e, f] at hc'
  obtain ⟨δ, hδ, hδ'⟩ := h (dist U V) (dist_pos.mpr hUV)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have hDen : 0 < 2 * (‖M‖ + 1) := by positivity
  let t := δ / (2 * (‖M‖ + 1))
  have ht : 0 < t := div_pos hδ hDen
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; t, 1]
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by norm_num [A, Matrix.det_fin_two])
  let b := Matrix.GeneralLinearGroup.mkOfDetNeZero B (by norm_num [B, Matrix.det_fin_two])
  have hsub : A - B = t • M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hclose : dist (a : Matrix (Fin 2) (Fin 2) ℝ) b < δ := by
    change dist A B < δ
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change δ / (2 * (‖M‖ + 1)) * ‖M‖ < δ
    rw [div_mul_eq_mul_div, div_lt_iff₀ hDen]
    nlinarith only [norm_nonneg M, hδ, mul_nonneg hδ.le (norm_nonneg M)]
  have invariant (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hv : Q.mulVec v = v) :
      IsInvariant Q (Submodule.span ℝ {v}) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [Matrix.mulVec_smul, hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hAu : IsInvariant A U.val := by
    apply invariant
    funext i
    fin_cases i <;> norm_num [A, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBv : IsInvariant B V.val := by
    apply invariant
    funext i
    fin_cases i <;> norm_num [B, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (lt_irrefl _ (hδ' a b U V hclose hAu hBv))
