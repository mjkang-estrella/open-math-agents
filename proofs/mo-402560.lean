import OMAStatements.S_mo_402560

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_402560.main := by
  let p : ℂ[X] := X - 1
  have hp : p.natDegree = 1 := by
    simpa [p] using (Polynomial.natDegree_X_sub_C (1 : ℂ))
  refine ⟨Ideal.span {p}, ?_, ?_⟩
  · intro h
    have hu := (Ideal.span_singleton_eq_top.mp h).map (evalRingHom 1)
    simpa [p] using hu
  · intro f hf hper hann
    have hdiff : Differentiable ℝ f := (hf 1).differentiable (by simp)
    have hode (t : ℝ) : deriv f t = f t := by
      have hm := hann p (Ideal.subset_span (Set.mem_singleton p)) t
      rw [hp, Finset.sum_range_succ, Finset.sum_range_one] at hm
      simp [p, coeff_sub, coeff_X, coeff_one, iteratedDeriv_succ] at hm
      linear_combination hm
    let g : ℝ → ℂ := (Real.exp ∘ Neg.neg) • f
    have hg (t : ℝ) : HasDerivAt g 0 t := by
      have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul (hdiff t).hasDerivAt
      simpa only [g, Function.comp_apply, mul_neg_one, neg_smul, hode, add_neg_cancel] using hd
    have hconst (t : ℝ) : g t = f 0 := by
      have heq := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
        (fun t => (hg t).deriv) t 0
      simpa [g] using heq
    have hone : Real.exp (-1) • f 0 = f 0 := by
      have hp0 := hper 0
      simp only [zero_add] at hp0
      simpa [g, hp0] using hconst 1
    have hne : Real.exp (-1) - 1 ≠ 0 := by
      have : Real.exp (-1) < 1 := (Real.exp_lt_one_iff.mpr (by norm_num))
      exact sub_ne_zero.mpr this.ne
    have hf0 : f 0 = 0 := by
      have hr : (Real.exp (-1) - 1) • f 0 = 0 := by rw [sub_smul, hone, one_smul, sub_self]
      exact (smul_eq_zero.mp hr).resolve_left hne
    funext t
    have ht : Real.exp (-t) • f t = 0 := (hconst t).trans hf0
    exact (smul_eq_zero.mp ht).resolve_left (Real.exp_pos _).ne'
