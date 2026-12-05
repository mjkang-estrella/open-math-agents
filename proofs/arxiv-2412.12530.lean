import OMAStatements.S_arxiv_2412_12530

open OMA.S_arxiv_2412_12530

namespace OMA.X_arxiv_2412_12530

theorem dkink (lam x : ℝ) : deriv (kink lam) x = lam ^ 2 / Real.cosh (lam * x) ^ 2 := by
  have hc : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : HasDerivAt (fun y => lam * y) lam x := by simpa using (hasDerivAt_id x).const_mul lam
  have hs := (Real.hasDerivAt_sinh (lam * x)).comp x h1
  have hco := (Real.hasDerivAt_cosh (lam * x)).comp x h1
  have hq := (hs.div hco hc).const_mul lam
  have hk : kink lam = fun y => lam * (Real.sinh (lam * y) / Real.cosh (lam * y)) := by
    funext y; simp [kink, Real.tanh_eq_sinh_div_cosh]
  have hq' : HasDerivAt (fun y => lam * (Real.sinh (lam * y) / Real.cosh (lam * y))) _ x := hq
  rw [hk, hq'.deriv]
  simp only [Function.comp]
  have := Real.cosh_sq (lam * x)
  field_simp
  linear_combination (lam ^ 2) * this

end OMA.X_arxiv_2412_12530

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_12530.main := by
  intro lam _
  have hsq : ∀ x, Real.cosh (lam * x) ^ 2 = Real.sinh (lam * x) ^ 2 + 1 := fun x => Real.cosh_sq _
  constructor
  · funext x
    have hc : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [miuraMinus, OMA.X_arxiv_2412_12530.dkink, kink, Real.tanh_eq_sinh_div_cosh, Pi.zero_apply]
    field_simp
    linear_combination (-lam ^ 2) * hsq x
  · funext x
    have hc : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [miuraPlus, OMA.X_arxiv_2412_12530.dkink, kink, soliton, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination (-1 : ℝ) * hsq x
