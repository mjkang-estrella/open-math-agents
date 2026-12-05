import OMAStatements.S_mo_414249

open OMA.S_mo_414249 Real Set in
theorem OMA.solution : type_of% @OMA.S_mo_414249.main := by
  intro f K hK ε hε
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  let F (y : ℝ) := f (log y / 2) * exp ((log y / 2)^2)
  have cont : ContinuousOn F (Icc (exp (2*a)) (exp (2*b))) := by
    intro y hy
    have hn : y ≠ 0 := ((exp_pos _).trans_le hy.1).ne'
    have hlog := continuousAt_log hn
    exact (((f.continuous.continuousAt.comp (hlog.div_const 2)).mul
      (continuous_exp.continuousAt.comp ((hlog.div_const 2).pow 2))).continuousWithinAt)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ F cont ε hε
  refine ⟨p.natDegree+1, fun n => p.coeff n * exp ((n:ℝ)^2), ?_⟩
  intro x hx
  have hy : exp (2*x) ∈ Icc (exp (2*a)) (exp (2*b)) :=
    ⟨exp_le_exp.mpr (by linarith [ha hx]), exp_le_exp.mpr (by linarith [hb hx])⟩
  have hh := hp _ hy
  have fac : ∑ n ∈ Finset.range (p.natDegree+1), p.coeff n * exp ((n:ℝ)^2) * gaussian (x-(n:ℝ)) =
      p.eval (exp (2*x)) * gaussian x := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    unfold gaussian
    rw [← exp_nat_mul]
    simp only [mul_assoc, ← exp_add]
    congr 2
    ring
  rw [fac]
  have cancel : F (exp (2*x)) * gaussian x = f x := by
    simp [F, gaussian, mul_assoc, ← exp_add]
  rw [← cancel, ← sub_mul, abs_mul]
  have scale : |gaussian x| ≤ 1 := by
    rw [gaussian, abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg x]
  exact ((mul_le_mul_of_nonneg_left scale (abs_nonneg _)).trans_eq (mul_one _)).trans_lt hh
