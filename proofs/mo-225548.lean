import OMAStatements.S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  by_contra hb
  have ha : z.re = 0 := by
    have : z.im * (2 * z.re * (1 + k ^ 2)) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hb
    · have hk : (0:ℝ) < 1 + k ^ 2 := by positivity
      nlinarith
  rw [ha] at hre
  nlinarith [sq_nonneg z.im, sq_nonneg k, sq_nonneg (k * z.im)]
