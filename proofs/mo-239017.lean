import OMAStatements.S_mo_239017

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  refine ⟨?_, by norm_num⟩
  have h1 : deriv (fun w : ℂ => w - 2 * w ^ 2) z = 1 - 4 * z := by
    have := (hasDerivAt_id z).sub (((hasDerivAt_id z).pow 2).const_mul 2)
    exact (this.congr_deriv (by simp; ring)).deriv
  have h2 : deriv (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2)) z = -Complex.I * (1 + 4 * z) := by
    have := ((hasDerivAt_id z).add (((hasDerivAt_id z).pow 2).const_mul 2)).const_mul (-Complex.I)
    exact (this.congr_deriv (by simp; ring)).deriv
  have h3 : deriv (fun w : ℂ => -2 * Complex.I * w ^ 3) z = -2 * Complex.I * (3 * z ^ 2) := by
    have := ((hasDerivAt_id z).pow 3).const_mul (-2 * Complex.I)
    exact (this.congr_deriv (by simp)).deriv
  rw [h1, h2, h3]
  ring_nf
  rw [Complex.I_sq]
  ring
