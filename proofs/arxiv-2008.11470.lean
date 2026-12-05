import OMAStatements.S_arxiv_2008_11470

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  split_ifs with hz
  · subst hz
    simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc : Complex.I * (Real.pi : ℂ) * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) hz
    rw [integral_exp_mul_complex hc, Complex.sin]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
