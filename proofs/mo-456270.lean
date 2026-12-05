import OMAStatements.S_mo_456270

theorem OMA.solution : type_of% @OMA.S_mo_456270.main := by
  constructor
  · intro x
    simpa [Pi.pow_def, id_def] using (((hasDerivAt_id x).pow 2).const_add 1)
  · intro K hK
    refine ⟨1 / (2*K+1), by positivity, ?_⟩
    intro x hx
    have h := (lt_div_iff₀ (by positivity)).mp hx
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (by positivity : 0 ≤ 1+x^2)]
    nlinarith [abs_nonneg x, sq_nonneg x]
