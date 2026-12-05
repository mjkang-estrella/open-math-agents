import OMAStatements.S_mo_483610

theorem OMA.solution : type_of% @OMA.S_mo_483610.main := by
  intro C c₁ c₂ c₃ f hf
  have hf' : f = fun x => c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + C := funext hf
  have hd (x : ℝ) : deriv f x = c₃ * (3 * x ^ 2) + c₂ * (2 * x) + c₁ := by
    rw [hf']
    have h₃ := ((hasDerivAt_id x).pow 3).const_mul c₃
    have h₂ := ((hasDerivAt_id x).pow 2).const_mul c₂
    have h₁ := (hasDerivAt_id x).const_mul c₁
    simpa using ((((h₃.add h₂).add h₁).add_const C).deriv)
  refine ⟨by simp [hf], fun x => ?_⟩
  rw [hd, hd, hf (x / 2), hf x]
  ring
