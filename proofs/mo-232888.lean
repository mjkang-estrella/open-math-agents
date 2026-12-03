import OMAStatements.S_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have hd (e : ℝ) : deriv (fun y => u y + e*v y) x = deriv u x + e * deriv v x :=
    (hu.hasDerivAt.add (hv.hasDerivAt.const_mul e)).deriv
  simp_rw [hd]
  have h₁ : HasDerivAt (fun e : ℝ => u x + e*v x) (v x) 0 := by
    simpa only [mul_one, mul_comm, id_eq] using (((hasDerivAt_id (0 : ℝ)).const_mul (v x)).const_add (u x))
  have h₂ : HasDerivAt (fun e : ℝ => deriv u x + e*deriv v x) (deriv v x) 0 := by
    simpa only [mul_one, mul_comm, id_eq] using (((hasDerivAt_id (0 : ℝ)).const_mul (deriv v x)).const_add (deriv u x))
  simpa [mul_comm, add_comm] using (h₁.mul h₂).deriv
