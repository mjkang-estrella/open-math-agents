import OMAStatements.S_mo_467019

open OMA.S_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hu (x : ℝ) : HasDerivAt u (2*x*u x) x := by
    change HasDerivAt (fun t : ℝ => Real.exp (t^2)) (2*x*Real.exp (x^2)) x
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 x).exp
  have hd (x : ℝ) : deriv u x = 2*x*u x := (hu x).deriv
  have hdd (x : ℝ) : -(deriv (deriv u) x) = -(2+4*x^2)*u x := by
    have h := ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)).mul (hu x)
    have he : deriv u = ((fun _ : ℝ => 2) * id * u) := by
      funext t
      exact hd t
    have hh : deriv (fun y : ℝ => 2 * y * u y) x = _ := h.deriv
    rw [he]
    change -deriv (fun y : ℝ => 2 * y * u y) x = _
    rw [hh]
    simp only [id_eq, Pi.mul_apply]
    ring
  refine ⟨by unfold u; fun_prop, by fun_prop, hdd, ?_⟩
  rintro ⟨c,hc⟩
  have he (x : ℝ) : -(2+4*x^2) = c :=
    mul_right_cancel₀ (Real.exp_pos (x^2)).ne' ((hdd x).symm.trans (hc x))
  have h₀ := he 0
  have h₁ := he 1
  norm_num at h₀ h₁
  linarith
