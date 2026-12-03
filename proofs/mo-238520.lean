import OMAStatements.S_mo_238520

open OMA.S_mo_238520

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hx
  have hv (u v : ℝ) : deriv (fun w => L R k u w) v = 6 * v := by
    have h := ((hasDerivAt_pow 2 v).const_mul (3 : ℝ)).add_const (R / 2 * u ^ 2)
    have h' := h.sub_const (k / 4 * u ^ 4)
    rw [show (fun w => L R k u w) =
        fun w => 3 * w^2 + R / 2 * u^2 - k / 4 * u^4 from rfl, h'.deriv]
    norm_num <;> ring
  have hu (u v : ℝ) : deriv (fun w => L R k w v) u = R * u - k * u ^ 3 := by
    have h := ((hasDerivAt_pow 2 u).const_mul (R / 2)).const_add (3 * v ^ 2)
    have h' : HasDerivAt (fun w => L R k w v) _ u :=
      h.sub ((hasDerivAt_pow 4 u).const_mul (k / 4))
    rw [h'.deriv]
    norm_num <;> ring
  simp only [hv, hu]
  rw [(hx.hasDerivAt.const_mul 6).deriv]
  ring
