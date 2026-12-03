import OMAStatements.S_mo_304445

open Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  have hi : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have hz : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have hd : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s))
      (2 * (deriv riemannZeta 0 * 2)) 0 := by
    have hcomp := (show HasDerivAt riemannZeta (deriv riemannZeta 0) (2 * (0 : ℂ)) by rw [mul_zero]; exact hz).comp 0 hi
    exact hcomp.const_mul 2
  rw [hd.deriv, deriv_riemannZeta_zero] at h
  let a : ℂ := 2 * Real.pi
  have ha : a ≠ 0 := by
    change (2 : ℂ) * (Real.pi : ℂ) ≠ 0
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  change Complex.exp (-(2 * (-Complex.log a / 2 * 2))) = a at h
  rw [show -(2 * (-Complex.log a / 2 * 2)) = Complex.log a + Complex.log a by ring,
    Complex.exp_add, Complex.exp_log ha] at h
  have hp : a = 1 := mul_left_cancel₀ ha (h.trans (mul_one a).symm)
  have hre := congrArg Complex.re hp
  simp [a] at hre
  linarith [Real.pi_gt_three]
