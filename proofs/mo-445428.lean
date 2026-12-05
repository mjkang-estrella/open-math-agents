import OMAStatements.S_mo_445428

open OMA.S_mo_445428 Complex

theorem OMA.solution : type_of% @OMA.S_mo_445428.main := by
  intro s hs h₁
  have simplify (z : ℂ) (hz : z ≠ 0) :
      V z * Bplus z = -2 * (Gammaℝ z)⁻¹ * riemannZeta (1-z) := by
    have hbase : z * (z/2)⁻¹ = 2 := by
      field_simp
    unfold V Bplus Gammaℝ
    rw [Gamma_add_one (z / 2) (div_ne_zero hz (by norm_num)),
      div_eq_mul_inv, mul_inv_rev, mul_inv_rev, neg_div, Complex.cpow_neg, inv_inv]
    calc
      _ = -(z * (z/2)⁻¹) * ((Real.pi : ℂ)^(z/2) * (Gamma (z/2))⁻¹) * riemannZeta (1-z) := by
        ring
      _ = _ := by rw [hbase]; ring
  have hs' : 1-s ≠ 0 := sub_ne_zero.mpr h₁.symm
  rw [simplify s hs, simplify (1-s) hs', riemannZeta_def_of_ne_zero hs',
    show 1-(1-s) = s by ring, riemannZeta_def_of_ne_zero hs, completedRiemannZeta_one_sub]
  ring
