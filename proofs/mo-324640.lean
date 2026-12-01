import OMAStatements.S_mo_324640

open MvPolynomial

theorem OMA.X_mo_324640.pderiv_ofNat {K : Type} [Field K] (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n : MvPolynomial (Fin 2) K)) = 0 := by
  rw [← map_ofNat C n]
  exact pderiv_C

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have h1 : OMA.S_mo_324640.explicitH a b c d e x y =
      48 * OMA.S_mo_324640.gM (OMA.S_mo_324640.minorMatrix (OMA.S_mo_324640.cat a b c d e)) x y := by
    simp only [OMA.S_mo_324640.explicitH, OMA.S_mo_324640.gM, OMA.S_mo_324640.minorMatrix,
      OMA.S_mo_324640.cat, Fin.sum_univ_three, Matrix.det_fin_two, Matrix.submatrix_apply,
      Matrix.of_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  refine ⟨h1, ?_⟩
  rw [← h1]
  simp only [OMA.S_mo_324640.hessDet, OMA.S_mo_324640.quartic, OMA.S_mo_324640.explicitH]
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, OMA.X_mo_324640.pderiv_ofNat]
  ring
