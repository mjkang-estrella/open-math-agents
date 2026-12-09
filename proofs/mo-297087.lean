import OMAStatements.S_mo_297087

open OMA.S_mo_297087

private lemma length_at_origin (i : Fin 3) :
    totalLengths i 0 = 1 := by
  fin_cases i <;> norm_num [totalLengths]

private lemma length_derivative_at_origin (i j : Fin 3) :
    partialDerivative (totalLengths i) j 0 = if i = 2 ∧ j = 0 then 1 else 0 := by
  by_cases hi : i = 2
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [partialDerivative, totalLengths, Real.deriv_exp]
    · simp [partialDerivative, totalLengths, hj, Function.update_of_ne (Ne.symm hj)]
  · simp [partialDerivative, totalLengths, hi]

private lemma connection_at_origin (i j k : Fin 3) :
    connectionCoefficient totalLengths 0 i j k =
      if i = 2 ∧ j = 0 ∧ k = 2 then 1
      else if i = 2 ∧ j = 2 ∧ k = 0 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [connectionCoefficient, frameBracket, length_derivative_at_origin, length_at_origin,
      Fin.ext_iff]

private def constantSpinor : Spinor := ![1, 0]

private lemma base_constant (q : Coordinates 2) :
    dirac baseLengths baseGamma (fun _ => constantSpinor) q = 0 := by
  simp [dirac, baseLengths, connectionCoefficient, frameBracket, partialDerivative]

private lemma clifford_x (v : Spinor) :
    (gamma 0).mulVec v = ![Complex.I * v 0, -Complex.I * v 1] := by
  change (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = _
  funext a
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma clifford_z (v : Spinor) :
    (gamma 2).mulVec v = ![Complex.I * v 1, Complex.I * v 0] := by
  change (!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = _
  funext a
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma total_constant :
    dirac totalLengths gamma (fun _ => constantSpinor) 0 0 = Complex.I / 2 := by
  have operator : dirac totalLengths gamma (fun _ => constantSpinor) 0 =
      (gamma 2).mulVec ((1 / 4 : ℂ) • (gamma 0).mulVec ((gamma 2).mulVec constantSpinor) +
        (-1 / 4 : ℂ) • (gamma 2).mulVec ((gamma 0).mulVec constantSpinor)) := by
    simp only [dirac, Fin.sum_univ_three, connection_at_origin, deriv_const, zero_div]
    norm_num [Fin.ext_iff, Matrix.vecHead, Matrix.vecTail]
  rw [operator]
  simp only [clifford_z, clifford_x, constantSpinor, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [Complex.I_mul_I]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_297087.main := by
  refine ⟨?_, ?_, fun _ => constantSpinor, contDiff_const, base_constant, 0, ?_⟩
  · intro q
    funext i
    fin_cases i <;> rfl
  · intro p
    simp [baseLengths, totalLengths, Real.exp_pos]
  · intro vanishes
    have component := congrFun vanishes 0
    change dirac totalLengths gamma (fun _ => constantSpinor) 0 0 = 0 at component
    rw [total_constant] at component
    exact (div_ne_zero Complex.I_ne_zero (by norm_num)) component
