import OMAStatements.S_mo_358444

open Matrix OMA.S_mo_358444

theorem OMA.solution : type_of% @OMA.S_mo_358444.main := by
  have hR (t : ℚ) : restriction t = !![-2 * t, 4 - 2 * t; 4 - 2 * t, -8] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [restriction, basis, scaledPotential, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hd (t : ℚ) : (restriction t).det = 4 * denominator t := by
    rw [hR, Matrix.det_fin_two_of]
    unfold denominator
    ring
  refine ⟨by norm_num [hd, denominator], ?_, ?_⟩
  · intro t ht
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hd, hR, Matrix.adjugate_fin_two_of]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [transition, basis, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul] <;>
      field_simp [ht] <;> (try unfold denominator) <;> ring
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [transition, denominator, Matrix.one_apply]
