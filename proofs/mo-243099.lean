import OMAStatements.S_mo_243099

open Matrix OMA.S_mo_243099

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  let D : Mat := !![1, 0; 0, -1]
  let A : Mat := !![-1, 0; 0, 1]
  let X : Mat := !![0, 1; 1, 0]
  have hunit : IsUnit X.det := by
    apply isUnit_iff_ne_zero.mpr
    norm_num [X, det_fin_two_of]
  have hXX : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_two, one_apply] <;> decide
  have hinv : X⁻¹ = X := by
    calc
      _ = (X * X) * X⁻¹ := by rw [hXX, one_mul]
      _ = _ := by rw [mul_assoc, mul_nonsing_inv _ hunit, mul_one]
  refine ⟨D, A, X, ?_, ?_, hunit, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [D]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, A, X, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨H, hh⟩
    have he := congrFun (congrFun hh (0 : Fin 2)) (0 : Fin 2)
    simp only [inv_one, one_mul, mul_one, Matrix.sub_apply, Matrix.neg_apply] at he
    simp [D, A, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at he
    linarith
