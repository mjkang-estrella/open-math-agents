import OMAStatements.S_mo_267858

open Matrix OMA.S_mo_267858

theorem OMA.solution : type_of% @OMA.S_mo_267858.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [mass, damping, diagonal]
  · let B : RealMatrix := !![1, -1; 0, 0]
    have h : stiffness = B.conjTranspose * B := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [stiffness, B, mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  · intro i
    fin_cases i <;> norm_num [stiffness, Fin.sum_univ_two]
  · rintro ⟨P, ⟨T, hT, hM⟩, _, ⟨S, hS, hK⟩⟩
    have hm0 := congrArg (fun A : ComplexMatrix => A 0 0) hM
    have hm1 := congrArg (fun A : ComplexMatrix => A 1 0) hM
    have hk0 := congrArg (fun A : ComplexMatrix => A 0 0) hK
    have hk1 := congrArg (fun A : ComplexMatrix => A 1 0) hK
    simp [mass, diagonal, mul_apply, Fin.sum_univ_two, hT] at hm0 hm1
    simp [stiffness, mul_apply, Fin.sum_univ_two, hS] at hk0 hk1
    have hx : (P : ComplexMatrix) 0 0 = 0 ∨ (P : ComplexMatrix) 1 0 = 0 := by
      apply mul_eq_zero.mp
      linear_combination (P : ComplexMatrix) 0 0 * hm1 - (P : ComplexMatrix) 1 0 * hm0
    have hz : (P : ComplexMatrix) 0 0 = 0 ∧ (P : ComplexMatrix) 1 0 = 0 := by
      rcases hx with h | h
      · exact ⟨h, by simpa [h] using hk0⟩
      · exact ⟨by simpa [h] using hk1, h⟩
    have hi := congrArg (fun A : ComplexMatrix => A 0 0) P.inv_mul
    simpa [mul_apply, Fin.sum_univ_two, hz.1, hz.2] using hi
