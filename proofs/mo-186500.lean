import OMAStatements.S_mo_186500

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_186500.A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_186500.B]
  · simp [OMA.S_mo_186500.A, Matrix.det_fin_two]
  · simp [OMA.S_mo_186500.B, Matrix.det_fin_two]
  · intro h; have := congrFun (congrFun h 0) 0; simp [OMA.S_mo_186500.B] at this
  · intro h; have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_186500.A, OMA.S_mo_186500.B, Matrix.mul_apply, Fin.sum_univ_two] at this
