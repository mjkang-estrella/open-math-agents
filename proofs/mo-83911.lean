import OMAStatements.S_mo_83911

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_83911.main := by
  intro K _ _
  refine ⟨fun M => ?_, ?_, fun M => ?_⟩
  · simp [Matrix.adjugate_adjugate' M]
  · let M : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
    refine ⟨M, fun h => ?_⟩
    have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) h
    simpa [M, Matrix.adjugate_fin_two] using h₀
  · have hsum : M + M.adjugate = algebraMap K (Matrix (Fin 2) (Fin 2) K) M.trace := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.algebraMap_eq_diagonal] <;> ring
    have hprod : M * M.adjugate = algebraMap K (Matrix (Fin 2) (Fin 2) K) M.det := by
      rw [M.mul_adjugate, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.charpoly_fin_two]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, ← hprod, ← hsum, map_add, map_mul]
    rw [sub_mul, mul_sub, mul_sub, Polynomial.X_mul_C]
    noncomm_ring
