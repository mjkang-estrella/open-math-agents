import OMAStatements.S_mo_164163

open Matrix OMA.S_mo_164163
open scoped Matrix
theorem OMA.solution : type_of% @OMA.S_mo_164163.main := by
  intro n k m Q B hQ hB
  let A := blockDiagonal (fun _ : Fin k => Q)
  let D := blockDiagonal (fun _ : Fin k => Q⁻¹)
  let S := B*D*Bᵀ
  have hD : D.PosDef := by
    change (blockDiagonal (fun _ : Fin k => Q⁻¹)).PosDef
    rw [← kronecker_one]
    exact hQ.inv.kronecker PosDef.one
  have detUnit := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  have AD : A*D = 1 := by
    dsimp only [A,D]
    rw [← blockDiagonal_mul,Q.mul_nonsing_inv detUnit]
    exact blockDiagonal_one
  have DA : D*A = 1 := by
    dsimp only [A,D]
    rw [← blockDiagonal_mul,Q.nonsing_inv_mul detUnit]
    exact blockDiagonal_one
  refine ⟨?_, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hD.conjTranspose_mul_mul_same (B := Bᵀ) hB
  · intro v
    have hv (w : Fin n × Fin k → ℝ) : D *ᵥ w = solveBlock Q w := by
      funext ij
      rcases ij with ⟨i,j⟩
      simp [D,solveBlock,mulVec,dotProduct,blockDiagonal_apply,Fintype.sum_prod_type,
        ite_mul]
    change (B*D*Bᵀ) *ᵥ v = _
    simp only [← mulVec_mulVec,hv]
  · change fromBlocks A Bᵀ B 0 =
      fromBlocks 1 0 (B * D) 1 * fromBlocks A 0 0 (-S) * fromBlocks 1 (D * Bᵀ) 0 1
    simp only [fromBlocks_multiply, Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero,Matrix.mul_assoc B D A, DA]
    simp [← Matrix.mul_assoc A,AD,S,Matrix.mul_assoc]
