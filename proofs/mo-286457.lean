import OMAStatements.S_mo_286457

namespace OMA.Cubic286457
open OMA.S_mo_286457 Matrix

private theorem transfer (P Q U V : M ℚ) (h : P.det * Q.det = 1) :
    P * (-((Q.transpose * U * P).adjugate * (Q.transpose * V * P))) =
      -(U.adjugate * V) * P := by
  simp only [Matrix.adjugate_mul_distrib, mul_neg, neg_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P.adjugate, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
    ← Matrix.mul_assoc Q.transpose.adjugate Q.transpose, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, smul_smul, Matrix.det_transpose, h, one_smul]

private theorem firstTable (a b c d : ℚ) :
    -((S a c).adjugate * T b d) = omega a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, T, omega, Matrix.adjugate_fin_three]

private theorem secondTable (a b c d : ℚ) :
    -((T b d).adjugate * S a c) = theta a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, T, theta, Matrix.adjugate_fin_three] <;> ring

private theorem mapRow (A B : M ℤ) (x : Fin 3 → ℤ) (f : ℤ →+* ℚ) :
    f (rowForm A B x) = rowForm (A.map f) (B.map f) (f ∘ x) := by
  have key (U V : M ℤ) :
      (-(U.transpose.adjugate * V.transpose)).map f =
        -((U.map f).transpose.adjugate * (V.map f).transpose) := by
    change f.mapMatrix (-(U.transpose.adjugate * V.transpose)) = _
    rw [map_neg, map_mul, RingHom.map_adjugate]
    rfl
  have vec (U V : M ℤ) (i : Fin 3) : f (((-(U.transpose.adjugate * V.transpose)).mulVec x) i) =
      ((-((U.map f).transpose.adjugate * (V.map f).transpose)).mulVec (f ∘ x)) i := by
    rw [RingHom.map_mulVec, key]
  unfold rowForm
  rw [f.map_det]
  congr 1
  ext i j
  fin_cases j
  · rfl
  · exact vec A B i
  · exact vec B A i

private theorem mulCols (P : M ℚ) (x y z : Fin 3 → ℚ) :
    P * cols x y z = cols (P.mulVec x) (P.mulVec y) (P.mulVec z) := by
  ext i j
  fin_cases j <;> simp [cols, Matrix.mul_apply, Matrix.mulVec, dotProduct]

end OMA.Cubic286457

open OMA.S_mo_286457 OMA.Cubic286457 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_286457.main := by
  intro K _ _ e a b c d P Q A B e0 e1 e2 bal hA hB x
  let f := Int.castRingHom ℚ
  let X := f ∘ x
  let u := e.equivFun.symm (P.mulVec X)
  let A' := A.map f
  let B' := B.map f
  have sT : (S a c).transpose = S a c := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have tT : (T b d).transpose = T b d := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hAt : A'.transpose = Q.transpose * S a c * P := by
    change A' = _ at hA; rw [hA]; simp [Matrix.transpose_mul, sT, Matrix.mul_assoc]
  have hBt : B'.transpose = Q.transpose * T b d * P := by
    change B' = _ at hB; rw [hB]; simp [Matrix.transpose_mul, tT, Matrix.mul_assoc]
  have hω : P * (-(A'.transpose.adjugate * B'.transpose)) =
      Algebra.leftMulMatrix e (e 1) * P := by
    rw [hAt, hBt, transfer P Q _ _ bal, firstTable, e1]
  have hθ : P * (-(B'.transpose.adjugate * A'.transpose)) =
      Algebra.leftMulMatrix e (e 2) * P := by
    rw [hAt, hBt, transfer P Q _ _ bal, secondTable, e2]
  have hu : (⇑(e.repr u)) = P.mulVec X := by
    rw [← e.equivFun_apply]; exact e.equivFun.apply_symm_apply _
  have hm : P * cols X ((-(A'.transpose.adjugate * B'.transpose)).mulVec X)
        ((-(B'.transpose.adjugate * A'.transpose)).mulVec X) =
      Algebra.leftMulMatrix e u := by
    rw [mulCols, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hω, hθ,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hu,
      Algebra.leftMulMatrix_mulVec_repr, Algebra.leftMulMatrix_mulVec_repr]
    ext i j
    fin_cases j <;> simp [cols, Algebra.leftMulMatrix_eq_repr_mul, e0, mul_comm]
  change f (rowForm A B x) = Algebra.norm ℚ u / P.det
  rw [mapRow, eq_div_iff (show P.det ≠ 0 by intro hz; simp [hz] at bal),
    mul_comm, Algebra.norm_eq_matrix_det e]
  change P.det * _ = _
  exact (Matrix.det_mul P _).symm.trans (congrArg Matrix.det hm)

