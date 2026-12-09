import OMAStatements.S_mo_373573

open OMA.S_mo_373573
open scoped Matrix Matrix.Norms.Elementwise ContDiff

private def outer (v w : Vec) : Mat :=
  Matrix.vecMulVec v (star w)

private theorem outer_entry (v w : Vec) (i j : Fin 3) :
    outer v w i j = v i * star (w j) := rfl

private theorem outer_conjTranspose (v w : Vec) :
    (outer v w)ᴴ = outer w v := by
  ext i j
  simp [outer_entry, Matrix.conjTranspose_apply, mul_comm]

private theorem outer_product (a b c d : Vec) :
    outer a b * outer c d = hermitian b c • outer a d := by
  simp [outer, hermitian, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

private theorem outer_action (a b c : Vec) :
    outer a b *ᵥ c = hermitian b c • a := by
  ext i
  simp [outer, hermitian, Matrix.vecMulVec_mulVec, mul_comm]

private theorem outer_smul_left (c : ℂ) (a b : Vec) :
    outer (c • a) b = c • outer a b := by
  exact Matrix.smul_vecMulVec _ _ _

private theorem outer_smul_right (c : ℂ) (a b : Vec) :
    outer a (c • b) = star c • outer a b := by
  simp [outer, Matrix.vecMulVec_smul]

private theorem hermitian_star (a b : Vec) :
    star (hermitian a b) = hermitian b a := by
  simp [hermitian, dotProduct, mul_comm]

private theorem hermitian_smul_left (c : ℂ) (a b : Vec) :
    hermitian (c • a) b = star c * hermitian a b := by
  simp [hermitian, smul_dotProduct, smul_eq_mul]

private theorem hermitian_smul_right (c : ℂ) (a b : Vec) :
    hermitian a (c • b) = c * hermitian a b := by
  simp [hermitian, dotProduct_smul, smul_eq_mul]

private noncomputable def connection (z v : Vec) : Mat :=
  outer z v - outer v z + (hermitian z v / 2) • (1 + outer z z)

private noncomputable def connectionDerivative (z v w : Vec) : Mat :=
  outer v w - outer w v + (hermitian v w / 2) • (1 + outer z z) +
    (hermitian z w / 2) • (outer v z + outer z v)

private theorem connection_smooth : ContDiff ℝ ∞ (Function.uncurry connection) := by
  change ContDiff ℝ ∞ (fun p : Vec × Vec => fun i j => connection p.1 p.2 i j)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [connection, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    outer_entry, hermitian, dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def, ← Complex.conjCLE_apply]
  fun_prop

private theorem connection_add (z v w : Vec) :
    connection z (v + w) = connection z v + connection z w := by
  ext i j
  simp [connection, Matrix.smul_apply, outer_entry, hermitian, dotProduct, Fin.sum_univ_three]
  ring

private theorem connection_smul (z v : Vec) (r : ℝ) :
    connection z (r • v) = r • connection z v := by
  ext i j
  simp [connection, Matrix.smul_apply, outer_entry, hermitian, dotProduct, Fin.sum_univ_three,
    Complex.real_smul]
  ring

private theorem connection_unitary (z v : Vec) (hz : hermitian z z = 1)
    (hv : (hermitian z v).re = 0) :
    (connection z v)ᴴ = - connection z v ∧ connection z v *ᵥ z = -v := by
  have hstar : star (hermitian z v) = -hermitian z v := by
    apply Complex.ext <;> simp [hv]
  have hvz : hermitian v z = -hermitian z v := (hermitian_star z v).symm.trans hstar
  constructor
  · simp [connection, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, outer_conjTranspose, hstar]
    ext i j
    simp [Matrix.smul_apply]
    ring
  · simp [connection, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      outer_action, hz, hvz]
    module

private theorem connection_deriv (z v w : Vec) :
    deriv (fun t : ℝ => connection (z + t • v) w) 0 = connectionDerivative z v w := by
  let D := connectionDerivative z v w
  let Q : Mat := (hermitian v w / 2) • (outer v z + outer z v) +
    (hermitian z w / 2) • outer v v
  let C : Mat := (hermitian v w / 2) • outer v v
  have expansion (t : ℝ) :
      connection (z + t • v) w = connection z w + t • D + (t ^ 2) • Q + (t ^ 3) • C := by
    ext i j
    simp [D, Q, C, connectionDerivative, connection, Matrix.smul_apply, outer_entry,
      hermitian, dotProduct, Fin.sum_univ_three, Complex.real_smul]
    ring
  rw [funext expansion]
  apply HasDerivAt.deriv
  change HasDerivAt (fun t : ℝ => fun i j : Fin 3 =>
    connection z w i j + t • D i j + (t ^ 2) • Q i j + (t ^ 3) • C i j)
    (fun i j : Fin 3 => D i j) 0
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  have ht := hasDerivAt_id (0 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => t • D i j) (D i j) 0 := by
    simpa using ht.smul_const (D i j)
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2) • Q i j) 0 0 := by
    simpa using (ht.pow 2).smul_const (Q i j)
  have h3 : HasDerivAt (fun t : ℝ => (t ^ 3) • C i j) 0 0 := by
    simpa using (ht.pow 3).smul_const (C i j)
  simpa only [add_zero] using
    (((h1.const_add (connection z w i j)).fun_add h2).fun_add h3)

private theorem curvature_horizontal (z v w : Vec) (hz : hermitian z z = 1)
    (hv : hermitian z v = 0) (hw : hermitian z w = 0) :
    curvature connection z v w =
      outer v w - outer w v +
        ((hermitian v w - hermitian w v) / 2) • (1 - outer z z) := by
  have hv' : hermitian v z = 0 := by rw [← hermitian_star, hv, star_zero]
  have hw' : hermitian w z = 0 := by rw [← hermitian_star, hw, star_zero]
  unfold curvature
  rw [connection_deriv, connection_deriv]
  simp only [connectionDerivative, connection,
    hv, hw, zero_div, zero_smul, add_zero, sub_mul, mul_sub, outer_product,
    hv', hw', hz, one_smul, sub_zero, zero_sub]
  module

private theorem curvature_reeb (z w : Vec) (hz : hermitian z z = 1)
    (hw : hermitian z w = 0) : curvature connection z (Complex.I • z) w = 0 := by
  have hw' : hermitian w z = 0 := by rw [← hermitian_star, hw, star_zero]
  have h (c : ℂ) (M N : Mat) : (c • M) * N = c • (M * N) := smul_mul_assoc ..
  have h' (c : ℂ) (M N : Mat) : M * (c • N) = c • (M * N) := mul_smul_comm ..
  unfold curvature
  rw [connection_deriv, connection_deriv]
  simp only [connectionDerivative, connection,
    outer_smul_left, outer_smul_right, hermitian_smul_left, hermitian_smul_right,
    Complex.star_def, Complex.conj_I, hw, hw', hz, mul_zero, mul_one, zero_div,
    zero_smul, add_zero, sub_mul, mul_sub, add_mul, mul_add, h, h',
    outer_product, one_smul, mul_one, one_mul, smul_zero, sub_zero, zero_sub]
  module

private theorem frame_inner (U : Mat) (hU : Uᴴ * U = 1) (i j : Fin 3) :
    hermitian (frameColumn U i) (frameColumn U j) = if i = j then 1 else 0 := by
  simpa [hermitian, dotProduct, frameColumn, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using congrArg (fun M : Mat => M i j) hU

private theorem frame_outer (U : Mat) (hU : Uᴴ * U = 1) :
    outer (frameColumn U 0) (frameColumn U 0) +
      outer (frameColumn U 1) (frameColumn U 1) +
      outer (frameColumn U 2) (frameColumn U 2) = 1 := by
  have h : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  ext i j
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    outer_entry, frameColumn] using congrArg (fun M : Mat => M i j) h

private theorem curvature_diagonal (z u : Vec) (hz : hermitian z z = 1)
    (hzu : hermitian z u = 0) (huu : hermitian u u = 1) :
    curvature connection z u (Complex.I • u) =
      (-2 * Complex.I) • outer u u + Complex.I • (1 - outer z z) := by
  rw [curvature_horizontal z u (Complex.I • u) hz hzu (by simp [hermitian_smul_right, hzu])]
  simp [outer_smul_left, outer_smul_right, hermitian_smul_left, hermitian_smul_right,
    huu]
  module

private theorem curvature_cross (z u v : Vec) (hz : hermitian z z = 1)
    (hzu : hermitian z u = 0) (hzv : hermitian z v = 0) (huv : hermitian u v = 0) :
    curvature connection z u v = outer u v - outer v u := by
  have hvu : hermitian v u = 0 := by rw [← hermitian_star, huv, star_zero]
  simp [curvature_horizontal z u v hz hzu hzv, huv, hvu]

theorem OMA.solution : type_of% @OMA.S_mo_373573.main := by
  refine ⟨connection, connection_smooth, connection_add, connection_smul, connection_unitary, ?_⟩
  intro U hU
  let z := frameColumn U 0
  let u := frameColumn U 1
  let v := frameColumn U 2
  have hz : hermitian z z = 1 := by simpa [z] using frame_inner U hU 0 0
  have huu : hermitian u u = 1 := by simpa [u] using frame_inner U hU 1 1
  have hvv : hermitian v v = 1 := by simpa [v] using frame_inner U hU 2 2
  have hzu : hermitian z u = 0 := by simpa [z, u] using frame_inner U hU 0 1
  have hzv : hermitian z v = 0 := by simpa [z, v] using frame_inner U hU 0 2
  have huv : hermitian u v = 0 := by simpa [u, v] using frame_inner U hU 1 2
  have hzui : hermitian z (Complex.I • u) = 0 := by simp [hermitian_smul_right, hzu]
  have hzvi : hermitian z (Complex.I • v) = 0 := by simp [hermitian_smul_right, hzv]
  refine ⟨curvature_reeb z u hz hzu, curvature_reeb z _ hz hzui,
    curvature_reeb z v hz hzv, curvature_reeb z _ hz hzvi, ?_, ?_, ?_⟩
  · rw [curvature_diagonal z u hz hzu huu, curvature_diagonal z v hz hzv hvv,
      ← frame_outer U hU]
    change (-2 * Complex.I) • outer u u +
      Complex.I • (outer z z + outer u u + outer v v - outer z z) +
      ((-2 * Complex.I) • outer v v +
      Complex.I • (outer z z + outer u u + outer v v - outer z z)) = 0
    module
  · rw [curvature_cross z u v hz hzu hzv huv,
      curvature_cross z (Complex.I • u) (Complex.I • v) hz hzui hzvi
        (by simp [hermitian_smul_left, hermitian_smul_right, huv])]
    simp [outer_smul_left, outer_smul_right, smul_smul, Complex.I_mul_I]
  · rw [curvature_cross z u (Complex.I • v) hz hzu hzvi
        (by simp [hermitian_smul_right, huv]),
      curvature_cross z (Complex.I • u) v hz hzui hzv
        (by simp [hermitian_smul_left, huv])]
    simp only [outer_smul_left, outer_smul_right, Complex.star_def, Complex.conj_I]
    module
