import OMAStatements.S_mo_300316

theorem OMA.solution : type_of% @OMA.S_mo_300316.main := by
  intro n hn
  refine ⟨fun X Y hX hY => ⟨?_, ?_⟩, fun X Y Z => ?_, ?_⟩
  · unfold OMA.S_mo_300316.sprod
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Matrix.trace_mul_comm Y X, Fintype.card_fin, smul_eq_mul]
    have : ((n : ℂ) + 1) ≠ 0 := by norm_cast
    push_cast
    field_simp
    ring
  · unfold OMA.S_mo_300316.sprod
    rw [Matrix.trace_mul_comm Y X, add_comm (Y * X)]
  · unfold OMA.S_mo_300316.sprod
    set c : ℂ := (2 : ℂ) / ((n : ℂ) + 1) with hc
    have htr : Matrix.trace ((Z * X - X * Z) * Y) + Matrix.trace (X * (Z * Y - Y * Z)) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.mul_assoc, Matrix.mul_assoc X Z Y, ← Matrix.mul_assoc X Y Z,
        Matrix.trace_mul_comm Z (X * Y)]
      ring
    have hL : Z * (X * Y + Y * X - (c * Matrix.trace (X * Y)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) -
        (X * Y + Y * X - (c * Matrix.trace (X * Y)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Z =
        Z * (X * Y + Y * X) - (X * Y + Y * X) * Z := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul]
      abel
    have hM : Z * (X * Y + Y * X) - (X * Y + Y * X) * Z =
        ((Z * X - X * Z) * Y + Y * (Z * X - X * Z)) + (X * (Z * Y - Y * Z) + (Z * Y - Y * Z) * X) := by
      noncomm_ring
    rw [hL, hM]
    have e1 : (c * Matrix.trace ((Z * X - X * Z) * Y)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
        (c * Matrix.trace (X * (Z * Y - Y * Z))) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
      rw [← add_smul, ← mul_add, htr, mul_zero, zero_smul]
    rw [← sub_eq_zero]
    have : ((Z * X - X * Z) * Y + Y * (Z * X - X * Z)) + (X * (Z * Y - Y * Z) + (Z * Y - Y * Z) * X) -
        ((Z * X - X * Z) * Y + Y * (Z * X - X * Z) -
            (c * Matrix.trace ((Z * X - X * Z) * Y)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
          (X * (Z * Y - Y * Z) + (Z * Y - Y * Z) * X -
            (c * Matrix.trace (X * (Z * Y - Y * Z))) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) =
        (c * Matrix.trace ((Z * X - X * Z) * Y)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
        (c * Matrix.trace (X * (Z * Y - Y * Z))) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      abel
    rw [this, e1]
  · let i0 : Fin (n + 1) := ⟨0, by omega⟩
    let i1 : Fin (n + 1) := ⟨1, by omega⟩
    let i2 : Fin (n + 1) := ⟨2, by omega⟩
    have hne0 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
    have hne1 : i2 ≠ i1 := by simp [i1, i2, Fin.ext_iff]
    have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let d : Fin (n + 1) → ℂ := Pi.single i0 1 - Pi.single i1 1
    have htr : Matrix.trace (Matrix.diagonal d) = 0 := by
      rw [Matrix.trace_diagonal]
      simp [d, Finset.sum_sub_distrib]
    refine ⟨Matrix.diagonal d, Matrix.diagonal d, htr, htr, fun h => ?_⟩
    unfold OMA.S_mo_300316.sprod at h
    rw [Matrix.diagonal_mul_diagonal] at h
    have h0 := congrFun (congrFun h i0) i0
    have h2 := congrFun (congrFun h i2) i2
    have d0 : d i0 = 1 := by simp [d, Pi.single_eq_of_ne hne01]
    have d2 : d i2 = 0 := by simp [d, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply, d0, d2] at h0 h2
    have : (2 : ℂ) = 0 := by linear_combination h0 - h2
    norm_num at this
