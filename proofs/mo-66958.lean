import OMAStatements.S_mo_66958

open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  intro N hN W hW
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  let U : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hT : T ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [T]
  have hU : U ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [U]
  have actT : ∀ v : Fin 2 → ℚ, (T.val.map (Int.castRingHom ℚ)).mulVec v =
      ![v 0 + N * v 1, v 1] := by
    intro v; ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have actU : ∀ v : Fin 2 → ℚ, (U.val.map (Int.castRingHom ℚ)).mulVec v =
      ![v 0, N * v 0 + v 1] := by
    intro v; ext i; fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have stepT : ∀ v ∈ W, v 1 ≠ 0 → (![1, 0] : Fin 2 → ℚ) ∈ W := by
    intro v hv h1
    have h := W.sub_mem (hW T hT v hv) hv
    rw [actT] at h
    have := W.smul_mem ((N : ℚ) * v 1)⁻¹ h
    convert this using 1
    funext i; fin_cases i <;> (simp [Matrix.vecHead, Matrix.vecTail]; try field_simp; try ring)
  have stepU : ∀ v ∈ W, v 0 ≠ 0 → (![0, 1] : Fin 2 → ℚ) ∈ W := by
    intro v hv h0
    have h := W.sub_mem (hW U hU v hv) hv
    rw [actU] at h
    have := W.smul_mem ((N : ℚ) * v 0)⁻¹ h
    convert this using 1
    funext i; fin_cases i <;> (simp [Matrix.vecHead, Matrix.vecTail]; try field_simp; try ring)
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hboth : (![1, 0] : Fin 2 → ℚ) ∈ W ∧ (![0, 1] : Fin 2 → ℚ) ∈ W := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
      have e1 := stepU v hv h0
      exact ⟨stepT _ e1 (by simp), e1⟩
    · have e0 := stepT v hv h1
      exact ⟨e0, stepU _ e0 (by simp)⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • (![1, 0] : Fin 2 → ℚ) + x 1 • (![0, 1] : Fin 2 → ℚ) := by
    funext i; fin_cases i <;> simp
  rw [hx]
  exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)
