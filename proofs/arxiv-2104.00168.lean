import OMAStatements.S_arxiv_2104_00168

theorem OMA.X_arxiv_2104_00168.memc (A X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ OMA.S_arxiv_2104_00168.centralizer A ↔ A * X = X * A := by
  simp [OMA.S_arxiv_2104_00168.centralizer, sub_eq_zero]

open OMA.S_arxiv_2104_00168 OMA.X_arxiv_2104_00168 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_00168.main := by
  intro a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · let e : centralizer !![a, 0; 0, b] ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun X => ![X.1 0 0, X.1 1 1]
        map_add' := fun X Y => by funext i; fin_cases i <;> rfl
        map_smul' := fun c X => by funext i; fin_cases i <;> rfl
        invFun := fun v => ⟨!![v 0, 0; 0, v 1], by
          rw [memc]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
        left_inv := fun X => by
          have h := (memc _ _).mp X.2
          have h01 := congrFun (congrFun h 0) 1
          have h10 := congrFun (congrFun h 1) 0
          simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
          have z01 : X.1 0 1 = 0 := by
            have : (a - b) * X.1 0 1 = 0 := by linear_combination h01
            rcases mul_eq_zero.mp this with h | h
            · exact absurd (sub_eq_zero.mp h) hab
            · exact h
          have z10 : X.1 1 0 = 0 := by
            have : (b - a) * X.1 1 0 = 0 := by linear_combination h10
            rcases mul_eq_zero.mp this with h | h
            · exact absurd (sub_eq_zero.mp h).symm hab
            · exact h
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [z01, z10]
        right_inv := fun v => by funext i; fin_cases i <;> rfl }
    rw [e.finrank_eq]
    simp
  · have htop : centralizer (a • (1 : Mat₂)) = ⊤ := by
      rw [eq_top_iff]
      intro X _
      rw [memc]
      simp
    rw [htop, finrank_top, Module.finrank_matrix]
    simp
  · let e : centralizer !![a, 1; 0, a] ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun X => ![X.1 0 0, X.1 0 1]
        map_add' := fun X Y => by funext i; fin_cases i <;> rfl
        map_smul' := fun c X => by funext i; fin_cases i <;> rfl
        invFun := fun v => ⟨!![v 0, v 1; 0, v 0], by
          rw [memc]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
        left_inv := fun X => by
          have h := (memc _ _).mp X.2
          have h00 := congrFun (congrFun h 0) 0
          have h01 := congrFun (congrFun h 0) 1
          simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
          have z10 : X.1 1 0 = 0 := by linear_combination h00
          have z11 : X.1 1 1 = X.1 0 0 := by linear_combination h01
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [z10, z11]
        right_inv := fun v => by funext i; fin_cases i <;> rfl }
    rw [e.finrank_eq]
    simp
