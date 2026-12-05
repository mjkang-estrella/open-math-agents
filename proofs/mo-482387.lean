import OMAStatements.S_mo_482387

open Matrix LieAlgebra.SpecialLinear

theorem OMA.solution : type_of% @OMA.S_mo_482387.main := by
  constructor
  · intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hv, hn⟩ := (W.ne_bot_iff).mp hbot
      let U : sl (Fin 2) ℂ := ⟨!![0,1;0,0], by
        change Matrix.trace (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) = 0
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
      let L : sl (Fin 2) ℂ := ⟨!![0,0;1,0], by
        change Matrix.trace (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) = 0
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
      have hU (u : Fin 2 → ℂ) (hu : u ∈ W) : ![u 1, 0] ∈ W := by
        have he : U.val.mulVec u = ![u 1,0] := by
          ext i
          fin_cases i <;> simp [U, mulVec, dotProduct, Fin.sum_univ_two]
        exact he ▸ hW U u hu
      have hL (u : Fin 2 → ℂ) (hu : u ∈ W) : ![0, u 0] ∈ W := by
        have he : L.val.mulVec u = ![0,u 0] := by
          ext i
          fin_cases i <;> simp [L, mulVec, dotProduct, Fin.sum_univ_two]
        exact he ▸ hW L u hu
      have h₀ : ![(1 : ℂ),0] ∈ W := by
        by_cases hn₁ : v 1 = 0
        · have hn₀ : v 0 ≠ 0 := by
            intro hzero
            apply hn
            funext i
            fin_cases i
            · exact hzero
            · exact hn₁
          have haux := hU ![0,v 0] (hL v hv)
          have hh := W.smul_mem ((v 0)⁻¹) haux
          convert hh using 1
          funext i
          fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hn₀]
        · have hh := W.smul_mem ((v 1)⁻¹) (hU v hv)
          convert hh using 1
          funext i
          fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hn₁]
      have h₁ : ![(0 : ℂ),1] ∈ W := hL _ h₀
      apply top_unique
      intro u _
      have hsum := W.add_mem (W.smul_mem (u 0) h₀) (W.smul_mem (u 1) h₁)
      convert hsum using 1
      funext i
      fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · intro h
    obtain ⟨A, hA⟩ := h (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℂ))
    have he : A.val = 1 := Matrix.toLin'.injective hA
    have hz : A.val.trace = 0 := A.property
    rw [he, Matrix.trace_one] at hz
    norm_num at hz
