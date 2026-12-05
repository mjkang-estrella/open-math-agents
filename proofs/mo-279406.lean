import OMAStatements.S_mo_279406

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_279406.main := by
  intro n _
  constructor
  · let U : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
      ⟨X 0,X 1,X 2,X 3,X 4⟩
    refine ⟨U.Φ n,U.ΨSq n,?_⟩
    intro K _ W
    let f := eval₂Hom (Int.castRingHom K) ![W.a₁,W.a₂,W.a₃,W.a₄,W.a₆]
    have h : U.map f = W := by
      cases W
      simp [U,f,WeierstrassCurve.map]
    change W.Φ n = (U.Φ n).map f ∧ W.ΨSq n = (U.ΨSq n).map f
    exact ⟨by simpa only [h] using U.map_Φ f n, by simpa only [h] using U.map_ΨSq f n⟩
  · intro K _ W
    refine ⟨?_,W.leadingCoeff_Φ n,?_⟩
    · simpa using W.natDegree_Φ (n:ℤ)
    · intro h
      have hi : (((n:ℤ):K)) ≠ 0 := by exact_mod_cast h
      exact ⟨by simpa using W.natDegree_ΨSq hi,by simpa using W.leadingCoeff_ΨSq hi⟩
