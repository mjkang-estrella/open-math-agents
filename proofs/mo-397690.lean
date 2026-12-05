import OMAStatements.S_mo_397690

open OMA.S_mo_397690 MvPolynomial
theorem OMA.solution : type_of% @OMA.S_mo_397690.main := by
  refine ⟨1, one_ne_zero, ?_, ?_⟩
  · let H (i : Fin 4) := isWeightedHomogeneous_X (R := ℂ) coordWeights i
    unfold f
    apply IsWeightedHomogeneous.add
    · apply IsWeightedHomogeneous.add
      · apply IsWeightedHomogeneous.add
        · exact ((H 2).mul ((H 0).pow 6)).sub ((H 2).mul ((H 1).pow 5))
        · exact (H 1).mul ((H 2).pow 4)
      · exact (H 3).pow 2
    · exact (((isWeightedHomogeneous_C coordWeights (1:ℂ)).mul ((H 0).pow 4)).mul ((H 1).pow 3))
  · intro p hp _
    by_contra! hc
    obtain hx := hc 0
    obtain hy := hc 1
    obtain hz := hc 2
    obtain hw := hc 3
    norm_num [f, pderiv_mul, pderiv_pow, MvPolynomial.pderiv_X,
      Finsupp.single_apply, Pi.single_apply] at hx hy hz hw
    simp +decide at hx hy hz hw
    let x := p 0
    let y := p 1
    let z := p 2
    have h₁ : 6*x^5*z+4*x^3*y^3 = 0 := by dsimp [x,y,z]; linear_combination hx
    have h₂ : -5*y^4*z+z^4+3*x^4*y^2 = 0 := by dsimp [x,y,z]; linear_combination hy
    have h₃ : x^6-y^5+4*y*z^3 = 0 := by dsimp [x,y,z]; linear_combination hz
    have hZ : 418*z^9 = 0 := by
      linear_combination
        (-117*x*y^3*z^2 + 2*x^3*z^3 + 9*x^3*y^4 + 48*x^5*y*z) * h₁ +
        (418*z^5 - 110*y^4*z^2 + 48*x^2*y*z^3 - 12*x^2*y^5 - 102*x^4*y^2*z) * h₂ +
        (550*y^3*z^3 - 12*x^2*z^4 + 60*x^2*y^4*z - 288*x^4*y*z^2) * h₃
    have hz0 : z = 0 := by simpa using hZ
    have hxy : x = 0 ∨ y = 0 := by simpa [hz0] using h₁
    have he : x = 0 ∧ y = 0 := by
      rcases hxy with h | h
      · exact ⟨h, by simpa [h, hz0] using h₃⟩
      · exact ⟨by simpa [h, hz0] using h₃, h⟩
    apply hp
    funext i
    fin_cases i
    · exact he.1
    · exact he.2
    · exact hz0
    · simpa using hw
