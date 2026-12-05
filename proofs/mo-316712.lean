import OMAStatements.S_mo_316712

open OMA.S_mo_316712 in
theorem OMA.solution : type_of% @OMA.S_mo_316712.main := by
  intro R l θ
  have hI : ∫ y in (0:ℝ)..1, Real.exp (2 * R * y) * (R * (1 + l * y) ^ 2 + l * (1 + l * y)) =
      (Real.exp (2 * R) * (1 + l) ^ 2 - 1) / 2 := by
    have hderiv : ∀ y ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun y => Real.exp (2 * R * y) * (1 + l * y) ^ 2 / 2)
        (Real.exp (2 * R * y) * (R * (1 + l * y) ^ 2 + l * (1 + l * y))) y := by
      intro y _
      have h1 : HasDerivAt (fun x => Real.exp (2 * R * x)) (Real.exp (2 * R * y) * (2 * R)) y :=
        ((hasDerivAt_id' y).const_mul (2 * R)).exp.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => (1 + l * x) ^ 2) (2 * (1 + l * y) * l) y :=
        ((((hasDerivAt_id' y).const_mul l).const_add 1).pow 2).congr_deriv (by push_cast; ring)
      exact ((h1.mul h2).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
    ring
  dsimp only
  rw [hI]
  constructor
  · ring
  · constructor
    · intro h
      have : θ * (Real.exp (2 * R) * (1 + l) ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · simp [h]
      · rw [h]
        simp
