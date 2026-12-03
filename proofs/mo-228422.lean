import OMAStatements.S_mo_228422

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  let e (g : G) : ℤ := α g
  have e1 : e 1 = 1 := by simp [e]
  have emul (g h : G) : e (g * h) = e g * e h := by simp [e]
  have unit (g : G) : e g * e g = 1 := by
    rcases Int.units_eq_one_or (α g) with h | h <;> simp [e, h]
  have cancel (x : Circle) (g : G) : (x ^ e g) ^ e g = x := by
    rw [← zpow_mul, unit, zpow_one]
  constructor
  · rintro ⟨h1, _, hm⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ e g
        map_one' := by rw [h1, one_zpow]
        map_mul' := fun g h => by
          change χ (g * h) ^ e (g * h) = χ g ^ e g * χ h ^ e h
          rw [hm, mul_zpow, ← zpow_mul, ← zpow_mul, emul]
          rw [show e h * (e g * e h) = e g by rw [mul_left_comm, unit, mul_one],
            show e g * (e g * e h) = e h by rw [← mul_assoc, unit, one_mul]] }
    refine ⟨ρ, fun g => (cancel (χ g) g).symm, fun σ hσ => ?_⟩
    apply MonoidHom.ext
    intro g
    change σ g = χ g ^ e g
    rw [hσ]
    exact (cancel (σ g) g).symm
  · rintro ⟨ρ, hρ, _⟩
    have he (g : G) : χ g = ρ g ^ e g := hρ g
    refine ⟨by rw [he, map_one, one_zpow], ?_, ?_⟩
    · intro g h
      rw [he (g * h), he (h * g), emul g h, emul h g, map_mul, map_mul,
        mul_comm (e g), mul_comm (ρ g)]
    · intro g h
      change χ (g * h) = χ g ^ e h * χ h ^ e g
      rw [he (g * h), he g, he h, emul, map_mul, mul_zpow,
        ← zpow_mul, ← zpow_mul, mul_comm (e h) (e g)]
