import OMAStatements.S_mo_202621

open OMA.S_mo_202621 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  have xp : Prime x := MvPolynomial.X_prime
  have xn : x ≠ 0 := xp.ne_zero
  have yn : y ≠ 0 := MvPolynomial.X_ne_zero _
  have xy : ¬ x ∣ y := by
    intro h
    have he : (0 : Fin 2) = 1 := MvPolynomial.X_dvd_X.mp h
    exact (by decide : (0 : Fin 2) ≠ 1) he
  have syzygy (a b : R) (ha : a ≠ 0)
      (hdiv : ∀ q : R, a ∣ q * b → a ∣ q) (p q : R) :
      p * a + q * b = 0 ↔ ∃ r : R, p = r * b ∧ q = -(r * a) := by
    constructor
    · intro h
      have hsum : q * b = a * (-p) := by linear_combination h
      obtain ⟨s, hs⟩ := hdiv q ⟨-p, hsum⟩
      refine ⟨-s, ?_, ?_⟩
      · apply mul_right_cancel₀ ha
        rw [hs] at h
        linear_combination h
      · rw [hs]
        ring
    · rintro ⟨r,rfl,rfl⟩
      ring
  have first (p q : R) : p * x ^ 2 + q * (x * y) = 0 ↔
      ∃ r : R, p = r * y ∧ q = -(r * x) := by
    rw [show p * x ^ 2 + q * (x * y) = x * (p * x + q * y) by ring,
      mul_eq_zero, or_iff_right xn]
    exact syzygy x y xn (fun q h => (xp.dvd_mul.mp h).resolve_right xy) p q
  have second (p q : R) : p * x ^ 2 + q * y ^ 2 = 0 ↔
      ∃ r : R, p = r * y ^ 2 ∧ q = -(r * x ^ 2) :=
    syzygy (x ^ 2) (y ^ 2) (pow_ne_zero _ xn)
      (fun q h => xp.pow_dvd_of_dvd_mul_right 2 (fun h => xy (xp.dvd_of_dvd_pow h)) h) p q
  refine ⟨first, second, ⟨y, -x, yn, by simp [y], by simp [x], by ring⟩, ?_⟩
  intro p q hp h
  obtain ⟨r, rfl, _⟩ := (second p q).mp h
  have hn : r ≠ 0 := fun h => hp (by simp [h])
  rw [MvPolynomial.totalDegree_mul_of_isDomain hn (pow_ne_zero _ yn)]
  simp [y, MvPolynomial.totalDegree_X_pow]
