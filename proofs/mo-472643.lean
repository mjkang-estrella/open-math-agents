import OMAStatements.S_mo_472643

open OMA.S_mo_472643 WeierstrassCurve

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ hpP _ hp h2 ⟨hab,hac,hbc⟩ h
  letI : Fact ℓ.Prime := ⟨hp⟩
  letI : NeZero ℓ := ⟨hp.ne_zero⟩
  let A : ZMod ℓ := a
  let B : ZMod ℓ := b
  let C : ZMod ℓ := c
  have hD : (freyCurve a b p).Δ = 16 * a^(2*p)*b^(2*p)*(a^p+b^p)^2 := by
    simp [freyCurve, Δ, b₂, b₄, b₆, b₈, pow_mul]
    ring
  have hC₄ : (freyCurve a b p).c₄ = 16*((a^p)^2+a^p*b^p+(b^p)^2) := by
    simp [freyCurve, c₄, b₂, b₄]
    ring
  have hEq : A^p+B^p+C^p=0 := by
    have e := congrArg (fun x : ℤ => (x : ZMod ℓ)) h
    simpa [A,B,C] using e
  have h2' : (2 : ZMod ℓ) ≠ 0 := by
    intro e
    have hd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp e
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp hd)
  have h16 : (16 : ZMod ℓ) ≠ 0 := by
    rw [show (16 : ZMod ℓ) = 2^4 by ring]
    exact pow_ne_zero _ h2'
  have bez {x y : ℤ} (h : IsCoprime x y) (hx : (x : ZMod ℓ) = 0) : (y : ZMod ℓ) ≠ 0 := by
    intro hy
    obtain ⟨u,v,e⟩ := h
    have e' := congrArg (fun x : ℤ => (x : ZMod ℓ)) e
    simp [hx,hy] at e'
  have ht : (ℓ : ℤ) ∣ a*b*c ↔ A*B*C=0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  constructor
  · intro hd
    have hd' := mt ht.mpr hd
    have hc : C ≠ 0 := right_ne_zero_of_mul hd'
    have ha : A ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd')
    have hb : B ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hd')
    rw [hD, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    change (16:ZMod ℓ)*A^(2*p)*B^(2*p)*(A^p+B^p)^2 ≠ 0
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ ha)) (pow_ne_zero _ hb))
    rw [eq_neg_of_add_eq_zero_left hEq]
    exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hc))
  · intro hd
    rw [hC₄, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    change (16:ZMod ℓ)*((A^p)^2+A^p*B^p+(B^p)^2) ≠ 0
    apply mul_ne_zero h16
    rcases mul_eq_zero.mp (ht.mp hd) with hAB|hC
    · rcases mul_eq_zero.mp hAB with hA|hB
      · simpa [hA, hpP.ne_zero] using (show B ≠ 0 from bez hab hA)
      · simpa [hB, hpP.ne_zero] using (show A ≠ 0 from bez hab.symm hB)
    · have hA : A ≠ 0 := bez hac.symm hC
      have hE : B^p = -(A^p) := by
        have e : A^p+B^p = 0 := by simpa [hC, hpP.ne_zero] using hEq
        exact eq_neg_of_add_eq_zero_right e
      rw [hE, show (A^p)^2+A^p*(-A^p)+(-A^p)^2 = (A^p)^2 by ring]
      exact pow_ne_zero _ (pow_ne_zero _ hA)
