import OMAStatements.S_mo_72255

open OMA.S_mo_72255 Real in
theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  by_cases h1 : s = 1
  · subst s
    norm_num [P,Real.Gamma_one,show π/2*(1+1) = π by ring]
  by_cases h2 : s = 2
  · subst s; norm_num [P,Real.Gamma_two]
  have hs0 : (s:ℝ) ≠ 0 := by positivity
  have hΓ : Gamma (s:ℝ) = ((s-1).factorial : ℝ) := by
    convert Gamma_nat_eq_factorial (s-1) using 2
    rw [Nat.cast_sub hs]; push_cast; ring
  rw [P,hΓ,cos_eq_zero_iff,Nat.prime_iff_fac_equiv_neg_one h1]
  constructor
  · rintro ⟨k,hk⟩
    have he : ((s-1).factorial:ℝ)+1 = s*(2*(k:ℝ)+1) := by
      field_simp at hk
      exact hk
    have hz : (((s-1).factorial:ℤ)+1 : ℤ) = (s:ℤ)*(2*k+1) := by exact_mod_cast he
    have hmod := congrArg (Int.castRingHom (ZMod s)) hz
    exact eq_neg_of_add_eq_zero_left (by simpa using hmod)
  · intro hw
    have hdiv : s ∣ (s-1).factorial+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simp [hw])
    obtain ⟨q,hq⟩ := hdiv
    have hfact : Even (s-1).factorial := even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) (by omega))
    have hodd : Odd (s*q) := by rw [← hq]; exact hfact.add_one
    obtain ⟨k,hk⟩ := (Nat.odd_mul.mp hodd).2
    refine ⟨k,?_⟩
    have eq : ((s-1).factorial:ℝ)+1 = s*(2*(k:ℝ)+1) := by exact_mod_cast hq.trans (congrArg (s*·) hk)
    push_cast
    rw [eq]
    field_simp <;> ring
