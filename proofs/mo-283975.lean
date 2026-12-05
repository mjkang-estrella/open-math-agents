import OMAStatements.S_mo_283975

namespace OMA.X_mo_283975

/-- The ring `ℤ[1/2]`. -/
abbrev A : Type := Localization.Away (2 : ℤ)

/-- A copy of `ℤ[1/2]` that carries only its ring structure, so that its `ℤ`-algebra structure
is the canonical one. -/
def A' : Type := A

theorem two_ne : (2 : ℤ) ≠ 0 := by norm_num

instance : IsDomain A :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne)

instance : CommRing A' := inferInstanceAs (CommRing A)

instance : Nontrivial A' := inferInstanceAs (Nontrivial A)

theorem fp : Algebra.FinitePresentation ℤ A := IsLocalization.Away.finitePresentation (2 : ℤ)

theorem ft : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) := by
  have := fp
  have h : Ring.toIntAlgebra A = (inferInstance : Algebra ℤ A) := Subsingleton.elim _ _
  rw [h]
  infer_instance

instance : Algebra.FiniteType ℤ A' := ft

theorem fl : @Module.Flat ℤ A _ _ (AddCommGroup.toIntModule A) := by
  have := IsLocalization.flat A (Submonoid.powers (2 : ℤ))
  convert this
  · rfl
  · exact Subsingleton.elim _ _

instance : Module.Flat ℤ A' := fl

/-- The map `ℤ[1/2] → ℚ`. -/
noncomputable def toQ : A →ₐ[ℤ] ℚ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (2 : ℤ)) (S := A) (f := Algebra.ofId ℤ ℚ)
    (by
      rintro ⟨_, n, rfl⟩
      simp)

theorem toQ_inv : toQ (IsLocalization.Away.invSelf (2 : ℤ)) = 1 / 2 := by
  have h := congrArg toQ (IsLocalization.Away.mul_invSelf (S := A) (2 : ℤ))
  rw [map_mul, map_one] at h
  have h2 : toQ (algebraMap ℤ A 2) = 2 := by rw [toQ.commutes]; simp
  rw [h2] at h
  field_simp
  linarith

/-- `1/2` is not integral over `ℤ` inside `ℤ[1/2]`. -/
theorem not_integral : ¬ IsIntegral ℤ (IsLocalization.Away.invSelf (2 : ℤ) : A) := by
  intro h
  have h' := h.map toQ
  rw [toQ_inv] at h'
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  have : (y : ℚ) * 2 = 1 := by
    have : algebraMap ℤ ℚ y = (y : ℚ) := rfl
    rw [← this, hy]; norm_num
  have h3 : y * 2 = 1 := by exact_mod_cast this
  omega

theorem comm_int (d : ℕ) (φ : MvPolynomial (Fin d) ℤ →+* A) (r : ℤ) :
    φ (algebraMap ℤ (MvPolynomial (Fin d) ℤ) r) = algebraMap ℤ A r := by
  rw [eq_intCast (algebraMap ℤ A) r, eq_intCast (algebraMap ℤ (MvPolynomial (Fin d) ℤ)) r,
    map_intCast]

theorem no_normalisation (d : ℕ) (g : MvPolynomial (Fin d) ℤ →ₐ[ℤ] A)
    (hinj : Function.Injective g) (hfin : g.toRingHom.Finite) : False := by
  cases d with
  | zero =>
    have hs : Function.Surjective (algebraMap ℤ (MvPolynomial (Fin 0) ℤ)) := by
      intro p
      exact ⟨MvPolynomial.coeff 0 p, (MvPolynomial.eq_C_of_isEmpty p).symm⟩
    have hc : (algebraMap ℤ A).Finite := by
      have : algebraMap ℤ A = g.toRingHom.comp (algebraMap ℤ (MvPolynomial (Fin 0) ℤ)) := by
        ext; simp
      rw [this]
      exact hfin.comp (RingHom.Finite.of_surjective _ hs)
    exact not_integral (hc.to_isIntegral _)
  | succ d =>
    obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, h⟩ :=
      IsLocalization.surj (Submonoid.powers (2 : ℤ)) (g (MvPolynomial.X 0))
    simp only at h
    set p : MvPolynomial (Fin (d + 1)) ℤ :=
      MvPolynomial.X 0 * MvPolynomial.C ((2 : ℤ) ^ n) - MvPolynomial.C c with hp
    have hg : g p = g 0 := by
      rw [map_zero, hp, map_sub, map_mul, MvPolynomial.algHom_C, MvPolynomial.algHom_C, h]
      simp
    have hp0 := hinj hg
    have e0 := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) hp0
    have e1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) hp0
    simp [hp] at e0 e1
    have : (2 : ℤ) ^ n = 0 := by linarith
    exact absurd this (pow_ne_zero n two_ne)

theorem key (d : ℕ) (g : MvPolynomial (Fin d) ℤ →ₐ[ℤ] A')
    (hinj : Function.Injective g) (hfin : g.toRingHom.Finite) : False :=
  no_normalisation d
    { toRingHom := (g.toRingHom : MvPolynomial (Fin d) ℤ →+* A),
      commutes' := comm_int d g.toRingHom }
    (fun _ _ h => hinj h) hfin

end OMA.X_mo_283975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283975.main) := by
  intro H
  obtain ⟨d, g, hinj, hfin⟩ := H OMA.X_mo_283975.A'
  exact OMA.X_mo_283975.key d g hinj hfin
