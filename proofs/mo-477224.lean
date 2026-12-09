import OMAStatements.S_mo_477224

namespace OMA.S_mo_477224

open Set Function

variable {p : ℕ} [Fact p.Prime]

private noncomputable def truncMap {K L : Type*} [CommRing K] [CommRing L]
    (n : ℕ) (f : K →+* L) : TruncatedWittVector p n K →+* TruncatedWittVector p n L :=
  (WittVector.truncate n).liftOfSurjective (WittVector.truncate_surjective p n K)
    ⟨(WittVector.truncate n).comp (WittVector.map f), by
      intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro j hj
      rw [WittVector.mem_ker_truncate] at hx
      rw [WittVector.map_coeff, hx j hj, map_zero]⟩

private theorem truncMap_truncate {K L : Type*} [CommRing K] [CommRing L]
    (n : ℕ) (f : K →+* L) (w : WittVector p K) :
    truncMap n f (WittVector.truncate n w) = WittVector.truncate n (WittVector.map f w) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ w

private theorem truncate_eq_of_map {K L : Type*} [CommRing K] [CommRing L]
    {f : K →+* L} (hf : Injective f) (n : ℕ) {x y : WittVector p K}
    (h : WittVector.truncate n (WittVector.map f x) =
      WittVector.truncate n (WittVector.map f y)) :
    WittVector.truncate n x = WittVector.truncate n y := by
  ext j
  have hj := congrArg (fun w : TruncatedWittVector p n L ↦ w.coeff j) h
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj ⊢
  exact hf hj

private theorem map_mem_cohenWitt {K L : Type*} [Field K] [Field L] [CharP K p] [CharP L p]
    (f : K →+* L) {B : Set K} {C : Set L} (hBC : MapsTo f B C)
    {x : WittVector p K} (hx : x ∈ cohenWitt p B) :
    WittVector.map f x ∈ cohenWitt p C := by
  rw [cohenWitt, Subring.mem_iInf] at hx ⊢
  intro n
  let genK :=
    range ((WittVector.truncate (n + 1)).comp (WittVector.map (iterateFrobenius K p n))) ∪
      (fun b ↦ WittVector.truncate (n + 1) (WittVector.teichmuller p b)) '' B
  let genL :=
    range ((WittVector.truncate (n + 1)).comp (WittVector.map (iterateFrobenius L p n))) ∪
      (fun b ↦ WittVector.truncate (n + 1) (WittVector.teichmuller p b)) '' C
  change WittVector.truncate (n + 1) (WittVector.map f x) ∈ Subring.closure genL
  rw [← truncMap_truncate]
  have hsub : Subring.closure genK ≤ (Subring.closure genL).comap (truncMap (n + 1) f) := by
    apply Subring.closure_le.mpr
    intro z hz
    change truncMap (n + 1) f z ∈ Subring.closure genL
    apply Subring.subset_closure
    rcases hz with ⟨w, rfl⟩ | ⟨b, hb, rfl⟩
    · left
      refine ⟨WittVector.map f w, ?_⟩
      simp only [RingHom.comp_apply, truncMap_truncate]
      congr 1
      ext j
      simp only [WittVector.map_coeff, RingHom.map_iterateFrobenius]
    · right
      refine ⟨f b, hBC hb, ?_⟩
      rw [truncMap_truncate, WittVector.map_teichmuller]
  exact hsub (hx n)

section Galois

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem coefficientAction {S : Type*} [CommRing S] (inS : S →+* WittVector p L)
    (hiS : Injective inS)
    (preserves : ∀ (σ : (L ≃ₐ[K] L)) (x : S), ∃ y : S, inS y = WittVector.map σ.toRingHom (inS x)) :
    ∃ act : MulSemiringAction (L ≃ₐ[K] L) S, ∀ (σ : (L ≃ₐ[K] L)) (x : S),
      inS (@SMul.smul _ _ act.toSMul σ x) = WittVector.map σ.toRingHom (inS x) := by
  classical
  choose lift hlift using preserves
  refine ⟨{
    smul := lift
    one_smul := ?_
    mul_smul := ?_
    smul_zero := ?_
    smul_add := ?_
    smul_one := ?_
    smul_mul := ?_ }, hlift⟩
  · intro σ τ x
    apply hiS
    change inS (lift (σ * τ) x) = inS (lift σ (lift τ x))
    simp only [hlift]
    ext j
    simp
  · intro x
    apply hiS
    change inS (lift 1 x) = inS x
    rw [hlift]
    ext j
    simp
  · intro σ
    apply hiS
    change inS (lift σ 0) = inS 0
    simp [hlift]
  · intro σ x y
    apply hiS
    change inS (lift σ (x + y)) = inS (lift σ x + lift σ y)
    simp [hlift]
  · intro σ
    apply hiS
    change inS (lift σ 1) = inS 1
    simp [hlift]
  · intro σ x y
    apply hiS
    change inS (lift σ (x * y)) = inS (lift σ x * lift σ y)
    simp [hlift]

private theorem lift_from_invariants [FiniteDimensional K L]
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (inR : R →+* WittVector p K) (inS : S →+* WittVector p L)
    (hiS : Injective inS) (i : R →+* S) (hi : Injective i)
    (hiMap : ∀ x, inS (i x) = WittVector.map (algebraMap K L) (inR x))
    [MulSemiringAction (L ≃ₐ[K] L) S]
    (hact : ∀ (σ : (L ≃ₐ[K] L)) (x : S), inS (σ • x) = WittVector.map σ.toRingHom (inS x))
    (hres : ∀ y : L, ∃ x : S, (inS x).coeff 0 = y)
    (hfix : ∀ x : S, (∀ σ : (L ≃ₐ[K] L), σ • x = x) → ∃ w : R, i w = x) :
    LiftsGaloisGroup p inR inS := by
  refine ⟨i, hi, hiMap, inferInstance, hact, ?_⟩
  letI : Algebra R S := i.toAlgebra
  let j : FractionRing R →+* FractionRing S := IsFractionRing.map hi
  let : Algebra (FractionRing R) (FractionRing S) := j.toAlgebra
  let : IsScalarTower R (FractionRing R) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap S (FractionRing S) (i x) = j (algebraMap R (FractionRing R) x)
      exact (IsLocalization.map_eq _ x).symm
  let : MulSemiringAction (L ≃ₐ[K] L) (FractionRing S) :=
    IsFractionRing.mulSemiringAction (L ≃ₐ[K] L) S (FractionRing S)
  let : IsGaloisGroup (L ≃ₐ[K] L) R S := {
    faithful := ⟨fun {σ τ} h ↦ by
      ext y
      obtain ⟨x, hx⟩ := hres y
      have H := congrArg (fun z : S ↦ (inS z).coeff 0) (h x)
      simp only [hact, WittVector.map_coeff, hx] at H
      exact H⟩
    commutes := ⟨fun σ a x ↦ by
      have hia : σ • i a = i a := by
        apply hiS
        rw [hact, hiMap]
        ext j
        simp
      change σ • (i a * x) = i a * (σ • x)
      rw [smul_mul', hia]⟩
    isInvariant := ⟨hfix⟩ }
  exact IsGaloisGroup.to_isFractionRing (L ≃ₐ[K] L) R S (FractionRing R) (FractionRing S)

variable [IsGalois K L]

private theorem fixed_residue {y : L} (hy : ∀ σ : (L ≃ₐ[K] L), σ y = y) :
    ∃ k : K, algebraMap K L k = y :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed y).mpr hy)

private theorem fixed_witt (x : WittVector p L) (hx : ∀ σ : (L ≃ₐ[K] L),
    WittVector.map σ.toRingHom x = x) : ∃ w : WittVector p K,
    WittVector.map (algebraMap K L) w = x := by
  classical
  have h : ∀ j : ℕ, ∃ k : K, algebraMap K L k = x.coeff j := by
    intro j
    apply fixed_residue
    intro σ
    exact congrArg (fun w : WittVector p L ↦ w.coeff j) (hx σ)
  choose w hw using h
  refine ⟨@WittVector.mk' p K w, ?_⟩
  ext j
  exact hw j

variable [FiniteDimensional K L] [CharP K p] [CharP L p]

private theorem ordinary_lift :
    LiftsGaloisGroup p (RingHom.id (WittVector p K)) (RingHom.id (WittVector p L)) := by
  have hpreserves : ∀ (σ : (L ≃ₐ[K] L)) (x : WittVector p L), ∃ y : WittVector p L,
      (RingHom.id (WittVector p L)) y =
        WittVector.map σ.toRingHom ((RingHom.id (WittVector p L)) x) :=
    fun σ x ↦ ⟨WittVector.map σ.toRingHom x, rfl⟩
  obtain ⟨act, hact⟩ := coefficientAction (RingHom.id (WittVector p L)) injective_id hpreserves
  let : MulSemiringAction (L ≃ₐ[K] L) (WittVector p L) := act
  apply lift_from_invariants (RingHom.id (WittVector p K)) (RingHom.id (WittVector p L))
    injective_id (WittVector.map (algebraMap K L))
    (WittVector.map_injective _ (algebraMap K L).injective) (fun _ ↦ rfl) hact
  · exact fun y ↦ ⟨WittVector.teichmuller p y, WittVector.teichmuller_coeff_zero p y⟩
  · intro x hx
    exact fixed_witt x fun σ ↦ (hact σ x).symm.trans (hx σ)

private theorem cohen_lift (B : Set K) (hK : HasStrictReduction p B)
    (hL : HasStrictReduction p ((algebraMap K L) '' B)) :
    LiftsGaloisGroup p (cohenWitt p B).subtype
      (cohenWitt p ((algebraMap K L) '' B)).subtype := by
  classical
  let C := (algebraMap K L) '' B
  let R := cohenWitt p B
  let S := cohenWitt p C
  let f := algebraMap K L
  let i : R →+* S := ((WittVector.map f).comp R.subtype).codRestrict S fun w ↦
    map_mem_cohenWitt f (fun b hb ↦ mem_image_of_mem f hb) w.property
  have hiMap (w : R) : S.subtype (i w) = WittVector.map f (R.subtype w) := rfl
  have hi : Injective i := fun _ _ h ↦ R.subtype_injective
    (WittVector.map_injective _ f.injective (congrArg S.subtype h))
  have hpreserves (σ : (L ≃ₐ[K] L)) (x : S) : ∃ y : S,
      S.subtype y = WittVector.map σ.toRingHom (S.subtype x) := by
    refine ⟨⟨_, map_mem_cohenWitt σ.toRingHom ?_ x.property⟩, rfl⟩
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hy
    change σ (f k) ∈ C
    rw [show σ (f k) = f k from σ.commutes k]
    exact mem_image_of_mem f hk
  obtain ⟨act, hact⟩ := coefficientAction S.subtype S.subtype_injective hpreserves
  letI : MulSemiringAction (L ≃ₐ[K] L) S := act
  have hp : (p : S) ≠ 0 := fun h ↦
    WittVector.p_nonzero p L (by simpa using congrArg S.subtype h)
  obtain ⟨hKsurj, _, _⟩ := hK
  obtain ⟨hLsurj, hLker, _⟩ := hL
  have exists_digit (x : S) (hx : ∀ σ : (L ≃ₐ[K] L), σ • x = x) :
      ∃ a : R, ∃ y : S, (∀ σ : (L ≃ₐ[K] L), σ • y = y) ∧ x = i a + (p : S) * y := by
    have hfix : ∀ σ : (L ≃ₐ[K] L), σ ((S.subtype x).coeff 0) = (S.subtype x).coeff 0 := by
      intro σ
      exact (congrArg (fun w : WittVector p L ↦ w.coeff 0) (hact σ x)).symm.trans
        (congrArg (fun z : S ↦ (S.subtype z).coeff 0) (hx σ))
    obtain ⟨k, hk⟩ := fixed_residue hfix
    obtain ⟨a, ha⟩ := hKsurj k
    have hzero : x - i a ∈ RingHom.ker (cohenResidue p C) := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      change (S.subtype x).coeff 0 = (S.subtype (i a)).coeff 0
      rw [hiMap, WittVector.map_coeff]
      exact (congrArg f ha).trans hk |>.symm
    change RingHom.ker (cohenResidue p C) = Ideal.span {(p : S)} at hLker
    rw [hLker, Ideal.mem_span_singleton] at hzero
    obtain ⟨y, hxy⟩ := hzero
    have heq : x = i a + (p : S) * y := by
      rw [← hxy]
      abel
    have hia (σ : (L ≃ₐ[K] L)) : σ • i a = i a := by
      apply S.subtype_injective
      calc
        S.subtype (σ • i a) = WittVector.map σ.toRingHom (S.subtype (i a)) := hact σ (i a)
        _ = S.subtype (i a) := by
          rw [hiMap]
          ext j
          simp [f]
    refine ⟨a, y, fun σ ↦ mul_left_cancel₀ hp ?_, heq⟩
    have H := hx σ
    have hpfix : σ • (p : S) = p :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[K] L) S σ) p
    rw [heq, smul_add, smul_mul', hpfix, hia, add_right_inj] at H
    exact H
  have approximates (x : S) (hx : ∀ σ : (L ≃ₐ[K] L), σ • x = x) (n : ℕ) :
      ∃ a : R, ∃ y : S, x = i a + (p : S) ^ n * y := by
    induction n generalizing x with
    | zero => exact ⟨0, x, by simp⟩
    | succ n ih =>
      obtain ⟨a, y, hy, heq⟩ := exists_digit x hx
      obtain ⟨b, z, hz⟩ := ih y hy
      refine ⟨a + (p : R) * b, z, ?_⟩
      rw [heq, hz, map_add, map_mul, map_natCast, pow_succ]
      ring
  apply lift_from_invariants R.subtype S.subtype S.subtype_injective i hi hiMap hact
  · exact hLsurj
  · intro x hx
    obtain ⟨w, hw⟩ := fixed_witt (S.subtype x) fun σ ↦
      (hact σ x).symm.trans (congrArg S.subtype (hx σ))
    have hmem : w ∈ R := by
      change w ∈ cohenWitt p B
      rw [cohenWitt, Subring.mem_iInf]
      intro n
      obtain ⟨a, y, hxy⟩ := approximates x hx (n + 1)
      have htrunc : WittVector.truncate (n + 1)
          ((p : WittVector p L) ^ (n + 1) * S.subtype y) = 0 := by
        rw [← RingHom.mem_ker, WittVector.mem_ker_truncate]
        intro j hj
        rw [mul_comm]
        exact WittVector.mul_pow_charP_coeff_zero _ hj
      have hsame : WittVector.truncate (n + 1) (WittVector.map f w) =
          WittVector.truncate (n + 1) (WittVector.map f (R.subtype a)) := by
        rw [hw, ← hiMap, hxy, map_add, map_mul, map_pow, map_natCast,
          map_add, htrunc, add_zero]
      have he := truncate_eq_of_map f.injective _ hsame
      rw [Subring.mem_comap, he]
      exact (Subring.mem_iInf.mp a.property) n
    exact ⟨⟨w, hmem⟩, S.subtype_injective hw⟩

end Galois

end OMA.S_mo_477224

open OMA.S_mo_477224

theorem OMA.solution : type_of% @OMA.S_mo_477224.main := by
  intro p _ K L _ _ _ _ _ _ _
  exact ⟨ordinary_lift, fun B _ hK hL ↦ cohen_lift B hK hL⟩
