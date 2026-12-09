import OMAStatements.S_mo_458595

open scoped TensorProduct
open FiniteField CategoryTheory

namespace OMA.S_mo_458595

section Torus

variable (k : Type) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

private lemma frob_ne_one : Extension.frob k p 2 ≠ 1 := by
  intro h
  have hc : Nat.card ((Extension k p 2) ≃ₐ[k] (Extension k p 2)) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨1, fun g => ?_⟩
    obtain ⟨i, _, hi⟩ := Extension.exists_frob_pow_eq k p 2 g
    simpa [h] using hi.symm
  rw [natCard_algEquiv_extension k p 2] at hc
  omega

private lemma extension_tensor : Nonempty (((Extension k p 2) ⊗[k] (Extension k p 2)) ≃ₐ[(Extension k p 2)] ((Extension k p 2) × (Extension k p 2))) := by
  let σ := Extension.frob k p 2
  let g := (AlgHom.id k (Extension k p 2)).prod σ.toAlgHom
  let f := (AlgHom.liftEquiv k (Extension k p 2) (Extension k p 2) ((Extension k p 2) × (Extension k p 2))) g
  have happly (a b : (Extension k p 2)) : f (a ⊗ₜ[k] b) = (a * b, a * σ b) := by
    simp [f, g, Algebra.smul_def]
  have hsurj : Function.Surjective f := by
    have hne : ∃ a : (Extension k p 2), σ a ≠ a := by
      by_contra! h
      exact frob_ne_one k p (AlgEquiv.ext h)
    obtain ⟨a, ha⟩ := hne
    rintro ⟨u, v⟩
    let d := (v - u) / (σ a - a)
    have hd : d * (σ a - a) = v - u := div_mul_cancel₀ _ (sub_ne_zero.mpr ha)
    refine ⟨u ⊗ₜ[k] 1 + d • ((1 : (Extension k p 2)) ⊗ₜ[k] a - a ⊗ₜ[k] 1), ?_⟩
    rw [map_add, map_smul, map_sub, happly, happly, happly]
    simp [Algebra.smul_def, hd]
  have hdim : Module.finrank (Extension k p 2) ((Extension k p 2) ⊗[k] (Extension k p 2)) = Module.finrank (Extension k p 2) ((Extension k p 2) × (Extension k p 2)) := by
    rw [Module.finrank_baseChange, finrank_extension, Module.finrank_prod]
    simp
  have hinj := (f.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

private lemma lie_equiv :
    letI : LieRing (k × k) := LieRing.ofAssociativeRing
    letI : LieRing (Extension k p 2) := LieRing.ofAssociativeRing
    Nonempty ((k × k) ≃ₗ⁅k⁆ (Extension k p 2)) := by
  let := LieRing.ofAssociativeRing (A := k × k)
  let := LieRing.ofAssociativeRing (A := Extension k p 2)
  have hdim : Module.finrank k (k × k) = Module.finrank k (Extension k p 2) := by
    rw [Module.finrank_prod, finrank_extension]
    simp
  exact ⟨{ LinearEquiv.ofFinrankEq (k × k) (Extension k p 2) hdim with
    map_lie' := by
      intro a b
      simp [LieRing.of_associative_ring_bracket, mul_comm] }⟩

private lemma no_restricted_equiv :
    letI : LieRing (k × k) := LieRing.ofAssociativeRing
    letI : LieRing (Extension k p 2) := LieRing.ofAssociativeRing
    ¬ ∃ e : (k × k) ≃ₗ⁅k⁆ (Extension k p 2), ∀ a, e (a ^ p) = (e a) ^ p := by
  let := LieRing.ofAssociativeRing (A := k × k)
  let := LieRing.ofAssociativeRing (A := Extension k p 2)
  rintro ⟨e, he⟩
  have hiter (m : ℕ) (a : k × k) : e (a ^ p ^ m) = (e a) ^ p ^ m := by
    induction m generalizing a with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, ih, he, pow_mul]
  let := ZMod.algebra k p
  have hq (a : k × k) : e (a ^ Nat.card k) = (e a) ^ Nat.card k := by
    rw [← pow_finrank_eq_natCard p k]
    exact hiter _ a
  have hfix (a : k × k) : a ^ Nat.card k = a := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Prod.ext (pow_card a.1) (pow_card a.2)
  apply frob_ne_one k p
  ext x
  obtain ⟨a, rfl⟩ := e.surjective x
  change Extension.frob k p 2 (e a) = e a
  rw [Extension.frob_apply, ← hq, hfix]

end Torus

private noncomputable def splitChart
    (L : Type) [CommRing L] (R : CommAlgCat L) :
    (R ⊗[L] (L × L)) ≃ₐ[L] (R × R) :=
  let i := Algebra.TensorProduct.rid L L R
  (Algebra.TensorProduct.prodRight L L R L L).trans (i.prodCongr i)

private lemma splitChart_tmul (L : Type) [CommRing L] (R : CommAlgCat L)
    (r : R) (a : L × L) :
    splitChart L R (r ⊗ₜ[L] a) = (a.1 • r, a.2 • r) := rfl

private lemma splitGroup_iso (k : Type) [CommRing k] :
    Nonempty (unitsGroup k (k × k) ≅ splitGroup k) := by
  refine ⟨NatIso.ofComponents (fun R =>
      ((Units.mapEquiv (splitChart k R).toMulEquiv).trans MulEquiv.prodUnits).toCommGrpIso) ?_⟩
  intro R S f
  apply CommGrpCat.ext
  intro u
  have h (z : R ⊗[k] (k × k)) :
      splitChart k S (Algebra.TensorProduct.map f.hom (AlgHom.id k (k × k)) z) =
        (f.hom (splitChart k R z).1, f.hom (splitChart k R z).2) := by
    induction z using TensorProduct.induction_on with
    | zero => simp; rfl
    | tmul r a => simp [splitChart_tmul]
    | add x y hx hy => simp [hx, hy]
  change (Units.mapEquiv (splitChart k S).toMulEquiv
      (Units.map (Algebra.TensorProduct.map f.hom (AlgHom.id k (k × k))).toMonoidHom u)
        |> MulEquiv.prodUnits) =
      ((Units.map f.hom.toMonoidHom).prodMap (Units.map f.hom.toMonoidHom))
        (MulEquiv.prodUnits (Units.mapEquiv (splitChart k R).toMulEquiv u))
  exact Prod.ext (Units.ext (congrArg Prod.fst (h u.val)))
    (Units.ext (congrArg Prod.snd (h u.val)))

private noncomputable def baseChangeChart {k L A : Type} [CommRing k] [CommRing L]
    [CommRing A] [Algebra k L] [Algebra k A]
    (e : (L ⊗[k] A) ≃ₐ[L] (L × L)) (R : CommAlgCat L) :
    ((restrictAlgebras k L).obj R ⊗[k] A) ≃+* (R × R) := by
  letI : Algebra k R := (algebraMap L R).comp (algebraMap k L) |>.toAlgebra
  letI : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq' rfl
  let i := Algebra.TensorProduct.rid L L R
  exact (((Algebra.TensorProduct.congr i.symm (AlgEquiv.refl : A ≃ₐ[k] A)).trans
    (Algebra.TensorProduct.assoc k L L R L A)).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[L] R) e).trans (splitChart L R))).toRingEquiv

private lemma baseChangeChart_tmul {k L A : Type} [CommRing k] [CommRing L]
    [CommRing A] [Algebra k L] [Algebra k A]
    (e : (L ⊗[k] A) ≃ₐ[L] (L × L)) (R : CommAlgCat L)
    (r : (restrictAlgebras k L).obj R) (a : A) :
    baseChangeChart e R (r ⊗ₜ[k] a) =
      ((e (1 ⊗ₜ[k] a)).1 • (show R from r), (e (1 ⊗ₜ[k] a)).2 • (show R from r)) := rfl

private lemma baseChange_iso {k L A : Type} [CommRing k] [CommRing L]
    [CommRing A] [Algebra k L] [Algebra k A] (e : (L ⊗[k] A) ≃ₐ[L] (L × L)) :
    Nonempty (restrictAlgebras k L ⋙ unitsGroup k A ≅ splitGroup L) := by
  refine ⟨NatIso.ofComponents (fun R =>
      ((Units.mapEquiv (baseChangeChart e R).toMulEquiv).trans MulEquiv.prodUnits).toCommGrpIso) ?_⟩
  intro R S f
  apply CommGrpCat.ext
  intro u
  let g := ((restrictAlgebras k L).map f).hom
  have hg (r : (restrictAlgebras k L).obj R) : (show S from g r) = f.hom (show R from r) := rfl
  have h (z : (restrictAlgebras k L).obj R ⊗[k] A) :
      baseChangeChart e S (Algebra.TensorProduct.map g (AlgHom.id k A) z) =
        (f.hom (baseChangeChart e R z).1, f.hom (baseChangeChart e R z).2) := by
    induction z using TensorProduct.induction_on with
    | zero => simp; rfl
    | tmul r a =>
      rw [Algebra.TensorProduct.map_tmul, baseChangeChart_tmul e S, baseChangeChart_tmul e R]
      simp only [hg]
      apply Prod.ext <;> exact (f.hom.toLinearMap.map_smul _ (show R from r)).symm
    | add x y hx hy => simp [hx, hy]
  change (Units.mapEquiv (baseChangeChart e S).toMulEquiv
      (Units.map (Algebra.TensorProduct.map g (AlgHom.id k A)).toMonoidHom u)
        |> MulEquiv.prodUnits) =
      ((Units.map f.hom.toMonoidHom).prodMap (Units.map f.hom.toMonoidHom))
        (MulEquiv.prodUnits (Units.mapEquiv (baseChangeChart e R).toMulEquiv u))
  exact Prod.ext (Units.ext (congrArg Prod.fst (h u.val)))
    (Units.ext (congrArg Prod.snd (h u.val)))

section Tangent

open TrivSqZeroExt

variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A]

private def dualMap : TrivSqZeroExt k k →ₐ[k] TrivSqZeroExt A A where
  toFun d := (algebraMap k A d.fst, algebraMap k A d.snd)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add (algebraMap k A) x.fst y.fst
    · exact map_add (algebraMap k A) x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap k A) x.fst y.fst
    · change algebraMap k A (x.fst * y.snd + x.snd * y.fst) =
        algebraMap k A x.fst * algebraMap k A y.snd +
          algebraMap k A x.snd * algebraMap k A y.fst
      simp only [map_add, map_mul]
  commutes' r := by
    apply TrivSqZeroExt.ext <;> simp [algebraMap_eq_inl']

private noncomputable def dualTensorMap :
    (TrivSqZeroExt k k ⊗[k] A) →ₐ[k] TrivSqZeroExt A A :=
  Algebra.TensorProduct.lift (dualMap k A) (inlAlgHom k A A) fun _ _ => Commute.all _ _

private lemma dualTensorMap_tmul (d : TrivSqZeroExt k k) (a : A) :
    dualTensorMap k A (d ⊗ₜ[k] a) = (d.fst • a, d.snd • a) := by
  rw [dualTensorMap, Algebra.TensorProduct.lift_tmul]
  apply TrivSqZeroExt.ext
  · exact (Algebra.smul_def d.fst a).symm
  · change algebraMap k A d.fst * 0 + algebraMap k A d.snd * a = d.snd • a
    rw [mul_zero, zero_add, Algebra.smul_def]

private noncomputable def dualTensorEquiv :
    (TrivSqZeroExt k k ⊗[k] A) ≃ₐ[k] TrivSqZeroExt A A := by
  let inverse (x : TrivSqZeroExt A A) : TrivSqZeroExt k k ⊗[k] A :=
    (1 : TrivSqZeroExt k k) ⊗ₜ[k] x.fst + (inr 1 : TrivSqZeroExt k k) ⊗ₜ[k] x.snd
  have hleft : Function.LeftInverse inverse (dualTensorMap k A) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [inverse]
    | tmul d a =>
      rw [dualTensorMap_tmul]
      change (1 : TrivSqZeroExt k k) ⊗ₜ[k] (d.fst • a) +
          (inr 1 : TrivSqZeroExt k k) ⊗ₜ[k] (d.snd • a) = d ⊗ₜ[k] a
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      apply TrivSqZeroExt.ext <;> simp
    | add x y hx hy =>
      rw [map_add]
      have hadd (u v : TrivSqZeroExt A A) : inverse (u + v) = inverse u + inverse v := by
        simp [inverse, TensorProduct.tmul_add, add_add_add_comm]
      rw [hadd, hx, hy]
  have hright : Function.RightInverse inverse (dualTensorMap k A) := by
    intro x
    apply TrivSqZeroExt.ext <;>
      simp only [inverse, map_add, dualTensorMap_tmul, fst_one, snd_one,
        fst_inr, snd_inr, one_smul, zero_smul]
    · exact add_zero x.fst
    · exact zero_add x.snd
  exact AlgEquiv.ofBijective (dualTensorMap k A) ⟨hleft.injective, hright.surjective⟩

private lemma dualChart : ∃ e, tangentChart k A e := by
  let e := dualTensorEquiv k A
  refine ⟨e, dualTensorMap_tmul k A, ?_⟩
  intro T
  have haug (z : TrivSqZeroExt k k ⊗[k] A) :
      (e z).fst = Algebra.TensorProduct.lid k A
        (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k k) (AlgHom.id k A) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul d a =>
      change (dualTensorMap k A (d ⊗ₜ[k] a)).fst = _
      simp [dualTensorMap_tmul, Algebra.TensorProduct.lid_tmul]
    | add x y hx hy => simp [hx, hy]
  constructor
  · rintro ⟨a, rfl⟩
    let x : TrivSqZeroExt A A := (1, a)
    have hx : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr isUnit_one
    let u : (TrivSqZeroExt k k ⊗[k] A)ˣ := Units.map e.symm.toMonoidHom hx.unit
    have hu : u ∈ tangentPoints k A := by
      change Units.map (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k k)
        (AlgHom.id k A)).toMonoidHom u = 1
      apply Units.ext
      apply (Algebra.TensorProduct.lid k A).injective
      change Algebra.TensorProduct.lid k A
        (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k k) (AlgHom.id k A) u.val) =
          Algebra.TensorProduct.lid k A 1
      rw [map_one, ← haug]
      change (e (e.symm hx.unit.val)).fst = 1
      rw [AlgEquiv.apply_symm_apply, IsUnit.unit_spec]
      rfl
    refine ⟨⟨u, hu⟩, ?_⟩
    change Algebra.lmul k A a = Algebra.lmul k A (e (e.symm hx.unit.val)).snd
    rw [AlgEquiv.apply_symm_apply, IsUnit.unit_spec]
    rfl
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl⟩

end Tangent

private lemma compareTangent (k : Type) [Field k] [Finite k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let V := (Algebra.lmul k (k × k)).range
    let W := (Algebra.lmul k (Extension k p 2)).range
    letI : LieRing V := LieRing.ofAssociativeRing
    letI : LieRing W := LieRing.ofAssociativeRing
    Nonempty (V ≃ₗ⁅k⁆ W) ∧
    ¬ ∃ e : V ≃ₗ⁅k⁆ W, ∀ a, e (a ^ p) = (e a) ^ p := by
  let e₁ := AlgEquiv.ofInjective (Algebra.lmul k (k × k)) Algebra.lmul_injective
  let e₂ := AlgEquiv.ofInjective (Algebra.lmul k (Extension k p 2)) Algebra.lmul_injective
  let : LieRing (k × k) := LieRing.ofAssociativeRing
  let : LieRing (Extension k p 2) := LieRing.ofAssociativeRing
  let : LieRing (Algebra.lmul k (k × k)).range := LieRing.ofAssociativeRing
  let : LieRing (Algebra.lmul k (Extension k p 2)).range := LieRing.ofAssociativeRing
  dsimp
  constructor
  · obtain ⟨e⟩ := lie_equiv k p
    exact ⟨e₁.toLieEquiv.symm.trans (e.trans e₂.toLieEquiv)⟩
  · rintro ⟨e, he⟩
    apply no_restricted_equiv k p
    refine ⟨e₁.toLieEquiv.trans (e.trans e₂.toLieEquiv.symm), fun a => ?_⟩
    change e₂.symm (e (e₁ (a ^ p))) = e₂.symm (e (e₁ a)) ^ p
    rw [map_pow, he, map_pow]

private lemma enveloping_equiv (k : Type) [Field k] (A B : Type) [LieRing A] [LieRing B]
    [LieAlgebra k A] [LieAlgebra k B] (e : A ≃ₗ⁅k⁆ B) :
    Nonempty (UniversalEnvelopingAlgebra k A ≃ₐ[k] UniversalEnvelopingAlgebra k B) := by
  let := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra k A)
  let := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra k B)
  let f := UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp e.toLieHom)
  let g := UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp e.symm.toLieHom)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro b
    change f (g (UniversalEnvelopingAlgebra.ι k b)) = UniversalEnvelopingAlgebra.ι k b
    simp [f, g]
  · apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro a
    change g (f (UniversalEnvelopingAlgebra.ι k a)) = UniversalEnvelopingAlgebra.ι k a
    simp [f, g]

end OMA.S_mo_458595

open OMA.S_mo_458595

theorem OMA.solution : type_of% @OMA.S_mo_458595.main := by
  constructor
  · intro k _ _ p _ _
    obtain ⟨e⟩ := extension_tensor k p
    exact ⟨splitGroup_iso k, baseChange_iso e, dualChart k (k × k), dualChart k _,
      compareTangent k p⟩
  · intro k _ A B _ _ _ _ ⟨e⟩
    exact enveloping_equiv k A B e
