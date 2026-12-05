import OMAStatements.S_mo_323166

open scoped DualNumber DirectSum

namespace OMA.X_mo_323166

open OMA.S_mo_323166

private def toDerivation {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {p : A →ₐ[K] K} (f : LiftAt p) : DerivationAt p := by
  refine ⟨(TrivSqZeroExt.sndHom K K).comp f.val.toLinearMap, ?_⟩
  intro a b
  change (f.val (a * b)).snd = p a * (f.val b).snd + (f.val a).snd * p b
  rw [map_mul, TrivSqZeroExt.snd_mul]
  rw [← f.prop a, ← f.prop b]
  rfl

private def toLift {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {p : A →ₐ[K] K} (D : DerivationAt p) : LiftAt p := by
  have h1 : D.val 1 = 0 := by
    have h := D.prop 1 1
    simp only [mul_one, map_one, one_mul] at h
    linear_combination -h
  refine ⟨{
    toFun := fun a => ⟨p a, D.val a⟩
    map_one' := by ext <;> simp [h1]
    map_zero' := by ext <;> simp
    map_add' := fun a b => by
      ext
      · exact map_add p a b
      · exact map_add D.val a b
    map_mul' := fun a b => by
      ext
      · exact map_mul p a b
      · exact D.prop a b
    commutes' := fun r => by
      ext
      · change p (algebraMap K A r) = r
        simpa using p.commutes r
      · change D.val (algebraMap K A r) = 0
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  }, fun _ => rfl⟩

end OMA.X_mo_323166

open OMA.S_mo_323166 OMA.X_mo_323166 in
theorem OMA.solution : type_of% @OMA.S_mo_323166.main := by
  constructor
  · intro K A _ _ _ p
    refine ⟨⟨toDerivation, toLift, ?_, ?_⟩⟩
    · intro f
      apply Subtype.ext
      apply AlgHom.ext
      intro a
      exact TrivSqZeroExt.ext (f.prop a).symm rfl
    · intro D
      rfl
  · intro K _ M _ _ d hd
    let V := ⨁ i, M i
    let D : Module.End K V :=
      DirectSum.toModule K ℤ V fun i => (DirectSum.lof K ℤ M (i - 1)).comp (d i)
    have hD (i : ℤ) (x : M i) :
        D (DirectSum.lof K ℤ M i x) = DirectSum.lof K ℤ M (i - 1) (d i x) := by
      exact DirectSum.toModule_lof K i x
    have hsq : D * D = 0 := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      change D (D (DirectSum.lof K ℤ M i x)) = 0
      rw [hD, hD, hd, map_zero]
    let data : {fe : (K →ₐ[K] Module.End K V) × Module.End K V //
        fe.2 * fe.2 = 0 ∧ ∀ a, Commute fe.2 (fe.1 a)} :=
      ⟨(Algebra.ofId K (Module.End K V), D), hsq, fun a => Algebra.commute_algebraMap_right a D⟩
    refine ⟨DualNumber.lift data, fun i x => ?_, fun f hf => ?_⟩
    · rw [DualNumber.lift_apply_eps]
      exact hD i x
    · have hD' : f DualNumber.eps = D := by
        apply DirectSum.linearMap_ext
        intro i
        apply LinearMap.ext
        intro x
        exact (hf i x).trans (hD i x).symm
      apply DualNumber.lift.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      rw [DualNumber.coe_lift_symm_apply]
      refine Prod.ext ?_ hD'
      exact AlgHom.ext fun a => f.commutes a
