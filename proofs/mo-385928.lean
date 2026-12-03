import OMAStatements.S_mo_385928

open Polynomial TensorProduct OMA.S_mo_385928
open scoped TensorProduct

namespace WeilCounterexample

private abbrev K := DualNumber ℤ
private noncomputable abbrev ap : ℤ[X] := X^2 + 1
private abbrev A := AdjoinRoot ap
private noncomputable abbrev iA : A := AdjoinRoot.root ap
private noncomputable abbrev bp : A[X] := C (2*iA)*X
private abbrev B := AdjoinRoot bp
private noncomputable abbrev iB : B := AdjoinRoot.of bp iA
private noncomputable abbrev vB : B := AdjoinRoot.root bp

private noncomputable def makeA {R : Type} [CommRing R] (a : R) (h : a^2+1=0) :
    A →ₐ[ℤ] R := AdjoinRoot.liftAlgHom ap (Algebra.ofId ℤ R) a (by simpa [ap] using h)

private theorem relA {R : Type} [CommRing R] (g : A →ₐ[ℤ] R) :
    g iA ^ 2 + 1 = 0 := by
  have h := AdjoinRoot.aeval_algHom_eq_zero ap g
  simpa only [ap,map_add,map_pow,aeval_X,map_one] using h

private noncomputable def makeB {R : Type} [CommRing R] (a b : R)
    (ha : a^2+1=0) (hb : (2*a)*b=0) : B →ₐ[ℤ] R :=
  AdjoinRoot.liftAlgHom bp (makeA a ha) b (by
    simp only [bp,eval₂_mul,eval₂_C,eval₂_X,map_mul,map_ofNat,eval₂_ofNat,RingHom.coe_coe]
    simpa only [makeA,iA,AdjoinRoot.liftAlgHom_root] using hb)

private theorem relB : (2*iB)*vB = 0 := by
  have h := AdjoinRoot.eval₂_root bp
  simpa only [bp,eval₂_mul,eval₂_C,eval₂_X,map_mul,map_ofNat,eval₂_ofNat] using h

private theorem relI : iB^2 + 1 = 0 := by
  exact relA (AdjoinRoot.ofAlgHom ℤ bp)

private theorem extB {R : Type} [CommRing R] {g h : B →ₐ[ℤ] R}
    (hi : g iB = h iB) (hv : g vB = h vB) : g = h :=
  AdjoinRoot.algHom_ext' (AdjoinRoot.algHom_ext hi) hv

private noncomputable def decode (R : Type) [CommRing R] :
    R ⊗[ℤ] K →ₐ[ℤ] DualNumber R :=
  Algebra.TensorProduct.lift (TrivSqZeroExt.inlAlgHom ℤ R R)
    (DualNumber.lift ⟨(Algebra.ofId ℤ _,DualNumber.eps), DualNumber.eps_mul_eps,
      fun _ => Commute.all ..⟩) (fun _ _ => Commute.all ..)

private noncomputable def pack {R : Type} [CommRing R] (a b : R) : R ⊗[ℤ] K :=
  a ⊗ₜ[ℤ] 1 + b ⊗ₜ[ℤ] DualNumber.eps

private theorem decode_pack {R : Type} [CommRing R] (a b : R) :
    decode R (pack a b) = (⟨a,b⟩ : DualNumber R) := by
  simp only [pack,map_add,decode,Algebra.TensorProduct.lift_tmul,map_one,mul_one,DualNumber.lift_apply_eps]
  apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]

private theorem injDecode (R : Type) [CommRing R] : Function.Injective (decode R) := by
  let back : DualNumber R →ₐ[ℤ] R ⊗[ℤ] K := DualNumber.lift
    ⟨(Algebra.TensorProduct.includeLeft,Algebra.TensorProduct.includeRight DualNumber.eps),
    by rw [← map_mul,DualNumber.eps_mul_eps,map_zero],fun _ => Commute.all ..⟩
  have H : back.comp (decode R) = AlgHom.id ℤ _ := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change back (decode R (a ⊗ₜ[ℤ] 1)) = a ⊗ₜ[ℤ] 1
      simp [decode,back,Algebra.TensorProduct.lift_tmul,TrivSqZeroExt.inlAlgHom_apply]
    · apply DualNumber.algHom_ext
      change back (decode R ((1:R) ⊗ₜ[ℤ] DualNumber.eps)) = (1:R) ⊗ₜ[ℤ] DualNumber.eps
      simp [decode,back,Algebra.TensorProduct.lift_tmul]
  exact (show Function.LeftInverse back (decode R) from fun a => AlgHom.congr_fun H a).injective

private theorem pack_decode {R : Type} [CommRing R] (x : R ⊗[ℤ] K) :
    pack (decode R x).fst (decode R x).snd = x := by
  apply injDecode R
  rw [decode_pack]
  rfl

private theorem dual_square {R : Type} [CommRing R] (x : DualNumber R) :
    x^2+1=0 ↔ x.fst^2+1=0 ∧ 2*x.fst*x.snd=0 := by
  rw [TrivSqZeroExt.ext_iff]
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_pow,TrivSqZeroExt.fst_one,
    TrivSqZeroExt.fst_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_one,TrivSqZeroExt.snd_zero,
    add_zero,pow_two,DualNumber.snd_mul]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linear_combination h₂⟩

private noncomputable def universal : A →ₐ[ℤ] B ⊗[ℤ] K :=
  makeA (pack iB vB) (by
    apply injDecode B
    rw [map_add,map_pow,map_one,map_zero,decode_pack]
    exact (dual_square (R := B) (⟨iB,vB⟩ : DualNumber B)).mpr ⟨relI,relB⟩)

private theorem coordinate {R : Type} [CommRing R] (g : B →ₐ[ℤ] R) :
    ((Algebra.TensorProduct.map g (AlgHom.id ℤ K)).comp universal) iA = pack (g iB) (g vB) := by
  change (Algebra.TensorProduct.map g (AlgHom.id ℤ K)) (universal iA) = _
  have h : universal iA = pack iB vB := AdjoinRoot.liftAlgHom_root ..
  rw [h]
  unfold pack
  erw [map_add,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
  rfl
  
private theorem rep : represents universal := by
  intro R inst alg
  have hcanonical : alg = Ring.toIntAlgebra R := Subsingleton.elim _ _
  subst alg
  constructor
  · intro g h he
    have H := congrArg (decode R) (AlgHom.congr_fun he iA)
    simp only [coordinate,decode_pack] at H
    exact extB (congrArg TrivSqZeroExt.fst H) (congrArg TrivSqZeroExt.snd H)
  · intro g
    let x := decode R (g iA)
    have h : x^2+1=0 := by
      change (decode R (g iA))^2+1=0
      exact relA ((decode R).comp g)
    obtain ⟨ha,hb⟩ := (dual_square x).mp h
    refine ⟨makeB x.fst x.snd ha hb,AdjoinRoot.algHom_ext ?_⟩
    rw [coordinate]
    simpa only [makeB,iB,vB,AdjoinRoot.liftAlgHom_of,AdjoinRoot.liftAlgHom_root,
      makeA,iA] using pack_decode (g iA)

private theorem rigid : Subsingleton (Derivation ℤ A A) := by
  have hm : ap.Monic := by simpa [ap] using (monic_X_pow_add_C (1:ℤ) (by decide : (2:ℕ) ≠ 0))
  letI : Module.Free ℤ A := hm.free_adjoinRoot
  have hi : iA^2+1=0 := relA (AlgHom.id ℤ A)
  have zero (D : Derivation ℤ A A) : D = 0 := by
    apply Derivation.ext_of_adjoin_eq_top ({iA}:Set A) AdjoinRoot.adjoinRoot_eq_top
    rintro a (rfl : a = iA)
    have H := congrArg D hi
    simp only [map_add,Derivation.leibniz_pow, Nat.reduceSub,pow_one,smul_eq_mul,
      two_nsmul,Derivation.map_one_eq_zero,add_zero,map_zero] at H
    have h : (2:ℤ) • D iA = 0 := by
      rw [two_zsmul]
      linear_combination -iA*H + (2 * D iA)*hi
    exact (smul_eq_zero.mp h).resolve_left (by decide)
  exact ⟨fun D E => (zero D).trans (zero E).symm⟩

private theorem motion : ∃ D : Derivation ℤ B B, D ≠ 0 := by
  let tau : B →ₐ[ℤ] DualNumber B := makeB ⟨iB,0⟩ ⟨vB,vB⟩
    ((dual_square _).mpr ⟨relI,by simp [TrivSqZeroExt.snd]⟩)
    (by
      rw [show (2 : DualNumber B) = 1+1 by norm_num]
      apply TrivSqZeroExt.ext
      · change ((1+1)*iB)*vB = 0
        linear_combination relB
      · change ((1+1)*iB)*vB + ((1+1)*0 + (0+0)*iB)*vB = 0
        linear_combination relB)
  have taui : tau iB = (⟨iB,0⟩ : DualNumber B) :=
    (AdjoinRoot.liftAlgHom_of ..).trans (AdjoinRoot.liftAlgHom_root ..)
  have tauv : tau vB = (⟨vB,vB⟩ : DualNumber B) := AdjoinRoot.liftAlgHom_root ..
  have ht : (TrivSqZeroExt.fstHom ℤ B B).comp tau = AlgHom.id ℤ B := by
    apply extB
    · exact congrArg TrivSqZeroExt.fst taui
    · exact congrArg TrivSqZeroExt.fst tauv
  have first (a : B) : (tau a).fst = a := AlgHom.congr_fun ht a
  let D : Derivation ℤ B B :=
    { toLinearMap := ((TrivSqZeroExt.sndHom B B).restrictScalars ℤ).comp tau.toLinearMap
      map_one_eq_zero' := by change (tau 1).snd = 0; rw [map_one]; rfl
      leibniz' := by
        intro a b
        change (tau (a*b)).snd = a*(tau b).snd+b*(tau a).snd
        rw [map_mul,DualNumber.snd_mul,first,first,mul_comm (tau a).snd] }
  have hv : vB ≠ 0 := by
    let test : B →ₐ[ℤ] ZMod 2 := makeB 1 1 (by decide) (by decide)
    intro he
    have H := congrArg test he
    change test vB = test 0 at H
    simp [vB,test,makeB] at H
  refine ⟨D,fun he => hv ?_⟩
  have H := Derivation.congr_fun he vB
  change (tau vB).snd = 0 at H
  rw [tauv] at H
  exact H

end WeilCounterexample

open WeilCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385928.main) := by
  intro H
  have hfree : Module.Free ℤ K := (inferInstance : Module.Free ℤ (ℤ × ℤ))
  have hfinite : Module.Finite ℤ K := (inferInstance : Module.Finite ℤ (ℤ × ℤ))
  obtain ⟨e⟩ := H ℤ A K B inferInstance hfree hfinite universal rep
  letI := universal.toRingHom.toAlgebra
  letI := rigid
  obtain ⟨D,hD⟩ := motion
  exact hD (e.injective (Subsingleton.elim _ _))

