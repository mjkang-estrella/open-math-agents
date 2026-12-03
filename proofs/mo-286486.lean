import OMAStatements.S_mo_286486

namespace OMA.X_mo_286486
open CategoryTheory CategoryTheory.Abelian ModuleCat LinearMap Submodule
universe u
noncomputable section

variable {A : Type u} [Ring A]

abbrev J (A : Type u) [Ring A] : Submodule A A := Module.jacobson A A

abbrev quotientSeq (I : Submodule A A) : ShortComplex (ModuleCat.{u} A) :=
  ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ (by ext; simp)

theorem quotient_exact (I : Submodule A A) : (quotientSeq I).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ I)
    I.injective_subtype I.mkQ_surjective

theorem lift_mod (M : ModuleCat.{u} A)
    (h : Subsingleton (Ext M (ModuleCat.of A (J A)) 1)) (g : M →ₗ[A] (A ⧸ J A)) :
    ∃ f : M →ₗ[A] A, (J A).mkQ.comp f = g := by
  let S := quotientSeq (J A)
  obtain ⟨e,he⟩ := Ext.covariant_sequence_exact₃ M (quotient_exact (J A))
    (Ext.mk₀ (ModuleCat.ofHom g)) (n₁ := 1) rfl (h.elim _ _)
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective e
  refine ⟨f.hom,?_⟩
  have hh : f ≫ ModuleCat.ofHom (J A).mkQ = ModuleCat.ofHom g :=
    Ext.homEquiv₀.symm.injective (by simpa [Ext.mk₀_comp_mk₀] using he)
  exact congrArg ModuleCat.Hom.hom hh

theorem descend {U V W : Type u} [AddCommGroup U] [Module A U] [AddCommGroup V]
    [Module A V] [AddCommGroup W] [Module A W] (f : U →ₗ[A] V) (hf : Function.Surjective f)
    (g : U →ₗ[A] W) (hg : f.ker ≤ g.ker) :
    ∃ d : V →ₗ[A] W, ∀ x, d (f x) = g x := by
  refine ⟨(f.ker.liftQ g hg).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap,?_⟩
  intro x
  simp

theorem section_of_semisimple {U V : Type u} [AddCommGroup U] [Module A U] [AddCommGroup V]
    [Module A V] [IsSemisimpleModule A U] (f : U →ₗ[A] V) (hf : Function.Surjective f) :
    ∃ d : V →ₗ[A] U, ∀ x, f (d x) = x := by
  obtain ⟨N,hN⟩ := exists_isCompl f.ker
  let e := f.quotKerEquivOfSurjective hf
  let w := f.ker.quotientEquivOfIsCompl N hN
  refine ⟨N.subtype.comp (w.toLinearMap.comp e.symm.toLinearMap),?_⟩
  intro x
  have hh := Submodule.mk_quotientEquivOfIsCompl_apply hN (e.symm x)
  exact (congrArg e hh).trans (e.apply_symm_apply x)

theorem projective_test [IsArtinianRing A] [IsNoetherianRing A]
    (M : ModuleCat.{u} A) [Module.Finite A M] (h : Subsingleton (Ext M (of A (J A)) 1)) :
    Projective M := by
  classical
  obtain ⟨s,p,hp⟩ := Module.Finite.exists_fin' A M
  let J₀ := J A
  let B := Fin s → (A ⧸ J₀)
  let q : (Fin s → A) →ₗ[A] B := LinearMap.pi fun i => J₀.mkQ.comp (LinearMap.proj i)
  have hq : Function.Surjective q := by
    intro b
    choose a ha using fun i => J₀.mkQ_surjective (b i)
    exact ⟨a,funext ha⟩
  let Z := Module.jacobson A M
  have hrad : q.ker ≤ (Z.mkQ.comp p).ker := by
    intro x hx
    have hx' : q x = 0 := hx
    have hi (i : Fin s) : x i ∈ J₀ := (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx' i)
    change Z.mkQ (p x) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← Finset.univ_sum_single x, map_sum]
    apply Z.sum_mem
    intro i _
    exact Module.le_comap_jacobson (p.comp (LinearMap.single A (fun _ : Fin s => A) i)) (hi i)
  obtain ⟨r,hr⟩ := descend q hq (Z.mkQ.comp p) hrad
  have hr' : Function.Surjective r := by
    intro b
    obtain ⟨a,rfl⟩ := Z.mkQ_surjective b
    obtain ⟨x,rfl⟩ := hp a
    exact ⟨q x,hr x⟩
  haveI : IsSemisimpleModule A (A ⧸ J₀) := by
    apply (IsArtinian.isSemisimpleModule_iff_jacobson A _).mpr
    rw [← Module.map_jacobson_of_ker_le J₀.mkQ_surjective (by simp [J₀,J])]
    apply le_bot_iff.mp
    rw [Submodule.map_le_iff_le_comap,Submodule.comap_bot,Submodule.ker_mkQ]
  obtain ⟨i,hi⟩ := section_of_semisimple r hr'
  choose f hf using fun j : Fin s => lift_mod M h ((LinearMap.proj j).comp (i.comp Z.mkQ))
  let g := LinearMap.pi f
  have hg (x : M) : q (g x) = i (Z.mkQ x) := funext fun j => DFunLike.congr_fun (hf j) x
  have hid (x : M) : Z.mkQ (p (g x)) = Z.mkQ x := (hr _).symm.trans ((congrArg r (hg x)).trans (hi _))
  let a := p.comp g
  have hs : Function.Surjective a := by
    rw [← LinearMap.range_eq_top]
    obtain ht | ⟨N,hN,hle⟩ := eq_top_or_exists_le_coatom a.range
    · exact ht
    · exfalso
      apply hN.ne_top
      apply top_unique
      intro x _
      have hZ : x - a x ∈ Z := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change Z.mkQ (x-a x) = 0
        change Z.mkQ (x-p (g x)) = 0
        rw [map_sub,hid,sub_self]
      have hh : x - a x ∈ N := (sInf_le (show N ∈ {m : Submodule A M | IsCoatom m} from hN)) hZ
      simpa using N.add_mem hh (hle (LinearMap.mem_range_self a x))
  let iso := LinearEquiv.ofBijective a ⟨IsNoetherian.injective_of_surjective_endomorphism a hs,hs⟩
  haveI : Module.Projective A M := Module.Projective.of_split (g.comp iso.symm.toLinearMap) p (by
    ext x
    exact iso.apply_symm_apply x)
  infer_instance

theorem pd_of_vanishing [IsArtinianRing A] [IsNoetherianRing A] (n : ℕ)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (h : Subsingleton (Ext M (of A (J A)) (n+1))) : HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero => exact projective_iff_hasProjectiveDimensionLT_one.mp (projective_test M h)
  | succ n ih =>
    obtain ⟨s,p,hp⟩ := Module.Finite.exists_fin' A M
    let S := p.shortComplexKer
    have hS := LinearMap.shortExact_shortComplexKer hp
    haveI hP : Projective S.X₂ := (IsProjective.iff_projective (R := A) (Fin s → A)).mp inferInstance
    apply (hS.hasProjectiveDimensionLT_X₃_iff n hP).mpr
    haveI : Module.Finite A S.X₁ := inferInstanceAs (Module.Finite A p.ker)
    apply ih S.X₁
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨a,ha⟩ := Ext.contravariant_sequence_exact₁ hS (of A (J A)) e (n₁ := n+1+1)
      (by omega) (h.elim _ _)
    rw [← ha,Ext.eq_zero_of_projective a,Ext.comp_zero]

theorem baer_of_ext (M : ModuleCat.{u} A)
    (h : ∀ I : Ideal A, Subsingleton (Ext (of A (A ⧸ (I : Submodule A A))) M 1)) :
    Injective M := by
  apply (Module.injective_iff_injective_object A M).mp
  apply Module.Baer.injective
  intro I g
  obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₁ (quotient_exact I) M (Ext.mk₀ (ofHom g))
    (n₁ := 1) rfl ((h I).elim _ _)
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective x
  have hh : (ofHom I.subtype) ≫ f = ofHom g :=
    Ext.homEquiv₀.symm.injective (by simpa [Ext.mk₀_comp_mk₀] using hx)
  exact ⟨f.hom,fun x hx => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) ⟨x,hx⟩⟩

theorem idim_of_cyclic (n : ℕ) (M : ModuleCat.{u} A)
    (h : ∀ I : Ideal A, Subsingleton (Ext (of A (A ⧸ (I : Submodule A A))) M (n+1))) :
    HasInjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero => exact injective_iff_hasInjectiveDimensionLT_one.mp (baer_of_ext M h)
  | succ n ih =>
    obtain ⟨I,hI,f,_⟩ := EnoughInjectives.presentation M
    let S := ModuleCat.shortComplexOfCompEqZero _ _ f.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
    have hS := ModuleCat.shortComplex_shortExact S f.hom.exact_map_mkQ_range
      ((ModuleCat.mono_iff_injective f).mp inferInstance) (Submodule.mkQ_surjective _)
    apply (hS.hasInjectiveDimensionLT_X₃_iff n hI).mp
    apply ih S.X₃
    intro D
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ _ hS e (n₁ := n+1+1) rfl ((h D).elim _ _)
    rw [← ha,Ext.eq_zero_of_injective a,Ext.zero_comp]

end
end OMA.X_mo_286486

open CategoryTheory CategoryTheory.Abelian ModuleCat OMA.X_mo_286486 in
theorem OMA.solution : type_of% @OMA.S_mo_286486.main := by
  intro k A _ _ _ _ n
  haveI : IsArtinianRing A := isArtinian_of_tower k (S := A) (M := A) inferInstance
  haveI : IsNoetherianRing A := isNoetherian_of_tower k (S := A) (M := A) inferInstance
  refine ⟨fun h M => idim_of_cyclic n M fun I => ?_, fun h => h _⟩
  let Q := of A (A ⧸ (I : Submodule A A))
  haveI : Module.Finite A Q := inferInstanceAs (Module.Finite A (A ⧸ (I : Submodule A A)))
  have hQ := pd_of_vanishing n Q (HasInjectiveDimensionLT.subsingleton (of A (J A)) (n+1)
    (n+1) le_rfl Q)
  exact HasProjectiveDimensionLT.subsingleton Q (n+1) (n+1) le_rfl M

