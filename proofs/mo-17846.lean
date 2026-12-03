import OMAStatements.S_mo_17846

namespace OMA.TameSplit
open Polynomial IntermediateField
variable {K T : Type*} [Field K] [Field T] [Algebra K T]

private theorem binomial {R U : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field U] [Algebra R U] [IsFractionRing R U] {v : R} (hv : Prime v) {n : ℕ} (hn : 0 < n) :
    Irreducible (X^n-C (algebraMap R U v)) := by
  let p : R[X] := X^n-C v
  have hm : p.Monic := monic_X_pow_sub_C _ hn.ne'
  have hd : p.natDegree = n := natDegree_X_pow_sub_C
  have he : p.IsEisensteinAt (Ideal.span {v}) := by
    constructor
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
      exact hv.not_dvd_one
    · intro i hi
      rw [hd] at hi
      by_cases h : i = 0
      · subst i
        simp [p,coeff_X_pow,hn.ne,Ideal.mem_span_singleton]
      · simp [p,coeff_X_pow,hi.ne,hi.ne',coeff_C,h]
    · have h : ¬ v^2 ∣ v^1 := by rw [pow_dvd_pow_iff hv.ne_zero hv.not_isUnit]; decide
      simpa [p,coeff_X_pow,hn.ne,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using h
  have hp := he.irreducible ((Ideal.span_singleton_prime hv.ne_zero).2 hv) hm.isPrimitive (hd ▸ hn)
  simpa [p] using (hm.irreducible_iff_irreducible_map_fraction_map (K := U)).1 hp

private theorem intersect (U : IntermediateField K T) {n : ℕ} (hn : 0 < n) (π : K) (b : T)
    (hb : b^n = algebraMap K T π) (hirr : Irreducible (X^n-C (algebraMap K U π))) :
    adjoin K {b} ⊓ U = ⊥ := by
  have rootK : aeval b (X^n-C π) = 0 := by simp [hb]
  have hin : IsIntegral K b := ⟨_,monic_X_pow_sub_C _ hn.ne',rootK⟩
  have mU : minpoly U b = X^n-C (algebraMap K U π) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hirr _ (monic_X_pow_sub_C _ hn.ne')
    simp [hb,← IsScalarTower.algebraMap_apply]
  have bound : (minpoly K b).natDegree ≤ n := by
    rw [← natDegree_X_pow_sub_C (r:=π) (n:=n)]
    exact natDegree_le_of_dvd (minpoly.dvd K b rootK) (monic_X_pow_sub_C _ hn.ne').ne_zero
  apply bot_unique
  intro x hx
  obtain ⟨f,hf,he⟩ := (adjoin.powerBasis hin).exists_eq_aeval ⟨x,hx.1⟩
  rw [adjoin.powerBasis_dim] at hf
  have hfx : x = aeval b f := by
    rw [adjoin.powerBasis_gen] at he
    exact (congrArg Subtype.val he).trans (aeval_algebraMap_apply T (AdjoinSimple.gen K b) f).symm
  let y : U := ⟨x,hx.2⟩
  let g := f.map (algebraMap K U) - C y
  have hg : aeval b g = 0 := by simp [g,aeval_map_algebraMap,← hfx,y]
  have z : g = 0 := by
    by_contra nz
    have le := natDegree_le_of_dvd (minpoly.dvd U b hg) nz
    rw [mU,natDegree_X_pow_sub_C] at le
    have lt : g.natDegree < n := lt_of_le_of_lt (natDegree_sub_le _ _) <|
      max_lt (natDegree_map_le.trans_lt (hf.trans_le bound)) (by simpa using hn)
    omega
  have equ : f.map (algebraMap K U) = C y := sub_eq_zero.mp z
  have equ0 := congrArg (fun p : U[X] => p.coeff 0) equ
  simp only [coeff_map,coeff_C_zero] at equ0
  exact IntermediateField.mem_bot.mpr ⟨f.coeff 0,congrArg Subtype.val equ0⟩

private theorem split [IsGalois K T] (U L : IntermediateField K T) [IsGalois K U]
    (gen : U ⊔ L = ⊤) (disj : L ⊓ U = ⊥) :
    ∃ s : (U ≃ₐ[K] U) →* (T ≃ₐ[K] T), Continuous s ∧
      (∀ σ, (s σ).restrictNormal U = σ) ∧ ∀ σ x, x ∈ L → s σ x = x := by
  let H := L.fixingSubgroup
  let r := AlgEquiv.restrictNormalHom (F:=K) (K₁:=T) U
  let f := r.comp H.subtype
  have hc : Continuous f := (InfiniteGalois.restrictNormalHom_continuous U).comp continuous_subtype_val
  let : CompactSpace H := isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed L).isCompact
  have inj : Function.Injective f := (injective_iff_map_eq_one f).2 (by
    intro σ hσ
    apply Subtype.ext
    change σ.1 = 1
    rw [← Subgroup.mem_bot,← IntermediateField.fixingSubgroup_top,← gen,fixingSubgroup_sup]
    refine ⟨?_,σ.2⟩
    rw [← U.restrictNormalHom_ker]
    exact hσ)
  have rangeeq : f.range = H.map r := by ext σ; simp [f,Subgroup.mem_map,MonoidHom.mem_range]
  let M : ClosedSubgroup (U ≃ₐ[K] U) := ⟨f.range,(isCompact_range hc).isClosed⟩
  have fix : fixedField M.toSubgroup = ⊥ := by
    apply U.lift_injective
    rw [lift_bot]
    change lift (fixedField f.range) = ⊥
    rw [rangeeq,← InfiniteGalois.restrict_fixedField,InfiniteGalois.fixedField_fixingSubgroup]
    exact disj
  have sur : Function.Surjective f := MonoidHom.range_eq_top.mp (by
    change M.toSubgroup = ⊤
    rw [← InfiniteGalois.fixingSubgroup_fixedField M,fix,fixingSubgroup_bot])
  let e := MulEquiv.ofBijective f ⟨inj,sur⟩
  let home := e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  refine ⟨H.subtype.comp e.symm.toMonoidHom,continuous_subtype_val.comp home.symm.continuous,
    fun σ => e.apply_symm_apply σ,?_⟩
  intro σ x hx
  exact (L.mem_fixingSubgroup_iff _).mp (e.symm σ).2 x hx

end OMA.TameSplit

open IntermediateField OMA.TameSplit in
theorem OMA.solution : type_of% @OMA.S_mo_17846.main := by
  intro K T _ _ _ _ U _ R _ _ _ _ _ π v hv hvπ d b hd _ root nest gen
  let A (n : ℕ) := adjoin K {b n}
  have mon : Monotone A := monotone_nat_of_le_succ fun n => by
    apply adjoin_simple_le_iff.mpr
    obtain ⟨q,hq⟩ := nest n
    rw [← hq]
    exact pow_mem (mem_adjoin_simple_self K (b (n+1))) q
  have sep : (⨆ n, A n) ⊓ U = ⊥ := by
    apply bot_unique
    intro x hx
    have h : x ∈ (↑(⨆ n, A n) : Set T) := hx.1
    rw [coe_iSup_of_directed mon.directed_le] at h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    have irr := binomial (U:=U) hv (hd n).1
    rw [hvπ] at irr
    have de := intersect U (hd n).1 π (b n) (root n) irr
    exact de ▸ (show x ∈ A n ⊓ U from ⟨hn,hx.2⟩)
  obtain ⟨s,hs,hres,hfix⟩ := split U (⨆ n,A n) gen sep
  exact ⟨s,hs,hres,fun σ n => hfix σ _ (le_iSup A n (mem_adjoin_simple_self K _))⟩

