import OMAStatements.S_mo_514072

namespace TateFinite
open OMA.S_mo_514072 NumberField IsDedekindDomain Complex Function

private noncomputable def weight {K : Type*} [Field K] [NumberField K]
    (χ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (Ideal.absNorm I : ℂ)^(s-1/2) * (χ I)⁻¹
  map_one' := by simp only [map_one,Nat.cast_one,one_cpow,inv_one,mul_one]
  map_mul' I J := by
    simp only [map_mul,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,mul_inv_rev]
    ring

private lemma product (K : Type*) [Field K] [NumberField K] (S : Finset (Place K))
    (χ : Ideal (𝓞 K) →*₀ ℂ) (hχ : ∀ I ≠ 0, χ I ≠ 0) (s : ℂ) :
    HasProd (fun v : {v : Place K // v ∉ S} => finiteFactor χ s v.1)
      (((discr K).natAbs : ℂ)^(s-1/2) * (χ (differentIdeal ℤ (𝓞 K)))⁻¹ /
        ∏ v ∈ S, finiteFactor χ s v) := by
  classical
  let D := differentIdeal ℤ (𝓞 K)
  have hD : D ≠ 0 := differentIdeal_ne_bot
  let F := weight χ s
  have hI : HasFiniteMulSupport (localDifferent (K := K)) := Ideal.hasFiniteMulSupport hD
  have hfin : HasFiniteMulSupport (finiteFactor χ s) := hI.fun_comp F.map_one
  have hall : HasProd (finiteFactor χ s) (∏' v, finiteFactor χ s v) :=
    (multipliable_of_hasFiniteMulSupport hfin).hasProd
  rw [tprod_eq_finprod hfin] at hall
  have he : (∏ᶠ v : Place K, finiteFactor χ s v) = F D := by
    change (∏ᶠ v : Place K, F (localDifferent v)) = F D
    rw [← F.map_finprod hI]
    exact congrArg F (Ideal.finprod_heightOneSpectrum_factorization hD)
  rw [he] at hall
  have hn (v : Place K) : finiteFactor χ s v ≠ 0 := by
    have hi : localDifferent v ≠ 0 := pow_ne_zero _ v.ne_bot
    have hh : Ideal.absNorm (localDifferent v) ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hi
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hh))) (inv_ne_zero (hχ _ hi))
  let T : Set (Place K) := {v | v ∉ S}
  apply (hasProd_subtype_iff_mulIndicator (s := T) (f := finiteFactor χ s)).mpr
  have ho := hall.congr_cofinite₀ (g := T.mulIndicator (finiteFactor χ s)) (s := S)
    (fun v _ => hn v) (fun v hv => (Set.mulIndicator_of_mem (show v ∈ T from hv) _).symm)
  have hp : (∏ v ∈ S, T.mulIndicator (finiteFactor χ s) v) = 1 :=
    Finset.prod_eq_one (fun v hv => Set.mulIndicator_of_notMem (show v ∉ T from fun h => h hv) _)
  rw [hp] at ho
  have hval : F D = ((discr K).natAbs : ℂ)^(s-1/2) * (χ D)⁻¹ := by
    change (Ideal.absNorm D : ℂ)^(s-1/2) * _ = _
    rw [show Ideal.absNorm D = _ from NumberField.absNorm_differentIdeal K (𝓞 K)]
  simpa only [hval,one_div,div_eq_mul_inv,one_mul] using ho

private lemma rat_local (v : Place ℚ) : localDifferent v = 1 := by
  have hD : differentIdeal ℤ (𝓞 ℚ) = 1 := by
    rw [Ideal.one_eq_top, ← Ideal.absNorm_eq_one_iff,NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ),Rat.numberField_discr]
    rfl
  rw [localDifferent,hD,v.maxPowDividing_eq_pow_multiset_count one_ne_zero]
  simp only [UniqueFactorizationMonoid.normalizedFactors_one,Multiset.count_zero,pow_zero]

private lemma zeta (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) :
    riemannZeta (1-s) = (2 : ℂ)^(1-s) * (Real.pi : ℂ)^(-s) *
      cos (Real.pi*s/2) * Gamma s * riemannZeta s := by
  rw [riemannZeta_one_sub hs hs',sub_eq_add_neg (1:ℂ) s,cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),
    cpow_one]
  have he : ((2:ℂ) * (Real.pi:ℂ))^(-s) = (2:ℂ)^(-s) * (Real.pi:ℂ)^(-s) :=
    mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le _
  rw [he]
  ring

end TateFinite

theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  refine ⟨TateFinite.product,TateFinite.rat_local,?_,TateFinite.zeta⟩
  intro s
  simp [TateFinite.rat_local,hasProd_one]
