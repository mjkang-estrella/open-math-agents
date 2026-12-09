import OMAStatements.S_mo_104373
import Mathlib

-- Problem: Extensions of completely positive mappings
-- Credit: @mjkang-estrella

namespace OMA.S_mo_104373

open Set Filter Function
open scoped Topology ENNReal ComplexConjugate BoundedContinuousFunction ZeroAtInfty

theorem perfectStonean :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : ExtremallyDisconnected K) (_ : Nonempty K), ∀ k : K, ¬ IsOpen ({k} : Set K) := by
  classical
  let D := WithDiscreteTopology unitInterval
  let f : D → unitInterval := WithTopology.ofTopology
  have hf : Continuous f := continuous_of_discreteTopology
  let q := stoneCechExtend hf
  have hq : Continuous q := continuous_stoneCechExtend hf
  have hsur : Surjective q := by
    intro t
    refine ⟨stoneCechUnit (WithTopology.toTopology ⊥ t), ?_⟩
    exact congr_fun (stoneCechExtend_extends hf) (WithTopology.toTopology ⊥ t)
  obtain ⟨K, hcompact, honto, hmin⟩ := exists_compact_surjective_zorn_subset hq hsur
  let _ : CompactSpace K := hcompact
  let ρ : K → unitInterval := K.domRestrict q
  have hρ : Continuous ρ := hq.comp continuous_subtype_val
  have hρsur : Surjective ρ := by
    intro t
    have ht : t ∈ q '' K := honto.symm ▸ mem_univ t
    obtain ⟨k, hk, rfl⟩ := ht
    exact ⟨⟨k, hk⟩, rfl⟩
  have fiber (V : Set K) (hV : IsOpen V) (hne : V.Nonempty) :
      ∃ t : unitInterval, ∀ k : K, ρ k = t → k ∈ V := by
    have hp : Vᶜ ≠ univ := by simpa using hne.ne_empty
    obtain ⟨t, ht⟩ := ((Set.ne_univ_iff_exists_notMem _).mp) (hmin Vᶜ hp hV.isClosed_compl)
    exact ⟨t, fun k hk => not_not.mp fun h => ht ⟨k, h, hk⟩⟩
  obtain ⟨r, hr, hqr⟩ := StoneCech.projective hq hρ hρsur
  have hrid (k : K) : r k.1 = k := by
    by_contra hne
    obtain ⟨U, W, hU, hW, hkU, hrW, hd⟩ := t2_separation (Ne.symm hne)
    let V := U ∩ (r ∘ Subtype.val) ⁻¹' W
    have hV : IsOpen V := hU.inter ((hr.comp continuous_subtype_val).isOpen_preimage _ hW)
    obtain ⟨t, ht⟩ := fiber V hV ⟨k, hkU, hrW⟩
    obtain ⟨k', hk'⟩ := hρsur t
    have h₁ : k' ∈ V := ht k' hk'
    have h₂ : r k'.1 ∈ V := ht (r k'.1) ((congr_fun hqr k'.1).trans hk')
    exact Set.disjoint_left.mp hd h₂.1 h₁.2
  have hproj : CompactT2.Projective K := by
    intro Y Z _ _ _ _ _ _ f' g hf' hg hgsur
    obtain ⟨l, hl, hgl⟩ := StoneCech.projective (hf'.comp hr) hg hgsur
    refine ⟨l ∘ Subtype.val, hl.comp continuous_subtype_val, funext fun k => ?_⟩
    exact (congr_fun hgl k.1).trans (congr_arg f' (hrid k))
  refine ⟨K, inferInstance, hcompact, inferInstance, hproj.extremallyDisconnected,
    ⟨(hρsur 0).choose⟩, ?_⟩
  intro k hk
  obtain ⟨t, ht⟩ := fiber {k} hk (singleton_nonempty k)
  obtain ⟨j, hj⟩ := hρsur t
  have hkt : ρ k = t := (mem_singleton_iff.mp (ht j hj)) ▸ hj
  have hset : (ρ '' ({k} : Set K)ᶜ)ᶜ = {t} := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hρsur a
      have hik : i = k := by
        by_contra h
        exact ha ⟨i, h, hi⟩
      exact (hi.symm.trans (hik ▸ hkt))
    · rintro rfl ⟨i, hi, hit⟩
      exact hi (ht i hit)
  have htopen : IsOpen ({t} : Set unitInterval) :=
    hset ▸ ((hk.isClosed_compl.isCompact.image hρ).isClosed.isOpen_compl)
  have hall := (show IsClopen ({t} : Set unitInterval) from
    ⟨isClosed_singleton, htopen⟩).eq_univ (singleton_nonempty t)
  have hz : (0 : unitInterval) = t := by simpa [← hall] using (mem_univ (0 : unitInterval))
  have ho : (1 : unitInterval) = t := by simpa [← hall] using (mem_univ (1 : unitInterval))
  exact zero_ne_one (hz.trans ho.symm)

noncomputable abbrev Hilb (K : Type) := lp (fun _ : K => ℂ) 2

noncomputable abbrev Bdd (K : Type) := WithDiscreteTopology K →ᵇ ℂ

noncomputable def diagVec {K : Type} (f : Bdd K) (v : Hilb (WithDiscreteTopology K)) :
    Hilb (WithDiscreteTopology K) :=
  ⟨fun i => f i * v i, (lp.memℓp ((‖f‖ : ℂ) • v)).mono' fun i => by
    simpa only [norm_mul, lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]
      using mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm f i)
        (norm_nonneg (v i))⟩

@[simp] theorem diagVec_apply {K : Type} (f : Bdd K) (v : Hilb (WithDiscreteTopology K))
    (i : WithDiscreteTopology K) : diagVec f v i = f i * v i := rfl

theorem norm_diagVec_le {K : Type} (f : Bdd K) (v : Hilb (WithDiscreteTopology K)) :
    ‖diagVec f v‖ ≤ ‖f‖ * ‖v‖ := by
  calc
    ‖diagVec f v‖ ≤ ‖(‖f‖ : ℂ) • v‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      simpa only [diagVec_apply, norm_mul, lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]
        using mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm f i)
          (norm_nonneg (v i))
    _ = ‖f‖ * ‖v‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]

noncomputable def diagOp {K : Type} (f : Bdd K) : Op (Hilb (WithDiscreteTopology K)) :=
  LinearMap.mkContinuous
    { toFun := diagVec f
      map_add' := fun v w => lp.ext <| funext fun i => by
        simp [mul_add]
      map_smul' := fun c v => lp.ext <| funext fun i => by
        simp [lp.coeFn_smul, smul_eq_mul, mul_left_comm] }
    ‖f‖ (norm_diagVec_le f)

@[simp] theorem diagOp_apply {K : Type} (f : Bdd K) (v : Hilb (WithDiscreteTopology K))
    (i : WithDiscreteTopology K) : diagOp f v i = f i * v i := rfl

noncomputable def diag {K : Type} : Bdd K →⋆ₐ[ℂ] Op (Hilb (WithDiscreteTopology K)) where
  toFun := diagOp
  map_one' := by
    ext1 v
    exact lp.ext <| funext fun i => by simp
  map_mul' f g := by
    ext1 v
    exact lp.ext <| funext fun i => by simp [mul_assoc]
  map_zero' := by
    ext1 v
    exact lp.ext <| funext fun i => by simp
  map_add' f g := by
    ext1 v
    exact lp.ext <| funext fun i => by simp [add_mul]
  commutes' c := by
    ext1 v
    exact lp.ext <| funext fun i => by simp [Algebra.algebraMap_eq_smul_one, lp.coeFn_smul, smul_eq_mul]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext i
    simp [mul_comm, mul_left_comm]

@[simp] theorem diag_apply {K : Type} (f : Bdd K) (v : Hilb (WithDiscreteTopology K))
    (i : WithDiscreteTopology K) : diag f v i = f i * v i := rfl

@[simp] theorem norm_diag {K : Type} (f : Bdd K) : ‖diag f‖ = ‖f‖ := by
  classical
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (norm_diagVec_le f)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro i
    let e := lp.single (E := fun _ : WithDiscreteTopology K => ℂ) 2 i 1
    calc
      ‖f i‖ = ‖diag f e i‖ := by simp [e]
      _ ≤ ‖diag f e‖ := lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖diag f‖ * ‖e‖ := (diag f).le_opNorm e
      _ = ‖diag f‖ := by simp [e]

theorem isometry_diag (K : Type) : Isometry (diag : Bdd K → Op (Hilb (WithDiscreteTopology K))) :=
  Isometry.of_dist_eq fun f g => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_diag]

theorem diag_selfAdjoint {K : Type} (f : Bdd K) :
    IsSelfAdjoint (diag f) ↔ ∀ i, (f i).im = 0 := by
  rw [IsSelfAdjoint, ← map_star, (isometry_diag K).injective.eq_iff]
  constructor
  · intro h i
    have hi := congrArg Complex.im (DFunLike.congr_fun h i)
    change -(f i).im = (f i).im at hi
    linarith
  · intro h
    ext i
    apply Complex.ext <;> simp [h i]

theorem diag_positive {K : Type} (f : Bdd K) :
    (diag f).IsPositive ↔ ∀ i, (f i).im = 0 ∧ 0 ≤ (f i).re := by
  classical
  rw [ContinuousLinearMap.isPositive_def', diag_selfAdjoint]
  constructor
  · intro ⟨hs, hp⟩ i
    refine ⟨hs i, ?_⟩
    let e := lp.single (E := fun _ : WithDiscreteTopology K => ℂ) 2 i 1
    have h := hp e
    change 0 ≤ (inner ℂ (diag f e) e).re at h
    simpa [e, lp.inner_single_right, RCLike.inner_apply] using h
  · intro h
    refine ⟨fun i => (h i).1, fun v => ?_⟩
    change 0 ≤ (inner ℂ (diag f v) v).re
    change 0 ≤ Complex.reCLM (inner ℂ (diag f v) v)
    rw [lp.inner_eq_tsum, Complex.reCLM.map_tsum (lp.summable_inner _ _)]
    apply tsum_nonneg
    intro i
    have hreal : ((f i).re : ℂ) = f i := by
      apply Complex.ext <;> simp [(h i).1]
    simp only [Complex.reCLM_apply, diag_apply]
    rw [← hreal]
    change 0 ≤ (inner ℂ (((f i).re : ℂ) • v i) (v i)).re
    rw [inner_smul_left]
    change 0 ≤ ((star (((f i).re : ℂ))) * inner ℂ (v i) (v i)).re
    have hstar : star (((f i).re : ℂ)) = (f i).re := by
      apply Complex.ext <;> simp
    rw [hstar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (h i).2 (inner_self_nonneg (𝕜 := ℂ) (x := v i))

theorem diag_le {K : Type} {f g : Bdd K}
    (hf : ∀ i, (f i).im = 0) (hg : ∀ i, (g i).im = 0) :
    diag f ≤ diag g ↔ ∀ i, (f i).re ≤ (g i).re := by
  rw [ContinuousLinearMap.le_def, ← map_sub, diag_positive]
  simp [hf, hg, sub_nonneg]


section FunctionAlgebras

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

noncomputable def onDiscrete : C(K, ℂ) →⋆ₐ[ℂ] Bdd K where
  toFun a := (BoundedContinuousFunction.mkOfCompact a).compContinuous
    ⟨WithTopology.ofTopology, continuous_of_discreteTopology⟩
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  commutes' _ := by ext; rfl
  map_star' _ := by ext; rfl

@[simp] theorem onDiscrete_apply (a : C(K, ℂ)) (k : WithDiscreteTopology K) :
    onDiscrete a k = a k.ofTopology := rfl

@[simp] theorem norm_onDiscrete (a : C(K, ℂ)) : ‖onDiscrete a‖ = ‖a‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
      fun k => ContinuousMap.norm_coe_le_norm a k.ofTopology
  · exact (ContinuousMap.norm_le a (norm_nonneg _)).2 fun k =>
      BoundedContinuousFunction.norm_coe_le_norm (onDiscrete a) (WithTopology.toTopology ⊥ k)

noncomputable def diagC : C(K, ℂ) →⋆ₐ[ℂ] Op (Hilb (WithDiscreteTopology K)) :=
  diag.comp onDiscrete

noncomputable def algebraA (K : Type) [TopologicalSpace K] [CompactSpace K] :
    StarSubalgebra ℂ (Op (Hilb (WithDiscreteTopology K))) :=
  (diagC (K := K)).range

@[simp] theorem norm_diagC (a : C(K, ℂ)) : ‖diagC a‖ = ‖a‖ := by
  change ‖diag (onDiscrete a)‖ = _
  simp

theorem closed_algebraA : IsClosed (algebraA K : Set (Op (Hilb (WithDiscreteTopology K)))) := by
  have hi : Isometry (diagC (K := K)) := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_diagC]
  exact hi.isClosedEmbedding.isClosed_range

abbrev CZero (K : Type) := C₀(WithDiscreteTopology K, ℂ)

theorem cZero_eventually (c : CZero K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cofinite, ‖c k‖ < ε := by
  have ht : Tendsto c cofinite (𝓝 0) := by
    simpa [cocompact_eq_cofinite] using (zero_at_infty c)
  simpa [dist_zero_right] using (Metric.tendsto_nhds.mp ht ε hε)

noncomputable def mulCZero (f : Bdd K) (c : CZero K) : CZero K where
  toFun k := f k * c k
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hpos : 0 < ‖f‖ + 1 := by positivity
    filter_upwards [cZero_eventually c (div_pos hε hpos)] with k hk
    rw [dist_zero_right, norm_mul]
    have hfk := BoundedContinuousFunction.norm_coe_le_norm f k
    calc
      ‖f k‖ * ‖c k‖ ≤ (‖f‖ + 1) * ‖c k‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) := mul_lt_mul_of_pos_left hk hpos
      _ = ε := by field_simp

noncomputable def pairSum : C(K, ℂ) × CZero K →ₗ[ℂ] Bdd K where
  toFun p := onDiscrete p.1 + p.2.toBCF
  map_add' := by
    intro p q
    ext k
    change (p.1 k.ofTopology + q.1 k.ofTopology) + (p.2 k + q.2 k) =
      (p.1 k.ofTopology + p.2 k) + (q.1 k.ofTopology + q.2 k)
    abel
  map_smul' := by
    intro a p
    ext k
    change a * p.1 k.ofTopology + a * p.2 k = a * (p.1 k.ofTopology + p.2 k)
    exact (mul_add _ _ _).symm

@[simp] theorem pairSum_apply (a : C(K, ℂ)) (c : CZero K) (k : WithDiscreteTopology K) :
    pairSum (a, c) k = a k.ofTopology + c k := rfl

noncomputable def pairProd (p q : C(K, ℂ) × CZero K) : C(K, ℂ) × CZero K :=
  (p.1 * q.1, mulCZero (onDiscrete p.1) q.2 +
    mulCZero (onDiscrete q.1) p.2 + p.2 * q.2)

theorem pairSum_prod (p q : C(K, ℂ) × CZero K) :
    pairSum (pairProd p q) = pairSum p * pairSum q := by
  obtain ⟨a,c⟩ := p
  obtain ⟨b,d⟩ := q
  ext k
  change a k.ofTopology * b k.ofTopology +
    (a k.ofTopology * d k + b k.ofTopology * c k + c k * d k) =
    (a k.ofTopology + c k) * (b k.ofTopology + d k)
  ring

theorem pairSum_star (p : C(K, ℂ) × CZero K) :
    pairSum (star p.1, star p.2) = star (pairSum p) := by
  ext k
  exact (star_add _ _).symm

theorem pairSum_left (a : C(K, ℂ)) : pairSum (a, 0) = onDiscrete a := by
  ext k
  exact add_zero _

theorem pairSum_right (c : CZero K) : pairSum (0, c) = c.toBCF := by
  ext k
  exact zero_add _

noncomputable def pairOp : C(K, ℂ) × CZero K →ₗ[ℂ] Op (Hilb (WithDiscreteTopology K)) :=
  diag.toAlgHom.toLinearMap.comp pairSum

@[simp] theorem pairOp_apply (p : C(K, ℂ) × CZero K) : pairOp p = diag (pairSum p) := rfl

noncomputable def algebraB (K : Type) [TopologicalSpace K] [CompactSpace K] :
    StarSubalgebra ℂ (Op (Hilb (WithDiscreteTopology K))) where
  carrier := range (pairOp (K := K))
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨p + q, map_add _ _ _⟩
  one_mem' := ⟨(1, 0), by simp [pairSum_left]⟩
  mul_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨pairProd p q, by simp [pairSum_prod]⟩
  algebraMap_mem' a := ⟨(algebraMap ℂ C(K, ℂ) a, 0), by
    rw [pairOp_apply, pairSum_left]
    exact (diagC (K := K)).toAlgHom.commutes a⟩
  star_mem' := by
    rintro _ ⟨p,rfl⟩
    exact ⟨(star p.1, star p.2), by simp [pairSum_star, map_star]⟩

theorem algebraAB : algebraA K ≤ algebraB K := by
  rintro _ ⟨a,rfl⟩
  exact ⟨(a, 0), by simp [diagC, pairSum_left]⟩

theorem comm_algebraA (a b : algebraA K) : Commute a b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  apply Subtype.ext
  change diagC f * diagC g = diagC g * diagC f
  rw [← map_mul, ← map_mul, mul_comm f g]

variable [T2Space K]

theorem dense_compl_countable (hk : ∀ k : K, ¬ IsOpen ({k} : Set K))
    {E : Set K} (hc : E.Countable) : Dense Eᶜ := by
  have heq : Eᶜ = ⋂ e ∈ E, ({e} : Set K)ᶜ := by ext k; simp; aesop
  rw [heq]
  refine dense_biInter_of_isOpen (fun _ _ => isClosed_singleton.isOpen_compl) hc fun e _ => ?_
  rw [dense_iff_closure_eq, closure_compl]
  have h : interior ({e} : Set K) = ∅ := by
    by_contra hn
    obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr hn
    have hset : interior ({e} : Set K) = {e} :=
      interior_subset.antisymm (singleton_subset_iff.mpr (mem_singleton_iff.mp (interior_subset hi) ▸ hi))
    exact hk e (hset ▸ isOpen_interior)
  simp [h]

theorem cofinite_small_dense (hk : ∀ k : K, ¬ IsOpen ({k} : Set K))
    (c : CZero K) {ε : ℝ} (hε : 0 < ε) :
    Dense {k : K | ‖c (WithTopology.toTopology ⊥ k)‖ < ε} := by
  have hfin : {i : WithDiscreteTopology K | ¬ ‖c i‖ < ε}.Finite :=
    mem_cofinite.mp (cZero_eventually c hε)
  have hf : {k : K | ¬ ‖c (WithTopology.toTopology ⊥ k)‖ < ε}.Finite := by
    apply (hfin.image WithTopology.ofTopology).subset
    intro k hk
    exact ⟨WithTopology.toTopology ⊥ k, hk, rfl⟩
  exact (dense_compl_countable hk hf.countable).mono fun i hi => not_not.mp hi

theorem norm_left_le_pairSum (hk : ∀ k : K, ¬ IsOpen ({k} : Set K))
    (a : C(K, ℂ)) (c : CZero K) : ‖a‖ ≤ ‖pairSum (a, c)‖ := by
  apply (ContinuousMap.norm_le a (norm_nonneg _)).2
  intro k
  apply le_of_forall_pos_le_add
  intro ε hε
  have hclosed : IsClosed {j : K | ‖a j‖ ≤ ‖pairSum (a, c)‖ + ε} :=
    isClosed_le a.continuous.norm continuous_const
  have hd := cofinite_small_dense hk c hε
  have hsub : {j : K | ‖c (WithTopology.toTopology ⊥ j)‖ < ε} ⊆
      {j : K | ‖a j‖ ≤ ‖pairSum (a, c)‖ + ε} := by
    intro j hj
    let i : WithDiscreteTopology K := WithTopology.toTopology ⊥ j
    change ‖c i‖ < ε at hj
    change ‖a j‖ ≤ ‖pairSum (a, c)‖ + ε
    have he : a j = pairSum (a, c) i - c i := by simp [i]
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add
      (BoundedContinuousFunction.norm_coe_le_norm _ _) hj.le)
  exact closure_minimal hsub hclosed (hd k)

theorem norm_pair_le (hk : ∀ k : K, ¬ IsOpen ({k} : Set K)) (p : C(K, ℂ) × CZero K) :
    ‖p‖ ≤ 2 * ‖pairOp p‖ := by
  obtain ⟨a,c⟩ := p
  rw [pairOp_apply, norm_diag, Prod.norm_def, max_le_iff]
  have ha := norm_left_le_pairSum hk a c
  have hc : ‖c‖ ≤ ‖pairSum (a, c)‖ + ‖a‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := c), ← norm_onDiscrete a]
    have h : c.toBCF = pairSum (a, c) - onDiscrete a := by
      ext i
      exact (add_sub_cancel_left _ _).symm
    rw [h]
    exact norm_sub_le _ _
  constructor <;> linarith [norm_nonneg (pairSum (a, c))]

theorem pairOp_antilipschitz (hk : ∀ k : K, ¬ IsOpen ({k} : Set K)) :
    AntilipschitzWith 2 (pairOp (K := K)) := by
  apply antilipschitzWith_iff_le_mul_dist.mpr
  intro p q
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_pair_le hk (p - q)

theorem closed_algebraB (hk : ∀ k : K, ¬ IsOpen ({k} : Set K)) :
    IsClosed (algebraB K : Set (Op (Hilb (WithDiscreteTopology K)))) := by
  have h : LipschitzWith 2 (pairOp (K := K)) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    obtain ⟨a,c⟩ := p - q
    rw [pairOp_apply, norm_diag, Prod.norm_def]
    change ‖onDiscrete a + c.toBCF‖ ≤ 2 * max ‖a‖ ‖c‖
    calc
      _ ≤ ‖onDiscrete a‖ + ‖c.toBCF‖ := norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_onDiscrete, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        linarith [le_max_left ‖a‖ ‖c‖, le_max_right ‖a‖ ‖c‖]
  exact (pairOp_antilipschitz hk).isClosed_range h.uniformContinuous

noncomputable def components (b : algebraB K) : C(K, ℂ) × CZero K :=
  (show (b : Op (Hilb (WithDiscreteTopology K))) ∈ range (pairOp (K := K)) from b.2).choose

theorem components_eq (b : algebraB K) : pairOp (components b) = ↑b :=
  (show (b : Op (Hilb (WithDiscreteTopology K))) ∈ range (pairOp (K := K)) from b.2).choose_spec

theorem components_unique (hk : ∀ k : K, ¬ IsOpen ({k} : Set K))
    (b : algebraB K) (p : C(K, ℂ) × CZero K) (h : pairOp p = ↑b) : components b = p :=
  (pairOp_antilipschitz hk).injective ((components_eq b).trans h.symm)

noncomputable def retract (hk : ∀ k : K, ¬ IsOpen ({k} : Set K)) :
    algebraB K →⋆ₐ[ℂ] algebraA K where
  toFun b := diagC.rangeRestrict (components b).1
  map_one' := by
    rw [components_unique hk _ (1, 0) (by simp [pairSum_left])]
    exact map_one _
  map_zero' := by
    rw [components_unique hk _ 0 (map_zero _)]
    exact map_zero _
  map_add' b d := by
    rw [components_unique hk _ (components b + components d) (by simp [-pairOp_apply, map_add, components_eq])]
    exact map_add _ _ _
  map_mul' b d := by
    rw [components_unique hk _ (pairProd (components b) (components d)) (by
      rw [pairOp_apply, pairSum_prod, map_mul, ← pairOp_apply, ← pairOp_apply, components_eq, components_eq]
      rfl)]
    exact map_mul _ _ _
  map_star' b := by
    rw [components_unique hk _ (star (components b).1, star (components b).2) (by
      rw [pairOp_apply, pairSum_star, map_star, ← pairOp_apply, components_eq]
      rfl)]
    exact map_star _ _
  commutes' a := by
    rw [components_unique hk _ (algebraMap ℂ C(K, ℂ) a, 0) (by
      rw [pairOp_apply, pairSum_left]
      exact (diagC (K := K)).toAlgHom.commutes a)]
    exact (diagC (K := K)).rangeRestrict.toAlgHom.commutes _

theorem retract_pair (hk : ∀ k : K, ¬ IsOpen ({k} : Set K)) (b : algebraB K)
    (p : C(K, ℂ) × CZero K) (h : pairOp p = ↑b) :
    retract hk b = diagC.rangeRestrict p.1 := by
  change diagC.rangeRestrict (components b).1 = _
  rw [components_unique hk b p h]

theorem retract_inclusion (hk : ∀ k : K, ¬ IsOpen ({k} : Set K)) (a : algebraA K) :
    retract hk (StarSubalgebra.inclusion algebraAB a) = a := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨f, rfl⟩ := ha
  exact retract_pair hk _ (f, 0) (by simp [pairSum_left, diagC])

end FunctionAlgebras


section Completeness

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [ExtremallyDisconnected K]

noncomputable def equivA (K : Type) [TopologicalSpace K] [CompactSpace K] :
    C(K, ℂ) ≃⋆ₐ[ℂ] algebraA K :=
  StarAlgEquiv.ofInjective diagC (by
    intro a b hab
    exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← norm_diagC, map_sub, hab, sub_self, norm_zero])))

theorem aw_algebraA (S : Set (algebraA K)) :
    ∃ p : algebraA K, IsStarProjection p ∧
      ∀ a : algebraA K, (∀ b ∈ S, b * a = 0) ↔ p * a = a := by
  classical
  let e := equivA K
  let V : Set K := ⋃ b : S, {k | e.symm b.1 k ≠ 0}
  have hV : IsOpen V := isOpen_iUnion fun b =>
    isClosed_eq (e.symm b.1).continuous continuous_const |>.isOpen_compl
  let W := closure V
  have hW : IsClopen W := ⟨isClosed_closure, ExtremallyDisconnected.open_closure V hV⟩
  let p : C(K, ℂ) := ⟨Wᶜ.indicator (fun _ => 1), hW.compl.continuous_indicator continuous_const⟩
  have hp : IsStarProjection p := by
    rw [isStarProjection_iff']
    constructor <;> ext k <;> by_cases hk : k ∈ W <;> simp [p, hk]
  refine ⟨e p, hp.map e, fun a => ?_⟩
  let f := e.symm a
  have hpa : e p * a = a ↔ p * f = f := by
    rw [← e.symm.injective.eq_iff, map_mul]
    change e.symm (e p) * f = f ↔ p * f = f
    rw [e.symm_apply_apply]
  rw [hpa]
  have hchar : p * f = f ↔ ∀ k ∈ W, f k = 0 := by
    constructor
    · intro h k hk
      have h' := DFunLike.congr_fun h k
      simpa [p, hk] using h'.symm
    · intro h
      ext k
      by_cases hk : k ∈ W
      · simp [p, hk, h k hk]
      · simp [p, hk]
  rw [hchar]
  constructor
  · intro h
    have hf : IsClosed {k | f k = 0} := isClosed_eq f.continuous continuous_const
    apply closure_minimal _ hf
    intro k hk
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hk
    apply (mul_eq_zero.mp (show e.symm b.1 k * f k = 0 from ?_)).resolve_left hb
    exact DFunLike.congr_fun (by simpa only [map_mul, map_zero] using congrArg e.symm (h b.1 b.2)) k
  · intro h b hb
    apply e.symm.injective
    rw [map_mul, map_zero]
    ext k
    change e.symm b k * f k = 0
    by_cases hk : e.symm b k = 0
    · rw [hk, zero_mul]
    · have hmem : k ∈ V := mem_iUnion.mpr ⟨⟨b,hb⟩, hk⟩
      rw [h k (subset_closure hmem), mul_zero]

theorem continuous_lub {J : Type} [Nonempty J] (f : J → C(K, ℝ))
    (h : C(K, ℝ)) (hh : ∀ j k, f j k ≤ h k) :
    ∃ g : C(K, ℝ), (∀ j k, f j k ≤ g k) ∧
      ∀ a : C(K, ℝ), (∀ j k, f j k ≤ a k) → ∀ k, g k ≤ a k := by
  let C : ℝ → Set K := fun r => closure (⋃ j, {k | r < f j k})
  have hC (r : ℝ) : IsClopen (C r) :=
    ⟨isClosed_closure, ExtremallyDisconnected.open_closure _ <|
      isOpen_iUnion fun j => isOpen_lt continuous_const (f j).continuous⟩
  have hanti : Antitone C := fun _ _ hrs => closure_mono <|
    iUnion_mono fun _ _ hk => hrs.trans_lt hk
  let T : K → Set ℝ := fun k => {r | k ∈ C r}
  let g : K → ℝ := fun k => sSup (T k)
  have hne (k : K) : (T k).Nonempty := by
    let j : J := Classical.choice inferInstance
    exact ⟨f j k - 1, subset_closure (mem_iUnion.mpr ⟨j, by
      change f j k - 1 < f j k
      linarith⟩)⟩
  have upper (a : C(K, ℝ)) (ha : ∀ j k, f j k ≤ a k) (k : K) :
      ∀ r ∈ T k, r ≤ a k := by
    intro r hr
    apply closure_minimal _ (isClosed_le continuous_const a.continuous) hr
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (le_of_lt hj).trans (ha j x)
  have hb (k : K) : BddAbove (T k) := ⟨h k, upper h hh k⟩
  have high (r : ℝ) : {k | r < g k} = ⋃ s > r, C s := by
    ext k
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hk
      obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup (hne k) hk
      exact ⟨s, hrs, hs⟩
    · rintro ⟨s, hrs, hs⟩
      exact hrs.trans_le (le_csSup (hb k) hs)
  have low (r : ℝ) : {k | g k < r} = ⋃ s < r, (C s)ᶜ := by
    ext k
    simp only [mem_setOf_eq, mem_iUnion, mem_compl_iff]
    constructor
    · intro hk
      obtain ⟨s, hs, hsr⟩ := exists_between hk
      exact ⟨s, hsr, fun hsk => hs.not_ge (le_csSup (hb k) hsk)⟩
    · rintro ⟨s, hsr, hs⟩
      refine (csSup_le (hne k) fun t ht => ?_).trans_lt hsr
      exact le_of_not_ge fun hst => hs (hanti hst ht)
  have hg : Continuous g := by
    refine OrderTopology.continuous_iff.mpr fun r => ⟨?_, ?_⟩
    · change IsOpen {k | r < g k}
      rw [high]
      exact isOpen_iUnion fun s => isOpen_iUnion fun _ => (hC s).isOpen
    · change IsOpen {k | g k < r}
      rw [low]
      exact isOpen_iUnion fun s => isOpen_iUnion fun _ => (hC s).isClosed.isOpen_compl
  refine ⟨⟨g,hg⟩, fun j k => ?_, fun a ha k => csSup_le (hne k) (upper a ha k)⟩
  change f j k ≤ g k
  by_contra! hk
  obtain ⟨r, hgr, hrf⟩ := exists_between hk
  exact hgr.not_ge (le_csSup (hb k) (subset_closure (mem_iUnion.mpr ⟨j, hrf⟩)))

theorem diagC_selfAdjoint (f : C(K, ℂ)) :
    IsSelfAdjoint (diagC f) ↔ ∀ k, (f k).im = 0 := by
  change IsSelfAdjoint (diag (onDiscrete f)) ↔ _
  rw [diag_selfAdjoint]
  exact ⟨fun h k => h (WithTopology.toTopology ⊥ k), fun h k => h k.ofTopology⟩

theorem diagC_le {f g : C(K, ℂ)} (hf : IsSelfAdjoint (diagC f))
    (hg : IsSelfAdjoint (diagC g)) : diagC f ≤ diagC g ↔ ∀ k, (f k).re ≤ (g k).re := by
  change diag (onDiscrete f) ≤ diag (onDiscrete g) ↔ _
  rw [diag_le (f := onDiscrete f) (g := onDiscrete g)
    (fun i => (diagC_selfAdjoint f).mp hf i.ofTopology)
    (fun i => (diagC_selfAdjoint g).mp hg i.ofTopology)]
  exact ⟨fun h k => h (WithTopology.toTopology ⊥ k), fun h k => h k.ofTopology⟩

theorem complete_algebraA (S : Set (Op (Hilb (WithDiscreteTopology K))))
    (hne : S.Nonempty) (hSA : S ⊆ (algebraA K : Set (Op (Hilb (WithDiscreteTopology K)))))
    (hsa : ∀ a ∈ S, IsSelfAdjoint a)
    (hb : ∃ z ∈ algebraA K, IsSelfAdjoint z ∧ ∀ a ∈ S, a ≤ z) :
    ∃ y ∈ algebraA K, IsSelfAdjoint y ∧ (∀ a ∈ S, a ≤ y) ∧
      ∀ z ∈ algebraA K, IsSelfAdjoint z → (∀ a ∈ S, a ≤ z) → y ≤ z := by
  classical
  let e := equivA K
  let f : S → C(K, ℂ) := fun a => e.symm ⟨a, hSA a.2⟩
  have hf (a : S) : diagC (f a) = a.1 :=
    congrArg Subtype.val (e.apply_symm_apply ⟨a.1, hSA a.2⟩)
  have hs (a : S) : IsSelfAdjoint (diagC (f a)) := hf a ▸ hsa a.1 a.2
  let fR (a : S) : C(K, ℝ) := ⟨fun k => (f a k).re, Complex.continuous_re.comp (f a).continuous⟩
  obtain ⟨z, hz, hzs, hzu⟩ := hb
  obtain ⟨w, rfl⟩ := hz
  let _ : Nonempty S := hne.to_subtype
  obtain ⟨g, hgu, hgl⟩ := continuous_lub fR
    ⟨fun k => (w k).re, Complex.continuous_re.comp w.continuous⟩
    (fun a => (diagC_le (hs a) hzs).mp (by rw [hf]; exact hzu a.1 a.2))
  let y : C(K, ℂ) := ⟨fun k => (g k : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hy : IsSelfAdjoint (diagC y) := (diagC_selfAdjoint y).mpr fun _ => Complex.ofReal_im _
  refine ⟨diagC y, ⟨y, rfl⟩, hy, fun a ha => ?_, fun z hz hzs hzu => ?_⟩
  · have he := hf ⟨a,ha⟩
    change diagC (f ⟨a,ha⟩) = a at he
    rw [← he]
    exact (diagC_le (hs ⟨a,ha⟩) hy).mpr (hgu ⟨a,ha⟩)
  · obtain ⟨w', rfl⟩ := hz
    exact (diagC_le hy hzs).mpr (hgl
      ⟨fun k => (w' k).re, Complex.continuous_re.comp w'.continuous⟩
      (fun a => (diagC_le (hs a) hzs).mp (by rw [hf]; exact hzu a.1 a.2)))

end Completeness


section StrongConvergence

variable {K : Type}

theorem diag_tendsto (f : Bdd K) (g : Finset (WithDiscreteTopology K) → Bdd K)
    (hg : ∀ F, ‖g F‖ ≤ ‖f‖) (he : ∀ F i, i ∈ F → g F i = f i) :
    Tendsto (fun F => sot (diag (g F))) atTop (𝓝 (sot (diag f))) := by
  classical
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro v
  change Tendsto (fun F => diag (g F) v) atTop (𝓝 (diag f v))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let w (F : Finset (WithDiscreteTopology K)) :=
    ∑ i ∈ F, lp.single 2 i (v i)
  have hw : Tendsto w atTop (𝓝 v) := lp.hasSum_single (by norm_num) v
  have hden : 0 < 2 * ‖f‖ + 1 := by positivity
  obtain ⟨F, hF⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hw _ (div_pos hε hden))
  have hsmall : ‖v - w F‖ < ε / (2 * ‖f‖ + 1) := by
    simpa [dist_eq_norm, norm_sub_rev] using hF F le_rfl
  apply (eventually_ge_atTop F).mono
  intro G hG
  have hzero : (diag (g G) - diag f) (w F) = 0 := by
    change (diag (g G) - diag f) (∑ i ∈ F, lp.single 2 i (v i)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    apply lp.ext
    funext j
    by_cases hij : j = i
    · subst j
      simp [he G i (hG hi)]
    · simp [lp.single_apply, Ne.symm hij]
  have hdiff : (diag (g G) - diag f) v = (diag (g G) - diag f) (v - w F) := by
    rw [map_sub, hzero, sub_zero]
  have hnorm : ‖diag (g G) - diag f‖ ≤ 2 * ‖f‖ + 1 := by
    calc
      _ ≤ ‖diag (g G)‖ + ‖diag f‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_diag, norm_diag]; linarith [hg G]
  rw [dist_eq_norm]
  change ‖(diag (g G) - diag f) v‖ < ε
  rw [hdiff]
  calc
    _ ≤ ‖diag (g G) - diag f‖ * ‖v - w F‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * ‖f‖ + 1) * ‖v - w F‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ < (2 * ‖f‖ + 1) * (ε / (2 * ‖f‖ + 1)) := mul_lt_mul_of_pos_left hsmall hden
    _ = ε := by field_simp

variable [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]

theorem interpolate (f : Bdd K) (F : Finset (WithDiscreteTopology K)) :
    ∃ a : C(K, ℂ), ‖a‖ ≤ ‖f‖ ∧ ∀ i ∈ F, a i.ofTopology = f i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert i F hi ih =>
    obtain ⟨a, ha, he⟩ := ih
    let S : Set K := WithTopology.ofTopology '' (F : Set (WithDiscreteTopology K))
    have hS : IsClosed S := (F.finite_toSet.image _).isClosed
    have hiS : i.ofTopology ∉ S := by
      rintro ⟨j,hj,hji⟩
      have : j = i := WithTopology.ofTopology_injective ⊥ hji
      exact hi (this ▸ hj)
    obtain ⟨V, hV, hVi, hVS⟩ := exists_clopen_of_closed_subset_open
        (Z := {i.ofTopology}) isClosed_singleton hS.isOpen_compl
        (singleton_subset_iff.mpr hiS)
    let b : C(K, ℂ) :=
      ⟨V.piecewise (fun _ => f i) a, continuous_const.piecewise (fun j hj => by
        have hempty : frontier V = ∅ := isClopen_iff_frontier_eq_empty.mp hV
        simp [hempty] at hj) a.continuous⟩
    refine ⟨b, (ContinuousMap.norm_le b (norm_nonneg _)).mpr fun j => ?_, fun j hj => ?_⟩
    · by_cases h : j ∈ V
      · simpa [b, h] using BoundedContinuousFunction.norm_coe_le_norm f i
      · simpa [b, h] using (ContinuousMap.norm_coe_le_norm a j).trans ha
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · change (if j.ofTopology ∈ V then f j else a j.ofTopology) = f j
        exact if_pos (hVi (mem_singleton j.ofTopology))
      · have hjV : j.ofTopology ∉ V := fun h => hVS h ⟨j,hj,rfl⟩
        simpa [b, hjV] using he j hj

theorem diag_sot_closure (f : Bdd K) :
    sot (diag f) ∈ closure (sot '' (algebraA K : Set (Op (Hilb (WithDiscreteTopology K))))) := by
  choose a ha he using interpolate f
  have ht : Tendsto (fun F => sot (diag (onDiscrete (a F)))) atTop (𝓝 (sot (diag f))) :=
    diag_tendsto f (onDiscrete ∘ a) (fun F => by simpa using ha F) (fun F i hi => he F i hi)
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun F =>
    ⟨diagC (a F), ⟨a F, rfl⟩, rfl⟩)

end StrongConvergence


section Example

variable {K : Type}

noncomputable def limitFunction (E : Set K) : Bdd K := by
  classical
  exact BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i : WithDiscreteTopology K => if i.ofTopology ∈ E then (2 : ℂ) else 1) 2
    (fun i => by split_ifs <;> norm_num)

theorem limitFunction_apply (E : Set K) (i : WithDiscreteTopology K) [Decidable (i.ofTopology ∈ E)] :
    limitFunction E i = if i.ofTopology ∈ E then 2 else 1 := by
  unfold limitFunction
  by_cases h : i.ofTopology ∈ E <;> simp [h]

theorem limitFunction_norm (E : Set K) : ‖limitFunction E‖ ≤ 2 := by
  classical
  refine (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun i => ?_
  rw [limitFunction_apply]
  split_ifs <;> norm_num

noncomputable def truncate (f : Bdd K) (F : Finset (WithDiscreteTopology K)) : CZero K := by
  classical
  refine ⟨⟨fun i => if i ∈ F then f i else 0, continuous_of_discreteTopology⟩, ?_⟩
  rw [cocompact_eq_cofinite]
  apply tendsto_const_nhds.congr'
  have hF : ∀ᶠ i in (cofinite : Filter (WithDiscreteTopology K)), i ∉ F :=
    mem_cofinite.mpr (by
      rw [show {i : WithDiscreteTopology K | i ∉ F}ᶜ = ↑F by ext i; simp]
      exact F.finite_toSet)
  filter_upwards [hF] with i hi
  exact (if_neg hi).symm

theorem truncate_apply (f : Bdd K) (F : Finset (WithDiscreteTopology K))
    (i : WithDiscreteTopology K) [Decidable (i ∈ F)] :
    truncate f F i = if i ∈ F then f i else 0 := by
  unfold truncate
  by_cases h : i ∈ F <;> simp [h]

theorem truncate_norm (f : Bdd K) (F : Finset (WithDiscreteTopology K)) :
    ‖(truncate f F).toBCF‖ ≤ ‖f‖ := by
  classical
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro i
  change ‖truncate f F i‖ ≤ ‖f‖
  rw [truncate_apply]
  split_ifs
  · exact BoundedContinuousFunction.norm_coe_le_norm f i
  · simp

variable [TopologicalSpace K] [CompactSpace K] [T2Space K]

theorem limit_not_mem (hk : ∀ k : K, ¬ IsOpen ({k} : Set K))
    {E : Set K} (hEc : E.Countable) (hEi : E.Infinite) :
    diag (limitFunction E) ∉ algebraB K := by
  classical
  rintro ⟨⟨a,c⟩, h⟩
  have he : pairSum (a, c) = limitFunction E :=
    (isometry_diag K).injective h
  have heval (i : WithDiscreteTopology K) : a i.ofTopology + c i = limitFunction E i :=
    DFunLike.congr_fun he i
  have hfin (ε : ℝ) (hε : 0 < ε) :
      {k : K | ¬ ‖c (WithTopology.toTopology ⊥ k)‖ < ε}.Finite := by
    have hf : {i : WithDiscreteTopology K | ¬ ‖c i‖ < ε}.Finite :=
      mem_cofinite.mp (cZero_eventually c hε)
    exact (hf.image WithTopology.ofTopology).subset fun k hk =>
      ⟨WithTopology.toTopology ⊥ k, hk, rfl⟩
  have ha (k : K) : a k = 1 := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    let F := E ∪ {k : K | ¬ ‖c (WithTopology.toTopology ⊥ k)‖ < ε}
    have hd : Dense Fᶜ := dense_compl_countable hk (hEc.union (hfin ε hε).countable)
    have hclosed : IsClosed {k | ‖a k - 1‖ ≤ ε} :=
      isClosed_le (a.continuous.sub continuous_const).norm continuous_const
    have hsub : Fᶜ ⊆ {k | ‖a k - 1‖ ≤ ε} := by
      intro j hj
      let i : WithDiscreteTopology K := WithTopology.toTopology ⊥ j
      have hnE : i.ofTopology ∉ E := fun hE => hj (Or.inl hE)
      have hsmall : ‖c i‖ < ε := not_not.mp fun h => hj (Or.inr h)
      have hs := heval i
      rw [limitFunction_apply, if_neg hnE] at hs
      change a j + c i = 1 at hs
      have hdiff : a j - 1 = -c i := by
        linear_combination hs
      change ‖a j - 1‖ ≤ ε
      rw [hdiff, norm_neg]
      exact hsmall.le
    simpa only [zero_add] using (show ‖a k - 1‖ ≤ ε from closure_minimal hsub hclosed (hd k))
  apply hEi.not_finite
  apply (hfin 1 zero_lt_one).subset
  intro k hkE hlt
  let i : WithDiscreteTopology K := WithTopology.toTopology ⊥ k
  have h1 : a i.ofTopology = 1 := ha _
  have h2 : i.ofTopology ∈ E := hkE
  have hs := heval i
  rw [limitFunction_apply, if_pos h2, h1] at hs
  have hc : c i = 1 := by linear_combination hs
  exact (not_lt_of_ge (show (1 : ℝ) ≤ ‖c i‖ by rw [hc, norm_one])) hlt

noncomputable def finiteNet (f : Bdd K) (F : Finset (WithDiscreteTopology K)) : algebraB K :=
  ⟨diag (truncate f F).toBCF, ⟨(0, truncate f F), by simp [pairSum_right]⟩⟩

theorem retract_finiteNet (hk : ∀ k : K, ¬ IsOpen ({k} : Set K))
    (f : Bdd K) (F : Finset (WithDiscreteTopology K)) :
    retract hk (finiteNet f F) = 0 := by
  rw [retract_pair hk _ (0, truncate f F) (by simp [finiteNet, pairSum_right])]
  exact map_zero _

theorem exists_counterexample_extension {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : StarSubalgebra ℂ (Op H)}
    (φ : B →⋆ₐ[ℂ] A) {x : Op H} (hx : x ∉ B)
    (hpos : (x - 1).IsPositive) (hneg : ¬ (-1 : Op H).IsPositive) :
    let U := Submodule.span ℂ ((B : Set (Op H)) ∪ {x})
    ∃ (ψ : U →ₗ[ℂ] A) (v : U),
      (∀ (b : B) (h : (b : Op H) ∈ U), ψ ⟨b, h⟩ = φ b) ∧
      (∀ h : x ∈ U, ψ ⟨x, h⟩ = 0) ∧
      (v : Op H).IsPositive ∧ ¬ (ψ v : Op H).IsPositive := by
  let U := Submodule.span ℂ ((B : Set (Op H)) ∪ {x})
  let p : Op H →ₗ.[ℂ] A := ⟨B.toSubalgebra.toSubmodule, φ.toAlgHom.toLinearMap⟩
  let q := p.supSpanSingleton x 0 hx
  have hU : U = q.domain := by
    change Submodule.span ℂ ((B : Set (Op H)) ∪ {x}) = p.domain ⊔ ℂ ∙ x
    rw [Submodule.span_union]
    congr 1
    exact p.domain.span_eq
  let ψ : U →ₗ[ℂ] A := q.toFun.comp (LinearEquiv.ofEq U q.domain hU).toLinearMap
  have hψB (b : B) (hb : (b : Op H) ∈ U) : ψ ⟨b,hb⟩ = φ b := by
    change q ⟨b, _⟩ = φ b
    exact LinearPMap.supSpanSingleton_apply_of_mem p (x := x) 0 hx _ b.2
  have hxU : x ∈ U := Submodule.subset_span (Or.inr (mem_singleton x))
  have hψx (h : x ∈ U) : ψ ⟨x,h⟩ = 0 := by
    change q ⟨x, _⟩ = 0
    exact LinearPMap.supSpanSingleton_apply_self p 0 hx
  have h1U : (1 : Op H) ∈ U := Submodule.subset_span (Or.inl B.one_mem)
  let v : U := ⟨x,hxU⟩ - ⟨1,h1U⟩
  refine ⟨ψ, v, hψB, hψx, hpos, ?_⟩
  have hv : ψ v = -1 := by
    change ψ (⟨x,hxU⟩ - ⟨1,h1U⟩) = _
    have hψ1 : ψ ⟨1, h1U⟩ = 1 := (hψB (1 : B) h1U).trans (map_one φ)
    simp only [map_sub, hψx, hψ1, zero_sub]
  rw [hv]
  exact hneg

end Example

end OMA.S_mo_104373

open OMA.S_mo_104373
open Set Filter
open scoped Topology BoundedContinuousFunction ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_104373.main := by
  classical
  obtain ⟨K, hK, hcK, htK, heK, hnK, hk⟩ := perfectStonean
  let _ : TopologicalSpace K := hK
  let _ : CompactSpace K := hcK
  let _ : T2Space K := htK
  let _ : ExtremallyDisconnected K := heK
  let _ : Nonempty K := hnK
  have hinf : (univ : Set K).Infinite := by
    intro hf
    have hd := dense_compl_countable hk hf.countable
    simpa using hd (Classical.choice hnK)
  obtain ⟨E, _, hEc, hEi⟩ := hinf.exists_subset_countable_infinite
  let f := limitFunction E
  let x := diag f
  let A := algebraA K
  let B := algebraB K
  let φ := retract hk
  let u := finiteNet f
  have him (i : WithDiscreteTopology K) : (f i).im = 0 := by
    simp only [f, limitFunction_apply]
    split_ifs <;> norm_num
  have hreal (i : WithDiscreteTopology K) : 1 ≤ (f i).re := by
    simp only [f, limitFunction_apply]
    split_ifs <;> norm_num
  have hit (F : Finset (WithDiscreteTopology K)) (i : WithDiscreteTopology K) :
      ((truncate f F).toBCF i).im = 0 := by
    change (truncate f F i).im = 0
    rw [truncate_apply]
    split_ifs <;> simp [him]
  have φu (F : Finset (WithDiscreteTopology K)) : φ (u F) = 0 :=
    retract_finiteNet hk f F
  refine ⟨Hilb (WithDiscreteTopology K), inferInstance, inferInstance, inferInstance,
    WithDiscreteTopology K, A, B, algebraAB, φ, u, x, closed_algebraA, closed_algebraB hk,
    ?_, retract_inclusion hk, comm_algebraA, aw_algebraA, ?_, ?_, ?_, ?_, ?_, ?_,
    diag_sot_closure f, limit_not_mem hk hEc hEi, φu, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact diag_sot_closure (pairSum p)
  · exact fun S hs hSA hsa _ hb => complete_algebraA S hs hSA hsa hb
  · intro F G hFG
    change diag (truncate f F).toBCF ≤ diag (truncate f G).toBCF
    apply (diag_le (hit F) (hit G)).mpr
    intro i
    change (truncate f F i).re ≤ (truncate f G i).re
    rw [truncate_apply, truncate_apply]
    by_cases hi : i ∈ F
    · simp [hi, hFG hi]
    · by_cases hj : i ∈ G
      · simpa [hi, hj] using zero_le_one.trans (hreal i)
      · simp [hi, hj]
  · intro F
    exact (diag_selfAdjoint _).mpr (hit F)
  · intro F G
    change diag (truncate f F).toBCF * diag (truncate f G).toBCF =
      diag (truncate f G).toBCF * diag (truncate f F).toBCF
    rw [← map_mul, ← map_mul, mul_comm]
  · intro F
    change ‖diag (truncate f F).toBCF‖ ≤ 2
    rw [norm_diag]
    exact (truncate_norm f F).trans (limitFunction_norm E)
  · apply diag_tendsto f (fun F => (truncate f F).toBCF) (truncate_norm f)
    intro F i hi
    change truncate f F i = _
    rw [truncate_apply, if_pos hi]
  · refine ⟨by simp [φu], fun a _ ha => ?_⟩
    simpa [φu] using ha ∅
  · simp [φu]
    exact tendsto_const_nhds
  · apply exists_counterexample_extension φ (limit_not_mem hk hEc hEi)
    · change (diag f - 1).IsPositive
      rw [← map_one diag, ← map_sub, diag_positive]
      intro i
      change (f i - 1).im = 0 ∧ 0 ≤ (f i - 1).re
      simp [him i, sub_nonneg, hreal i]
    · rw [← map_one diag, ← map_neg, diag_positive]
      let k : K := Classical.choice hnK
      intro hp
      have h := (hp (WithTopology.toTopology ⊥ k)).2
      norm_num at h
