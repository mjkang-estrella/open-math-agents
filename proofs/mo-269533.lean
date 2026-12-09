import OMAStatements.S_mo_269533

open Set Filter MeasureTheory TopologicalSpace Topology OMA.S_mo_269533
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace WeakSequentialEstimate

private theorem weak_regular (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    RegularSpace (WeakSpace ℝ X) := by
  let B := (topDualPairing ℝ X).flip
  let f (x : WeakBilin B) (l : StrongDual ℝ X) := B x l
  have h : IsInducing f := ⟨rfl⟩
  exact h.regularSpace

private theorem weak_hereditary_lindelof (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] :
    HereditarilyLindelofSpace (WeakSpace ℝ X) := by
  constructor
  intro s _
  let ι := toWeakSpaceCLM ℝ X
  have hi : IsLindelof (ι ⁻¹' s) := HereditarilyLindelofSpace.isLindelof _
  have himg := hi.image ι.continuous
  rwa [Set.image_preimage_eq _ (toWeakSpaceCLM_bijective (𝕜 := ℝ) (E := X)).surjective] at himg

private theorem has_outer_approx (X : Type) [TopologicalSpace X]
    [RegularSpace X] [HereditarilyLindelofSpace X] :
    HasOuterApproxClosed X := by
  classical
  constructor
  intro F hF
  let Opens := {U : Set X // IsOpen U ∧ closure U ⊆ Fᶜ}
  let : Nonempty Opens := ⟨⟨∅, isOpen_empty, by simp⟩⟩
  have hCover : (⋃ U : Opens, U.val) = Fᶜ := by
    apply le_antisymm
    · exact iUnion_subset fun U => subset_closure.trans U.2.2
    · intro x hx
      obtain ⟨U, ⟨hxU, hU⟩, hUF⟩ :=
        (hasBasis_opens_closure x).mem_iff.mp (hF.isOpen_compl.mem_nhds hx)
      exact mem_iUnion.mpr ⟨⟨U, hU, hUF⟩, hxU⟩
  obtain ⟨U, hU⟩ := eq_open_union_nat (fun U : Opens => U.val) (fun U => U.2.1)
  rw [hCover] at hU
  have hFuncs (n : ℕ) :
      ∃ f : C(X, ℝ), EqOn f 0 (closure (U n).val) ∧ EqOn f 1 F ∧
        ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
    exists_continuous_zero_one_of_isClosed isClosed_closure hF
      (Set.disjoint_left.mpr fun _ hx hy => (U n).2.2 hx hy)
  choose g hzero hone hrange using hFuncs
  let p (n : ℕ) (x : X) := ∏ j ∈ Finset.range n, g j x
  have hp₀ (n : ℕ) (x : X) : 0 ≤ p n x := by
    exact Finset.prod_nonneg fun j _ => (hrange j x).1
  have hp₁ (n : ℕ) (x : X) : p n x ≤ 1 := by
    exact Finset.prod_le_one (fun j _ => (hrange j x).1) (fun j _ => (hrange j x).2)
  let h (n : ℕ) : X →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound
    ⟨fun x => ⟨p n x, hp₀ n x⟩, (continuous_finsetProd _ fun j _ => (g j).continuous).subtype_mk _⟩
    2 (fun x y => by
      change dist (p n x) (p n y) ≤ 2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hp₀ n x, hp₁ n x, hp₀ n y, hp₁ n y])
  refine ⟨h, hp₁, ?_, ?_⟩
  · intro n x hx
    change (1 : ℝ) ≤ p n x
    simp [p, fun j => hone j hx]
  · rw [tendsto_pi_nhds]
    intro x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ F
    · exact Eventually.of_forall fun n => by
        rw [indicator_of_mem hx]
        apply NNReal.eq
        change 1 = p n x
        simp [p, fun j => hone j hx]
    · have hx' : x ∈ Fᶜ := hx
      rw [← hU] at hx'
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      filter_upwards [eventually_gt_atTop j] with n hn
      rw [indicator_of_notMem hx]
      apply NNReal.eq
      change 0 = p n x
      symm
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (hzero j (subset_closure hj))


private theorem prob_approximation {X : Type} [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (htight : MetrizableTight μ) (hlim : Tendsto μ atTop (𝓝 ν))
    {f : X → ℝ} (hf : SeqContinuous f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set X, ∃ g : X →ᵇ ℝ, IsClosed K ∧ EqOn g f K ∧ ‖g‖ ≤ C ∧
      (∀ i, (μ i : Measure X) Kᶜ ≤ ENNReal.ofReal δ) ∧
      (ν : Measure X) Kᶜ ≤ ENNReal.ofReal δ := by
  obtain ⟨K, hK, hm, hμ⟩ := htight δ hδ
  let : MetrizableSpace K := hm
  have hs : SeqContinuous (fun x : K => f x.val) := by
    intro x u hu
    exact hf (continuous_subtype_val.continuousAt.tendsto.comp hu)
  let fK : K →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨_, hs.continuous⟩ (2 * C) (by
    intro x y
    change dist (f x.val) (f y.val) ≤ 2 * C
    rw [Real.dist_eq]
    have h := abs_sub_le (f x.val) 0 (f y.val)
    rw [sub_zero, zero_sub, abs_neg] at h
    linarith [hbound x.val, hbound y.val])
  have hgK : ‖fK‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr (fun x => hbound x.val)
  obtain ⟨g, hgn, hgrestr⟩ := fK.exists_norm_eq_domRestrict_eq_of_closed hK.isClosed
  have hμ' (i : ℕ) : (μ i : Measure X) Kᶜ ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hμ i).le
  have hν := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hK.isClosed.isOpen_compl
  have hliminf := liminf_le_liminf (f := atTop) (v := fun _ => ENNReal.ofReal δ)
    (Eventually.of_forall hμ')
  rw [liminf_const] at hliminf
  refine ⟨K, g, hK.isClosed, ?_, hgn.trans_le hgK, hμ', hν.trans hliminf⟩
  intro x hx
  exact congrArg (fun q : K →ᵇ ℝ => q ⟨x, hx⟩) hgrestr

private theorem bounded_error {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {K : Set X} (hK : IsClosed K)
    {f : X → ℝ} (hfi : Integrable f (μ : Measure X)) {g : X →ᵇ ℝ}
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hfb : ∀ x, |f x| ≤ C) (hgb : ‖g‖ ≤ C)
    (heq : EqOn g f K) (hμ : (μ : Measure X) Kᶜ ≤ ENNReal.ofReal δ) :
    dist (∫ x, f x ∂(μ : Measure X)) (∫ x, g x ∂(μ : Measure X)) ≤ 2 * C * δ := by
  have hgI := g.integrable (μ : Measure X)
  rw [Real.dist_eq, ← integral_sub hfi hgI]
  have hi : (fun x => f x - g x) = Kᶜ.indicator (fun x => f x - g x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx, heq hx]
    · simp [hx]
  conv_lhs => rw [hi, integral_indicator hK.measurableSet.compl]
  have hn (x : X) : ‖f x - g x‖ ≤ 2 * C := by
    have hnorm := norm_sub_le (f x) (g x)
    have hf' : ‖f x‖ ≤ C := hfb x
    have hg' := (BoundedContinuousFunction.norm_coe_le_norm g x).trans hgb
    linarith
  have hs := norm_integral_le_of_norm_le_const
    (μ := (μ : Measure X).restrict Kᶜ) (ae_of_all _ hn)
  rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ hμ) (by positivity))

private theorem bounded_works (X : Type) [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (htight : MetrizableTight μ) (hlim : Tendsto μ atTop (𝓝 ν))
    (f : X → ℝ) (hf : SeqContinuous f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂(μ n : Measure X)) atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  obtain ⟨C₀, hC₀⟩ := hb
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb' (x : X) : |f x| ≤ C := (hC₀ x).trans (le_max_left _ _)
  let r : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose K g hK heq hgb hμ hν using fun n =>
    prob_approximation htight hlim hf hC hb' (hr n)
  have hfI (ρ : ProbabilityMeasure X) (hρ : ∀ n, (ρ : Measure X) (K n)ᶜ ≤ ENNReal.ofReal (r n)) :
      Integrable f (ρ : Measure X) := by
    have hsum : (∑' n, (ρ : Measure X) (K n)ᶜ) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hρ)
      simp only [r, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.tsum_geometric]
      apply ENNReal.inv_ne_top.mpr
      apply (tsub_pos_of_lt ?_).ne'
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    have hae := MeasureTheory.ae_eventually_notMem hsum
    have hmeas : AEMeasurable f (ρ : Measure X) := by
      apply aemeasurable_of_tendsto_metrizable_ae' (fun n => (g n).continuous.measurable.aemeasurable)
      filter_upwards [hae] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      have hm : x ∈ K n := by simpa using hn
      exact (heq n hm).symm
    apply (integrable_const C).mono hmeas.aestronglyMeasurable
    exact ae_of_all _ fun x => (hb' x).trans_eq (Real.norm_of_nonneg hC).symm
  have hi (i : ℕ) : Integrable f (μ i : Measure X) := hfI (μ i) (fun n => hμ n i)
  have hilim : Integrable f (ν : Measure X) := hfI ν hν
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (8 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 2 * C * δ ≤ ε / 4 := by
    have he : δ * (8 * (C + 1)) = ε := by
      dsimp [δ]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith [hδ.le]
  obtain ⟨K', g', hK', heq', hgb', hμ', hν'⟩ := prob_approximation htight hlim hf hC hb' hδ
  have hgLim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g'
  filter_upwards [Metric.tendsto_nhds.mp hgLim (ε / 2) (by positivity)] with n hn
  have h1 := bounded_error (μ n) hK' (hi n) hC hδ.le hb' hgb' heq' (hμ' n)
  have h2 := bounded_error ν hK' hilim hC hδ.le hb' hgb' heq' hν'
  apply lt_of_le_of_lt (dist_triangle _ (∫ x, g' x ∂(μ n : Measure X)) _)
  have ht := dist_triangle (∫ x, g' x ∂(μ n : Measure X)) (∫ x, g' x ∂(ν : Measure X))
    (∫ x, f x ∂(ν : Measure X))
  rw [dist_comm (∫ x, g' x ∂(ν : Measure X))] at ht
  linarith


private noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

private theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  simp

private noncomputable def deltaZero : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac 0, inferInstance⟩

private noncomputable def escapedMass (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 - weight n) • Measure.dirac 0 +
    ENNReal.ofReal (weight n) • Measure.dirac ((n : ℝ) + 1), ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (weight_le_one n)) (weight_nonneg n)]
      simp⟩⟩

private theorem escaped_integrable {f : ℝ → ℝ} (n : ℕ) :
    Integrable f (escapedMass n : Measure ℝ) := by
  change Integrable f (ENNReal.ofReal (1 - weight n) • Measure.dirac 0 +
    ENNReal.ofReal (weight n) • Measure.dirac ((n : ℝ) + 1))
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private theorem escaped_integral {f : ℝ → ℝ} (n : ℕ) :
    ∫ x, f x ∂(escapedMass n : Measure ℝ) =
      (1 - weight n) * f 0 + weight n * f ((n : ℝ) + 1) := by
  change ∫ x, f x ∂(ENNReal.ofReal (1 - weight n) • Measure.dirac 0 +
    ENNReal.ofReal (weight n) • Measure.dirac ((n : ℝ) + 1)) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal, weight_nonneg n,
    sub_nonneg.mpr (weight_le_one n), integral_dirac]

private theorem escaped_weak : Tendsto escapedMass atTop (𝓝 deltaZero) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [escaped_integral]
  have hz : (∫ x, f x ∂(deltaZero : Measure ℝ)) = f 0 := by
    change (∫ x, f x ∂Measure.dirac 0) = f 0
    simp
  rw [hz]
  have ht : Tendsto weight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ : Tendsto (fun n => (1 - weight n) * f 0) atTop (𝓝 (f 0)) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (hconst.sub ht).mul_const (f 0)
  have h₂ : Tendsto (fun n : ℕ => weight n * f ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hbnd (n : ℕ) : ‖weight n * f ((n : ℝ) + 1)‖ ≤ weight n * ‖f‖ := by
      rw [norm_mul, Real.norm_of_nonneg (weight_nonneg n)]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ _) (weight_nonneg n)
    exact squeeze_zero_norm hbnd (by simpa using ht.mul_const ‖f‖)
  simpa using h₁.add h₂

private theorem escaped_tight : MetrizableTight escapedMass := by
  intro ε hε
  have ht : Tendsto weight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  let K : Set ℝ := Icc 0 ((N : ℝ) + 1)
  have h0 : (0 : ℝ) ∈ K := ⟨le_rfl, by positivity⟩
  refine ⟨K, isCompact_Icc, inferInstance, ?_⟩
  intro n
  change ((ENNReal.ofReal (1 - weight n) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (weight n) • Measure.dirac ((n : ℝ) + 1)) Kᶜ).toReal < ε
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply,
    indicator_of_notMem (notMem_compl_iff.mpr h0), mul_zero, zero_add]
  by_cases hn : (n : ℝ) + 1 ∈ K
  · simp [hn, hε]
  · have hlo : N ≤ n := by
      by_contra! h
      exact hn ⟨by positivity, by exact_mod_cast Nat.succ_le_succ h.le⟩
    simpa [hn, ENNReal.toReal_ofReal (weight_nonneg n)] using hN n hlo

end WeakSequentialEstimate

open WeakSequentialEstimate in
theorem OMA.solution : type_of% @OMA.S_mo_269533.main := by
  constructor
  · intro X _ _ _ _ _ _ μ ν hT hμ f hf hb
    let : RegularSpace (WeakSpace ℝ X) := weak_regular X
    let : HereditarilyLindelofSpace (WeakSpace ℝ X) := weak_hereditary_lindelof X
    let : HasOuterApproxClosed (WeakSpace ℝ X) := has_outer_approx (WeakSpace ℝ X)
    exact bounded_works _ μ ν hT hμ f hf hb
  · refine ⟨escapedMass, deltaZero, id, escaped_tight, escaped_weak, continuous_id,
      (fun n => escaped_integrable n), integrable_dirac (by simp), ?_⟩
    intro h
    have he (n : ℕ) : (∫ x, id x ∂(escapedMass n : Measure ℝ)) = 1 := by
      rw [escaped_integral]
      simp only [id_eq, mul_zero, zero_add, weight]
      exact div_mul_cancel₀ _ (by positivity)
    have hz : (∫ x, id x ∂(deltaZero : Measure ℝ)) = 0 := integral_dirac _ _
    rw [hz] at h
    simp_rw [he] at h
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    exact one_ne_zero h10
