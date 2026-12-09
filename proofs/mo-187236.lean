import OMAStatements.S_mo_187236

namespace OMA.S_mo_187236

open MeasureTheory ValuativeRel
open scoped ValuativeRel

open Set
open scoped WithZero

-- Integral powers of the uniformizer describe the integration balls.
section Valuation

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : K}

private lemma valuation_exists_exponent (hπ : (valuation K).IsUniformizer π) {x : K}
    (hx : x ≠ 0) : ∃ i : ℤ, valuation K x = valuation K π ^ i := by
  have hex : valuation K x ∈ Units.val '' (Subgroup.zpowers
      (Valuation.IsRankOneDiscrete.generator (valuation K)) : Set _) := by
    rw [Valuation.IsRankOneDiscrete.generator_zpowers_eq_range]
    exact ⟨⟨x, rfl⟩, by simpa using hx⟩
  obtain ⟨b, hb, he⟩ := hex
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  use i
  rw [← he, Units.val_zpow_eq_zpow_val, hπ.val]

private def ball (π : K) (i : ℤ) : Set K :=
  {x | valuation K x ≤ valuation K π ^ i}

private lemma ball_compact (π : K) (i : ℤ) : IsCompact (ball π i) :=
  IsNonarchimedeanLocalField.isCompact_closedBall K _

private lemma ball_closed (π : K) (i : ℤ) : IsClosed (ball π i) := by
  let e := ValueGroupWithZero.orderMonoidIso (valuation K)
  have h := (valuation K).isClosed_closedBall (e (valuation K π ^ i))
  convert h using 1
  ext x
  change valuation K x ≤ valuation K π ^ i ↔ (valuation K).restrict x ≤ e (valuation K π ^ i)
  rw [← e.toOrderIso.le_iff_le]
  change e (valuation K x) ≤ e (valuation K π ^ i) ↔ _
  rw [show e (valuation K x) = (valuation K).restrict x from
    ValueGroupWithZero.orderMonoidIso_valuation_eq_restrict₀ _ _]

private lemma ball_open (hπ : (valuation K).IsUniformizer π) (i : ℤ) :
    IsOpen (ball π i) := by
  have hne : valuation K π ^ i ≠ 0 := zpow_ne_zero _ hπ.val_ne_zero
  let e := ValueGroupWithZero.orderMonoidIso (valuation K)
  have h := (valuation K).isOpen_closedBall (r := e (valuation K π ^ i)) (fun hz => hne (e.injective (hz.trans (map_zero e).symm)))
  convert h using 1
  ext x
  change valuation K x ≤ valuation K π ^ i ↔ (valuation K).restrict x ≤ e (valuation K π ^ i)
  rw [← e.toOrderIso.le_iff_le]
  change e (valuation K x) ≤ e (valuation K π ^ i) ↔ _
  rw [show e (valuation K x) = (valuation K).restrict x from
    ValueGroupWithZero.orderMonoidIso_valuation_eq_restrict₀ _ _]

private lemma ball_measurable [MeasurableSpace K] [BorelSpace K] (π : K) (i : ℤ) :
    MeasurableSet (ball π i) := (ball_closed π i).measurableSet

private lemma ball_antitone (hπ : (valuation K).IsUniformizer π) : Antitone (ball π) := by
  intro i j hij x hx
  change valuation K x ≤ valuation K π ^ i
  exact (show valuation K x ≤ valuation K π ^ j from hx).trans
    ((zpow_right_strictAnti₀ hπ.val_pos hπ.val_lt_one).antitone hij)

private lemma ball_add {i : ℤ} {x y : K} (hx : x ∈ ball π i) (hy : y ∈ ball π i) :
    x + y ∈ ball π i :=
  ((valuation K).map_add x y).trans (max_le hx hy)

private lemma ball_neg {i : ℤ} {x : K} (hx : x ∈ ball π i) : -x ∈ ball π i := by
  simpa only [ball, Set.mem_ofPred_eq, Valuation.map_neg] using hx

private lemma ball_add_iff {i : ℤ} {x y : K} (hy : y ∈ ball π i) :
    y + x ∈ ball π i ↔ x ∈ ball π i := by
  refine ⟨fun h => ?_, ball_add hy⟩
  simpa using ball_add (ball_neg hy) h

private lemma ball_mul (hπ : (valuation K).IsUniformizer π)
    {i j : ℤ} {x y : K} (hx : x ∈ ball π i) (hy : y ∈ ball π j) :
    x * y ∈ ball π (i + j) := by
  change valuation K (x * y) ≤ valuation K π ^ (i + j)
  rw [map_mul, zpow_add₀ hπ.val_ne_zero]
  exact mul_le_mul' (show valuation K x ≤ _ from hx) (show valuation K y ≤ _ from hy)

private lemma memBallLt (hπ : (valuation K).IsUniformizer π) (x : K) :
    x ∈ ball π 1 ↔ valuation K x < 1 := by
  change valuation K x ≤ valuation K π ^ (1 : ℤ) ↔ _
  rw [zpow_one]
  refine ⟨fun h => h.trans_lt hπ.val_lt_one, fun h => ?_⟩
  by_cases hx : x = 0
  · simp [hx, zero_le]
  obtain ⟨i, hi⟩ := valuation_exists_exponent hπ hx
  rw [hi] at h ⊢
  have hi' : 0 < i := (zpow_lt_one_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one).1 h
  have hh : valuation K π ^ i ≤ valuation K π ^ (1 : ℤ) :=
    (zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one).2 (by omega)
  simpa using hh

private lemma two_order [CharZero K] (hπ : (valuation K).IsUniformizer π) :
    valuation K (2 : K) = valuation K π ^ (cutoff (K := K) - 1) := by
  let p : 𝒪[K] := ⟨π, hπ.val_lt_one.le⟩
  have hp : Irreducible p := (IsDiscreteValuationRing.irreducible_iff_uniformizer p).2
    (Valuation.IsUniformizer.is_generator (π := p) hπ)
  have htwo : (2 : 𝒪[K]) ≠ 0 := by
    intro h
    have := congrArg (fun t : 𝒪[K] => (t : K)) h
    simpa using this
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible htwo hp
  obtain ⟨u, hu⟩ := hn.symm
  have huval : valuation K ((u : 𝒪[K]) : K) = 1 := by
    exact Valuation.Integers.one_of_isUnit (Valuation.integer.integers (valuation K)) u.isUnit
  have ht : (2 : K) = π ^ n * ((u : 𝒪[K]) : K) := by
    have h := congrArg (𝒪[K]).subtype hu.symm
    simpa only [map_ofNat, map_mul, map_pow, Subring.coe_subtype, p] using h
  have hv : IsDiscreteValuationRing.addVal 𝒪[K] 2 = n := by
    rw [← hu]
    simpa [mul_comm] using IsDiscreteValuationRing.addVal_def' u hp n
  change valuation K (2 : K) = valuation K π ^
    ((IsDiscreteValuationRing.addVal 𝒪[K] 2).toNat + 1 - 1)
  rw [hv, ht, map_mul, map_pow, huval]
  simp

private lemma val_unit (u : 𝒪[K]ˣ) : valuation K ((u : 𝒪[K]) : K) = 1 :=
  Valuation.Integers.one_of_isUnit (Valuation.integer.integers (valuation K)) u.isUnit

private lemma gauss_ball [MeasurableSpace K] (hπ : (valuation K).IsUniformizer π)
    (ψ : AddChar K Circle) (μ : Measure K) (m : ℕ) (a : K) :
    gaussian ψ μ π m a = ∫ x in ball π (-(m : ℤ)), (ψ (a * x ^ 2) : ℂ) ∂μ := by
  have hs : {x : K | valuation K (π ^ m * x) ≤ 1} = ball π (-(m : ℤ)) := by
    ext x
    change valuation K (π ^ m * x) ≤ 1 ↔ valuation K x ≤ valuation K π ^ (-(m : ℤ))
    rw [map_mul, map_pow, zpow_neg, zpow_natCast, ← one_div,
      le_div_iff₀ (pow_pos hπ.val_pos m), mul_comm (valuation K x)]
  unfold gaussian
  rw [hs]

end Valuation

section Integration

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {π : K} {μ : Measure K} [μ.IsAddHaarMeasure]

private lemma localField_secondCountable (hπ : (valuation K).IsUniformizer π) :
    SecondCountableTopology K := by
  classical
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  have hsigma : SigmaCompactSpace K := ⟨fun m => ball π (-(m : ℤ)), fun m => ball_compact π (-(m : ℤ)), by
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [Set.mem_iUnion]
    by_cases hx : x = 0
    · exact ⟨0, by simpa [hx, ball]⟩
    obtain ⟨i, hi⟩ := valuation_exists_exponent hπ hx
    refine ⟨i.natAbs, ?_⟩
    change valuation K x ≤ valuation K π ^ (-(i.natAbs : ℤ))
    rw [hi, zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
    omega⟩
  letI : NormedField K := Valued.toNormedField K (ValueGroupWithZero K)
  letI : SigmaCompactSpace K := hsigma
  exact EMetric.secondCountable_of_sigmaCompact K

private lemma ball_real_pos (hπ : (valuation K).IsUniformizer π) (i : ℤ) :
    0 < μ.real (ball π i) := by
  have hn : (ball π i).Nonempty := ⟨0, by change valuation K 0 ≤ _; simp⟩
  exact ENNReal.toReal_pos ((ball_open hπ i).measure_pos μ hn).ne'
    (ball_compact π i).measure_lt_top.ne

private lemma shift_integral {s : Set K} (hs : MeasurableSet s) (y : K)
    (h : ∀ x, y + x ∈ s ↔ x ∈ s) (f : K → ℂ) :
    (∫ x in s, f (y + x) ∂μ) = ∫ x in s, f x ∂μ := by
  have heq : (fun x => y + x) ⁻¹' s = s := Set.ext h
  have hm := (measurePreserving_add_left μ y).restrict_preimage hs
  rw [heq] at hm
  exact hm.integral_comp (MeasurableEquiv.addLeft y).measurableEmbedding f

private lemma psi_add (ψ : AddChar K Circle) (x y : K) :
    (ψ (x + y) : ℂ) = (ψ x : ℂ) * (ψ y : ℂ) := by
  rw [ψ.map_add_eq_mul, Circle.coe_mul]

private lemma char_integral_zero (ψ : AddChar K Circle) {a : K} {i : ℤ}
    (h : ∃ y ∈ ball π i, ψ (a * y) ≠ 1) :
    (∫ x in ball π i, (ψ (a * x) : ℂ) ∂μ) = 0 := by
  obtain ⟨y, hy, hy'⟩ := h
  let I := ∫ x in ball π i, (ψ (a * x) : ℂ) ∂μ
  have he : (ψ (a * y) : ℂ) * I = I := by
    change _ * (∫ x in ball π i, (ψ (a * x) : ℂ) ∂μ) = _
    rw [← integral_const_mul]
    simp_rw [← psi_add, ← mul_add]
    exact shift_integral (μ := μ) (ball_measurable _ _) y (fun _ => ball_add_iff hy) (fun x => (ψ (a * x) : ℂ))
  have hne : (ψ (a * y) : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hc
    apply hy'
    apply Subtype.val_injective
    simpa using hc
  have hzero : ((ψ (a * y) : ℂ) - 1) * I = 0 := by rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma char_integral_const (ψ : AddChar K Circle) {a : K} {i : ℤ}
    (h : ∀ y ∈ ball π i, ψ (a * y) = 1) :
    (∫ x in ball π i, (ψ (a * x) : ℂ) ∂μ) = (μ.real (ball π i) : ℂ) := by
  rw [setIntegral_congr_fun (ball_measurable _ _) (g := fun _ => (1 : ℂ))]
  · simp [integral_const, measureReal_restrict_apply, ball_measurable]
  · intro x hx
    simp [h x hx]

private lemma bounded_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)

private lemma nontrivial_on_ball (hπ : (valuation K).IsUniformizer π) (ψ : AddChar K Circle)
    (hψ : ∃ x ∈ ball π 0, ψ x ≠ 1) {a : K} {i : ℤ}
    (ha : valuation K π ^ (-i) ≤ valuation K a) : ∃ y ∈ ball π i, ψ (a * y) ≠ 1 := by
  obtain ⟨x, hx, hx'⟩ := hψ
  have ha0 : valuation K a ≠ 0 := ne_of_gt ((zpow_pos hπ.val_pos _).trans_le ha)
  have hane : a ≠ 0 := by rintro rfl; exact ha0 (map_zero _)
  refine ⟨x / a, ?_, ?_⟩
  · change valuation K (x / a) ≤ valuation K π ^ i
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ha0)]
    refine (show valuation K x ≤ (1 : ValueGroupWithZero K) by simpa [ball] using hx).trans ?_
    calc
      1 = valuation K π ^ i * valuation K π ^ (-i) := by
        rw [← zpow_add₀ hπ.val_ne_zero, add_neg_cancel, zpow_zero]
      _ ≤ _ := mul_le_mul' le_rfl ha
  · have he : a * (x / a) = x := by field_simp
    rwa [he]

private lemma shift_average (hπ : (valuation K).IsUniformizer π) {s : Set K} {j : ℤ}
    (hs : MeasurableSet s) (hsfin : μ s ≠ ⊤)
    (h : ∀ y ∈ ball π j, ∀ x, y + x ∈ s ↔ x ∈ s) {f : K → ℂ}
    (hf : Measurable f) (hfbound : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x in s, ∫ y in ball π j, f (y + x) ∂μ ∂μ) =
      (μ.real (ball π j) : ℂ) * ∫ x in s, f x ∂μ := by
  letI := localField_secondCountable hπ
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hsfin.lt_top⟩
  letI : IsFiniteMeasure (μ.restrict (ball π j)) := ⟨by
    simpa [Measure.restrict_apply_univ] using (ball_compact π j).measure_lt_top (μ := μ)⟩
  have hfInt : Integrable (fun p : K × K => f (p.2 + p.1))
      ((μ.restrict s).prod (μ.restrict (ball π j))) :=
    bounded_integrable (hf.comp (measurable_snd.add measurable_fst)) (fun p => hfbound (p.2 + p.1))
  rw [integral_integral_swap (f := fun x y => f (y+x)) hfInt]
  rw [setIntegral_congr_fun (ball_measurable π j)
    (g := fun _ => ∫ x in s, f x ∂μ)]
  · rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter, Complex.real_smul]
  · intro y hy
    exact shift_integral hs y (h y hy) f

private lemma gauss_integrable (ψ : AddChar K Circle) (hψ : Continuous ψ) (a : K) (j : ℤ) :
    IntegrableOn (fun x => (ψ (a * x ^ 2) : ℂ)) (ball π j) μ := by
  letI : IsFiniteMeasure (μ.restrict (ball π j)) := ⟨by
    simpa [Measure.restrict_apply_univ] using (ball_compact π j).measure_lt_top (μ := μ)⟩
  have hc : Continuous fun u : Circle => (u : ℂ) := continuous_subtype_val
  exact bounded_integrable (hc.comp (hψ.comp (continuous_const.mul (continuous_id.pow 2)))).measurable
    (fun x => (Circle.norm_coe _).le)

-- Translation averaging cancels the Gaussian outside that support.
private lemma gaussian_support (hπ : (valuation K).IsUniformizer π)
    (ψ : AddChar K Circle) (hψC : Continuous ψ)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1)
    (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1) {a : K} {i j : ℤ} (hij : i ≤ j) (hj : j ≤ 1)
    (hsq : ∀ y ∈ ball π 1, valuation K (a * y ^ 2) < 1)
    (hlin : ∀ x ∉ ball π j, valuation K π ^ (-1 : ℤ) ≤ valuation K (2 * a * x)) :
    (∫ x in ball π i, (ψ (a * x ^ 2) : ℂ) ∂μ) =
      ∫ x in ball π j, (ψ (a * x ^ 2) : ℂ) ∂μ := by
  let s := ball π i \ ball π j
  let f : K → ℂ := fun x => (ψ (a * x ^ 2) : ℂ)
  have hcd : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hf : Continuous f := hcd.comp (hψC.comp (continuous_const.mul (continuous_id.pow 2)))
  have hs : MeasurableSet s := (ball_measurable _ _).diff (ball_measurable _ _)
  have hfin : μ s ≠ ⊤ := ne_top_of_le_ne_top (ball_compact π i).measure_lt_top.ne (measure_mono sdiff_subset)
  have hshift : ∀ y ∈ ball π (1 : ℤ), ∀ x, y+x ∈ s ↔ x ∈ s := by
    intro y hy x
    simp only [s, mem_sdiff, ball_add_iff (ball_antitone hπ (hij.trans hj) hy),
      ball_add_iff (ball_antitone hπ hj hy)]
  have hav := shift_average (μ := μ) hπ hs hfin hshift hf.measurable
    (fun x => (Circle.norm_coe (ψ (a * x ^ 2))).le)
  have hz : (∫ x in s, ∫ y in ball π (1 : ℤ), f (y + x) ∂μ ∂μ) = 0 := by
    rw [setIntegral_congr_fun hs (g := fun _ => (0 : ℂ))]
    · simp
    · intro x hx
      change (∫ y in ball π (1 : ℤ), f (y+x) ∂μ) = 0
      rw [setIntegral_congr_fun (ball_measurable _ _)
        (g := fun y => (ψ (a * x ^ 2) : ℂ) * (ψ ((2 * a * x) * y) : ℂ))]
      · rw [integral_const_mul, char_integral_zero (μ := μ) ψ
          (nontrivial_on_ball hπ ψ hψ' (hlin x hx.2)), mul_zero]
      · intro y hy
        have h := hψ _ (hsq y hy)
        dsimp [f]
        rw [show a * (y + x) ^ 2 = (a * x ^ 2 + 2 * a * x * y) + a * y ^ 2 by ring,
          psi_add, psi_add, h, Circle.coe_one, mul_one]
  rw [hz] at hav
  have hpos : (μ.real (ball π 1) : ℂ) ≠ 0 := by exact_mod_cast (ball_real_pos (μ := μ) hπ 1).ne'
  have h0 := (mul_eq_zero.mp hav.symm).resolve_left hpos
  have hi := gauss_integrable (π := π) (μ := μ) ψ hψC a i
  rw [setIntegral_sdiff (ball_measurable π j) hi (ball_antitone hπ hij)] at h0
  exact sub_eq_zero.mp h0

private lemma gauss_stabilizes [CharZero K] (hπ : (valuation K).IsUniformizer π)
    (ψ : AddChar K Circle) (hψC : Continuous ψ)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1)
    (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1) (n : ℕ) (z : 𝒪[K]ˣ) (m : ℕ)
    (hm : cutoff (K := K) + n ≤ m) :
    gaussian ψ μ π m (π ^ n * ((z : 𝒪[K]) : K)) =
      gaussian ψ μ π (cutoff (K := K) + n) (π ^ n * ((z : 𝒪[K]) : K)) := by
  rw [gauss_ball hπ, gauss_ball hπ]
  let a := π ^ n * ((z : 𝒪[K]) : K)
  have ha : valuation K a = valuation K π ^ (n : ℤ) := by
    simp [a, val_unit]
  have h2 : valuation K (2 : K) = valuation K π ^ (((cutoff (K := K) - 1 : ℕ) : ℤ)) := by
    rw [zpow_natCast]; exact two_order hπ
  refine gaussian_support hπ ψ hψC hψ hψ' (by omega) (by omega) ?_ ?_
  · intro y hy
    apply (memBallLt hπ _).1
    have hap : a ∈ ball π n := ha.le
    have hm' : a * y ^ 2 ∈ ball π ((n : ℤ) + (1+1)) := by
      rw [pow_two]
      exact ball_mul hπ hap (ball_mul hπ hy hy)
    exact ball_antitone hπ (by omega) hm'
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro hz; apply hx; simp [ball, hz]
    obtain ⟨k, hk⟩ := valuation_exists_exponent hπ hx0
    have hlt : k < -((cutoff (K := K) + n : ℕ) : ℤ) := by
      apply lt_of_not_ge
      intro hk'
      apply hx
      change valuation K x ≤ valuation K π ^ (-((cutoff (K := K) + n : ℕ) : ℤ))
      rw [hk, zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
      exact hk'
    change valuation K π ^ (-1 : ℤ) ≤ valuation K (2 * a * x)
    rw [map_mul, map_mul, hk, ha, h2, ← zpow_add₀ hπ.val_ne_zero, ← zpow_add₀ hπ.val_ne_zero,
      zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
    omega

-- Multiplying the reference integral by its conjugate reduces it to positive ball volumes.
private lemma gauss_ne_zero [CharZero K] (hπ : (valuation K).IsUniformizer π)
    (ψ : AddChar K Circle) (hc : Continuous ψ)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1)
    (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1) :
    gaussian ψ μ π (cutoff (K := K)) 1 ≠ 0 := by
  letI := localField_secondCountable hπ
  rw [gauss_ball hπ]
  let c : ℤ := cutoff (K := K)
  let B := ball π (-c)
  have hcm : 1 ≤ c := by unfold c cutoff; omega
  have h2 : valuation K (2 : K) = valuation K π ^ (c-1) := by
    have h : c-1 = ((cutoff (K := K)-1 : ℕ) : ℤ) := by dsimp [c] at *; omega
    rw [h, zpow_natCast]; exact two_order hπ
  letI : IsFiniteMeasure (μ.restrict B) := ⟨by
    simpa [Measure.restrict_apply_univ] using (ball_compact π (-c)).measure_lt_top (μ := μ)⟩
  let J : ℂ := ∫ y in B, (ψ (-y ^ 2) : ℂ) ∂μ
  have hCD : Continuous fun t : Circle => (t : ℂ) := continuous_subtype_val
  have hs : (∫ x in B, ∫ y in B, (ψ (x^2 - y^2) : ℂ) ∂μ ∂μ) =
      (∫ x in B, (ψ (x^2) : ℂ) ∂μ) * J := by
    simp_rw [sub_eq_add_neg, psi_add, integral_const_mul, integral_mul_const]; rfl
  have hswap :
      (∫ x in B, ∫ y in B, (ψ (x^2 - y^2) : ℂ) ∂μ ∂μ) =
      ∫ y in B, ∫ x in B, (ψ (x^2 - y^2) : ℂ) ∂μ ∂μ := by
    apply integral_integral_swap (f := fun x y => (ψ (x^2 - y^2) : ℂ))
    exact bounded_integrable (hCD.comp (hc.comp ((continuous_fst.pow 2).sub (continuous_snd.pow 2)))).measurable
      (fun _ => (Circle.norm_coe _).le)
  have hchange : (∫ y in B, ∫ x in B, (ψ (x^2 - y^2) : ℂ) ∂μ ∂μ) =
      ∫ y in B, ∫ u in B, (ψ (u^2 + (2*u)*y) : ℂ) ∂μ ∂μ := by
    apply setIntegral_congr_fun (ball_measurable π (-c))
    intro y hy
    change (∫ x in B, (ψ (x^2 - y^2) : ℂ) ∂μ) = _
    rw [← shift_integral (ball_measurable π (-c)) y (fun _ => ball_add_iff hy)
      (fun x => (ψ (x^2 - y^2) : ℂ))]
    apply setIntegral_congr_fun (ball_measurable π (-c))
    intro u _
    congr 2
    ring
  have hswap' : (∫ y in B, ∫ u in B, (ψ (u^2 + (2*u)*y) : ℂ) ∂μ ∂μ) =
      ∫ u in B, ∫ y in B, (ψ (u^2 + (2*u)*y) : ℂ) ∂μ ∂μ := by
    apply integral_integral_swap (f := fun y u => (ψ (u^2 + (2*u)*y) : ℂ))
    exact bounded_integrable (hCD.comp (hc.comp
      ((continuous_snd.pow 2).add ((continuous_const.mul continuous_snd).mul continuous_fst)))).measurable
      (fun _ => (Circle.norm_coe _).le)
  have hev : (∫ u in B, ∫ y in B, (ψ (u^2 + (2*u)*y) : ℂ) ∂μ ∂μ) =
      (μ.real B : ℂ) * (μ.real (ball π 2) : ℂ) := by
    classical
    have hsubset : ball π (2 : ℤ) ⊆ B := ball_antitone hπ (by omega)
    rw [setIntegral_congr_fun (ball_measurable π (-c))
      (g := (ball π 2).indicator (fun _ => (μ.real B : ℂ)))]
    · rw [integral_indicator (ball_measurable π 2), Measure.restrict_restrict (ball_measurable π 2),
        inter_eq_left.mpr hsubset, integral_const, measureReal_restrict_apply MeasurableSet.univ,
        univ_inter, Complex.real_smul, mul_comm]
    · intro u _
      change (∫ y in B, (ψ (u^2 + (2*u)*y) : ℂ) ∂μ) = _
      simp_rw [psi_add, integral_const_mul]
      by_cases hu : u ∈ ball π (2 : ℤ)
      · rw [Set.indicator_of_mem hu]
        have hsq : u^2 ∈ ball π (1 : ℤ) := by
          rw [pow_two]
          exact ball_antitone hπ (by norm_num : (1 : ℤ) ≤ 2+2) (ball_mul hπ hu hu)
        have htwo : (2 : K) ∈ ball π (c-1) := h2.le
        rw [hψ _ ((memBallLt hπ _).1 hsq), Circle.coe_one, one_mul]
        apply char_integral_const (μ := μ) ψ
        intro y hy
        apply hψ _ ∘ (memBallLt hπ _).1
        have hsum : c - 1 + 2 + -c = (1 : ℤ) := by omega
        rw [← hsum]
        exact ball_mul hπ (ball_mul hπ htwo hu) hy
      · rw [Set.indicator_of_notMem hu]
        have hu0 : u ≠ 0 := by intro hz; apply hu; simp [ball, hz]
        obtain ⟨k, hk⟩ := valuation_exists_exponent hπ hu0
        have hlt : k < 2 := by
          apply lt_of_not_ge
          intro hge
          apply hu
          change valuation K u ≤ valuation K π ^ (2 : ℤ)
          rw [hk, zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
          exact hge
        have hp : valuation K π ^ (-(-c)) ≤ valuation K (2*u) := by
          rw [map_mul, h2, hk, ← zpow_add₀ hπ.val_ne_zero,
            zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
          omega
        rw [char_integral_zero (μ := μ) ψ (nontrivial_on_ball hπ ψ hψ' hp), mul_zero]
  rw [← hswap', ← hchange, ← hswap, hs] at hev
  change (∫ x in B, (ψ (1 * x^2) : ℂ) ∂μ) ≠ 0
  have hOne : (∫ x in B, (ψ (1 * x^2) : ℂ) ∂μ) = ∫ x in B, (ψ (x^2) : ℂ) ∂μ := by
    apply setIntegral_congr_fun (ball_measurable π (-c))
    intro x _
    exact congrArg (fun t : K => (ψ t : ℂ)) (one_mul _)
  intro hz
  rw [hOne] at hz
  rw [hz, zero_mul] at hev
  have hB : (μ.real B : ℂ) ≠ 0 := by exact_mod_cast (ball_real_pos (μ := μ) hπ (-c)).ne'
  have hB' : (μ.real (ball π 2) : ℂ) ≠ 0 := by exact_mod_cast (ball_real_pos (μ := μ) hπ 2).ne'
  exact (mul_ne_zero hB hB') hev.symm

private lemma ball_scale_iff (hπ : (valuation K).IsUniformizer π) (i j : ℤ) (x : K) :
    π ^ i * x ∈ ball π (i+j) ↔ x ∈ ball π j := by
  change valuation K (π ^ i * x) ≤ valuation K π ^ (i+j) ↔ valuation K x ≤ valuation K π ^ j
  rw [map_mul, map_zpow₀, zpow_add₀ hπ.val_ne_zero,
    mul_le_mul_iff_right₀ (zpow_pos hπ.val_pos _)]

private def rescaleInt (hπ : (valuation K).IsUniformizer π) {j : ℤ} {x : K}
    (hx : x ∈ ball π j) : 𝒪[K] :=
  ⟨π ^ (-j) * x, by
    have h := (ball_scale_iff hπ (-j) j x).2 hx
    apply ((valuation K).mem_integer_iff _).2
    simpa [ball] using h⟩

private lemma residue_eq_iff (x y : 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] x = IsLocalRing.residue 𝒪[K] y ↔
      valuation K ((x : K) - (y : K)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact (valuation K).mem_maximalIdeal_iff (a := x - y)

private noncomputable def residueLift (r : 𝓀[K]) : 𝒪[K] :=
  Function.surjInv (IsLocalRing.residue_surjective (R := 𝒪[K])) r

private lemma residue_residueLift (r : 𝓀[K]) :
    IsLocalRing.residue 𝒪[K] (residueLift r) = r :=
  Function.rightInverse_surjInv (IsLocalRing.residue_surjective (R := 𝒪[K])) r

-- A ball is the disjoint union of its residue cosets, each of equal measure.
private lemma add_residue_partition (hπ : (valuation K).IsUniformizer π) [Fintype 𝓀[K]]
    (i : ℤ) (f : K → ℂ) (g : 𝓀[K] → ℂ) (hf : IntegrableOn f (ball π i) μ)
    (hfg : ∀ x (hx : x ∈ ball π i), f x = g (IsLocalRing.residue 𝒪[K] (rescaleInt hπ hx))) :
    (∫ x in ball π i, f x ∂μ) = (μ.real (ball π (i+1)) : ℂ) * ∑ r, g r := by
  classical
  let c : 𝓀[K] → K := fun r => π ^ i * (residueLift r : K)
  let s : 𝓀[K] → Set K := fun r => (fun x => -c r + x) ⁻¹' (ball π (i+1))
  have hsc : ∀ r, c r ∈ ball π i := by
    intro r
    have h := (ball_scale_iff hπ i 0 (residueLift r : K)).2 (by simpa [ball] using ((valuation K).mem_integer_iff _).1 (residueLift r).2)
    simpa [c] using h
  have hsub : ∀ r, s r ⊆ ball π i := by
    intro r x hx
    have hadd := ball_add (hsc r) (ball_antitone hπ (by omega : i ≤ i+1) hx)
    simpa using hadd
  have heq : ∀ x (hx : x ∈ ball π i) r,
      x ∈ s r ↔ IsLocalRing.residue 𝒪[K] (rescaleInt hπ hx) = r := by
    intro x hx r
    have hr := residue_eq_iff (rescaleInt hπ hx) (residueLift r)
    rw [residue_residueLift r] at hr
    rw [hr, ← memBallLt hπ]
    have h := ball_scale_iff hπ i 1 ((rescaleInt hπ hx : K) - (residueLift r : K))
    rw [← h]
    have hm : π ^ i * ((rescaleInt hπ hx : K) - (residueLift r : K)) = -c r + x := by
      change π ^ i * (π ^ (-i) * x - (residueLift r : K)) = _
      rw [mul_sub, ← mul_assoc, ← zpow_add₀ hπ.ne_zero, add_neg_cancel, zpow_zero, one_mul]
      exact sub_eq_neg_add _ _
    rw [hm]
    rfl
  have hcov : (⋃ r, s r) = ball π i := by
    ext x
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨r, h⟩ => hsub r h, fun hx => ?_⟩
    exact ⟨_, (heq x hx _).2 rfl⟩
  have hdis : Pairwise (fun r r' => Disjoint (s r) (s r')) := by
    intro r r' hne
    apply Set.disjoint_left.2
    intro x hx hy
    exact hne (((heq x (hsub r hx) r).1 hx).symm.trans ((heq x (hsub r hx) r').1 hy))
  have hms : ∀ r, MeasurableSet (s r) := fun r =>
    (ball_measurable π (i+1)).preimage (measurable_const_add _)
  rw [← hcov, integral_iUnion_fintype hms hdis (fun r => hf.mono_set (hsub r)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [setIntegral_congr_fun (hms r) (g := fun _ => g r)]
  · rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter, Complex.real_smul]
    have hm : μ (s r) = μ (ball π (i+1)) := measure_preimage_add μ (-c r) _
    rw [show μ.real (s r) = μ.real (ball π (i+1)) from congrArg ENNReal.toReal hm]
  · intro x hx
    rw [hfg x (hsub r hx), (heq x (hsub r hx) r).1 hx]

private lemma ball_volume_step (hπ : (valuation K).IsUniformizer π) (i : ℤ) :
    μ.real (ball π i) = (Nat.card 𝓀[K] : ℝ) * μ.real (ball π (i+1)) := by
  classical
  letI := Fintype.ofFinite 𝓀[K]
  have hi : IntegrableOn (fun _ : K => (1 : ℂ)) (ball π i) μ :=
    integrableOn_const ((ball_compact π i).measure_lt_top (μ := μ)).ne
  have h := add_residue_partition hπ i (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) hi (by simp)
  simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    Complex.real_smul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, mul_comm] at h ⊢
  apply Complex.ofReal_injective
  push_cast
  simpa only [one_mul, mul_one] using h

private lemma ball_volume_shift (hπ : (valuation K).IsUniformizer π) (i : ℤ) (n : ℕ) :
    μ.real (ball π (i - (n : ℤ))) = (Nat.card 𝓀[K] : ℝ) ^ n * μ.real (ball π i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ball_volume_step (μ := μ) hπ (i - ((n + 1 : ℕ) : ℤ))]
    have h : i - ((n + 1 : ℕ) : ℤ) + 1 = i - (n : ℤ) := by omega
    rw [h, ih, pow_succ']
    ring

private noncomputable def resUnit : 𝒪[K]ˣ →* 𝓀[K]ˣ := Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom

private lemma resUnit_surj : Function.Surjective (resUnit (K := K)) := by
  intro r
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (r : 𝓀[K])
  have hu : IsUnit x := (IsLocalRing.residue_ne_zero_iff_isUnit x).1 (hx ▸ r.ne_zero)
  obtain ⟨u, rfl⟩ := hu
  exact ⟨u, Units.ext hx⟩

variable [MeasurableSpace 𝒪[K]ˣ] [BorelSpace 𝒪[K]ˣ]

local instance : MeasurableSpace 𝓀[K]ˣ := ⊤
local instance : MeasurableSingletonClass 𝓀[K]ˣ := ⟨by intro x; trivial⟩

private lemma coe_unit_cont : Continuous fun z : 𝒪[K]ˣ => ((z : 𝒪[K]) : K) :=
  continuous_subtype_val.comp Units.continuous_val

private lemma resUnit_measurable (hπ : (valuation K).IsUniformizer π) :
    Measurable (resUnit (K := K)) := by
  apply measurable_to_countable'
  intro r
  obtain ⟨u, rfl⟩ := resUnit_surj r
  have he : (resUnit (K := K)) ⁻¹' {resUnit u} =
      (fun z : 𝒪[K]ˣ => ((z : 𝒪[K]) : K) - ((u : 𝒪[K]) : K)) ⁻¹' (ball π 1) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    rw [memBallLt hπ, ← residue_eq_iff]
    exact Units.ext_iff
  rw [he]
  exact (ball_measurable π 1).preimage ((coe_unit_cont (K := K)).sub continuous_const).measurable

private lemma unit_average (hπ : (valuation K).IsUniformizer π) [Fintype 𝓀[K]ˣ]
    (ν : Measure 𝒪[K]ˣ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (g : 𝓀[K]ˣ → ℂ) :
    (∫ z, g (resUnit z) ∂ν) = (Fintype.card 𝓀[K]ˣ : ℂ)⁻¹ * ∑ r, g r := by
  classical
  let m := ν.map (resUnit (K := K))
  have hm := resUnit_measurable hπ
  letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hsingle : ∀ r : 𝓀[K]ˣ, m.real {r} = m.real {1} := by
    intro r
    obtain ⟨u, rfl⟩ := resUnit_surj r
    have he : (fun z => u * z) ⁻¹' ((resUnit (K := K)) ⁻¹' {resUnit u}) = resUnit ⁻¹' {1} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, map_mul, mul_eq_left]
    unfold Measure.real m
    rw [Measure.map_apply hm (measurableSet_singleton _), Measure.map_apply hm (measurableSet_singleton _),
      ← he, measure_preimage_mul ν u _]
  have hall (f : 𝓀[K]ˣ → ℂ) :
      (∫ z, f (resUnit z) ∂ν) = (m.real {1} : ℂ) * ∑ r, f r := by
    have hme : Measurable f := measurable_of_countable f
    rw [← integral_map hm.aemeasurable hme.aestronglyMeasurable,
      integral_fintype (Integrable.of_finite : Integrable f m), Finset.mul_sum]
    simp only [hsingle, Complex.real_smul]
  have h := hall (fun _ => (1 : ℂ))
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  rw [hall]
  have hne : (Fintype.card 𝓀[K]ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  exact (mul_left_cancel₀ hne (by rw [mul_comm _ (m.real {1} : ℂ), ← h, mul_inv_cancel₀ hne]))

private noncomputable def psiResidue (ψ : AddChar K Circle) : 𝓀[K] → Circle :=
  fun r => ψ (residueLift r : K)

private lemma psiResidue_apply (ψ : AddChar K Circle)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) (x : 𝒪[K]) :
    psiResidue ψ (IsLocalRing.residue 𝒪[K] x) = ψ (x : K) := by
  have h := (residue_eq_iff (residueLift (IsLocalRing.residue 𝒪[K] x)) x).1
    (residue_residueLift _)
  unfold psiResidue
  conv_lhs => rw [show (residueLift (IsLocalRing.residue 𝒪[K] x) : K) =
    ((residueLift (IsLocalRing.residue 𝒪[K] x) : K) - (x : K)) + (x : K) by ring]
  rw [ψ.map_add_eq_mul, hψ _ h, one_mul]

private lemma psiResidue_add (ψ : AddChar K Circle)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) :
    ∀ r s, psiResidue ψ (r+s) = psiResidue ψ r * psiResidue ψ s := by
  intro r s
  have h := psiResidue_apply ψ hψ (residueLift r + residueLift s)
  rwa [map_add, residue_residueLift, residue_residueLift, Subring.coe_add, ψ.map_add_eq_mul] at h

private lemma psiResidue_ne_one (ψ : AddChar K Circle)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1) :
    ∃ r, psiResidue ψ r ≠ 1 := by
  obtain ⟨x, hx, hh⟩ := hψ'
  let a : 𝒪[K] := ⟨x, ((valuation K).mem_integer_iff _).2 (by simpa [ball] using hx)⟩
  exact ⟨IsLocalRing.residue 𝒪[K] a, psiResidue_apply ψ hψ a ▸ hh⟩

private lemma avg_integralCoeff (hπ : (valuation K).IsUniformizer π) [Fintype 𝓀[K]ˣ]
    (ν : Measure 𝒪[K]ˣ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (ψ : AddChar K Circle) (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1)
    (τ : 𝓀[K]ˣ →* Circle) (a : 𝒪[K]) :
    (∫ z, (ψ ((a : K) * ((z : 𝒪[K]) : K)) : ℂ) * (τ (resUnit z) : ℂ) ∂ν) =
      (Fintype.card 𝓀[K]ˣ : ℂ)⁻¹ * ∑ r : 𝓀[K]ˣ, (psiResidue ψ (IsLocalRing.residue 𝒪[K] a * (r : 𝓀[K])) : ℂ) * (τ r : ℂ) := by
  rw [← unit_average hπ ν]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [show IsLocalRing.residue 𝒪[K] a * (resUnit z : 𝓀[K]) =
      IsLocalRing.residue 𝒪[K] (a * z) from (map_mul _ _ _).symm,
    psiResidue_apply ψ hψ]
  rfl

private lemma avg_nonintegralCoeff (hπ : (valuation K).IsUniformizer π)
    (μ : Measure K) [μ.IsAddHaarMeasure] (ν : Measure 𝒪[K]ˣ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (ψ : AddChar K Circle) (hc : Continuous ψ)
    (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1)
    (τ : 𝓀[K]ˣ →* Circle) {a : K} (ha : 1 < valuation K a) :
    (∫ z, (ψ (a * ((z : 𝒪[K]) : K)) : ℂ) * (τ (resUnit z) : ℂ) ∂ν) = 0 := by
  letI := localField_secondCountable hπ
  letI : IsFiniteMeasure (μ.restrict (ball π 1)) := ⟨by
    simpa [Measure.restrict_apply_univ] using (ball_compact π 1).measure_lt_top (μ := μ)⟩
  let w : 𝒪[K]ˣ → ℂ := fun z => (τ (resUnit z) : ℂ)
  let f : 𝒪[K]ˣ → K → ℂ := fun z y => (ψ (a * ((z : 𝒪[K]) : K) * (1+y)) : ℂ) * w z
  have hw : Measurable w := (measurable_of_countable (fun r : 𝓀[K]ˣ => (τ r : ℂ))).comp (resUnit_measurable hπ)
  have hCD : Continuous fun t : Circle => (t : ℂ) := continuous_subtype_val
  have hf : Integrable (Function.uncurry f) (ν.prod (μ.restrict (ball π 1))) := by
    apply bounded_integrable
    · have hco : Measurable (fun p : 𝒪[K]ˣ × K => ((p.1 : 𝒪[K]) : K)) :=
        (coe_unit_cont (K := K)).measurable.comp measurable_fst
      change Measurable fun p : 𝒪[K]ˣ × K => (ψ (a * ((p.1 : 𝒪[K]) : K) * (1+p.2)) : ℂ) * w p.1
      exact ((hCD.comp hc).measurable.comp ((measurable_const.mul hco).mul
        (measurable_const.add measurable_snd))).mul (hw.comp measurable_fst)
    · intro p
      change ‖(ψ _ : ℂ) * (τ (resUnit p.1) : ℂ)‖ ≤ 1
      simp [norm_mul, Circle.norm_coe]
  have hv : ∀ z : 𝒪[K]ˣ, valuation K π ^ (-1 : ℤ) ≤ valuation K (a * ((z : 𝒪[K]) : K)) := by
    intro z
    have ha0 : a ≠ 0 := by rintro rfl; simpa using ha
    obtain ⟨k, hk⟩ := valuation_exists_exponent hπ ha0
    have hneg : k < 0 := (one_lt_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one).1 (hk ▸ ha)
    rw [map_mul, val_unit, mul_one, hk, zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
    omega
  have hz : (∫ z, ∫ y in ball π 1, f z y ∂μ ∂ν) = 0 := by
    suffices h : ∀ z, (∫ y in ball π 1, f z y ∂μ) = 0 by simp [h]
    intro z
    change (∫ y in ball π 1, (ψ (a * ((z : 𝒪[K]) : K) * (1+y)) : ℂ) * w z ∂μ) = 0
    simp_rw [mul_add, mul_one, psi_add, integral_mul_const, integral_const_mul]
    rw [char_integral_zero (μ := μ) ψ (nontrivial_on_ball hπ ψ hψ' (hv z)), mul_zero, zero_mul]
  rw [integral_integral_swap hf] at hz
  let I : ℂ := ∫ z, (ψ (a * ((z : 𝒪[K]) : K)) : ℂ) * w z ∂ν
  have hav : (∫ y in ball π 1, ∫ z, f z y ∂ν ∂μ) = (μ.real (ball π 1) : ℂ) * I := by
    rw [setIntegral_congr_fun (ball_measurable π 1) (g := fun _ => I)]
    · rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter, Complex.real_smul]
    · intro y hy
      let y₀ : 𝒪[K] := ⟨y, ((valuation K).mem_integer_iff _).2 ((memBallLt hπ y).1 hy).le⟩
      have hyres : IsLocalRing.residue 𝒪[K] y₀ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (valuation K).mem_maximalIdeal_iff (a := y₀) |>.2 ((memBallLt hπ y).1 hy)
      have hu : IsUnit (1 + y₀) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by simp [hyres])
      let u := hu.unit
      have huv : (u : 𝒪[K]) = 1+y₀ := hu.unit_spec
      have hur : resUnit u = 1 := Units.ext (by change IsLocalRing.residue 𝒪[K] (u : 𝒪[K]) = 1; simp [huv, hyres])
      change (∫ z, f z y ∂ν) = I
      calc
        (∫ z, f z y ∂ν) = ∫ z, (ψ (a * (((u*z : 𝒪[K]ˣ) : 𝒪[K]) : K)) : ℂ) * w (u*z) ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with z
          have hwuz : w (u*z) = w z := by simp [w, map_mul, hur]
          unfold f
          rw [hwuz]
          congr 1
          apply congrArg (fun x : K => (ψ x : ℂ))
          change a * ((z : 𝒪[K]) : K) * (1+y) = a * (((u*z : 𝒪[K]ˣ) : 𝒪[K]) : K)
          rw [Units.val_mul, huv, Subring.coe_mul, Subring.coe_add, Subring.coe_one]
          simp only [y₀, Subtype.coe_mk]
          ring
        _ = I := integral_mul_left_eq_self (fun z : 𝒪[K]ˣ => (ψ (a * ((z : 𝒪[K]) : K)) : ℂ) * w z) u
  rw [hz] at hav
  have hpos : (μ.real (ball π 1) : ℂ) ≠ 0 := by exact_mod_cast (ball_real_pos (μ := μ) hπ 1).ne'
  exact (mul_eq_zero.mp hav.symm).resolve_left hpos

private noncomputable def meanCoeff (ψ : AddChar K Circle) (ν : Measure 𝒪[K]ˣ)
    (τ : 𝓀[K]ˣ →* Circle) (a : K) : ℂ :=
  ∫ z, (ψ (a * ((z : 𝒪[K]) : K)) : ℂ) * (τ (resUnit z) : ℂ) ∂ν

-- Averaging the twist first reduces the Gaussian to one inner ball.
private lemma averaged_gauss (hπ : (valuation K).IsUniformizer π)
    (ν : Measure 𝒪[K]ˣ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (ψ : AddChar K Circle) (hc : Continuous ψ) (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1)
    (τ : 𝓀[K]ˣ →* Circle) (k r m : ℕ) (hr : r ≤ 1) (hm : k ≤ m) :
    (∫ z, gaussian ψ μ π m (π ^ (2*k+r) * ((z : 𝒪[K]) : K)) * (τ (resUnit z) : ℂ) ∂ν) =
      ∫ x in ball π (-(k : ℤ)), meanCoeff ψ ν τ (π ^ (2*k+r) * x^2) ∂μ := by
  letI := localField_secondCountable hπ
  let B := ball π (-(m : ℤ))
  letI : IsFiniteMeasure (μ.restrict B) := ⟨by
    simpa [Measure.restrict_apply_univ] using (ball_compact π (-(m : ℤ))).measure_lt_top (μ := μ)⟩
  let a : K → K := fun x => π ^ (2*k+r) * x^2
  let f : 𝒪[K]ˣ → K → ℂ := fun z x => (ψ (a x * ((z : 𝒪[K]) : K)) : ℂ) * (τ (resUnit z) : ℂ)
  have hCD : Continuous fun t : Circle => (t : ℂ) := continuous_subtype_val
  have hf : Integrable (Function.uncurry f) (ν.prod (μ.restrict B)) := by
    apply bounded_integrable
    · have hz : Measurable (fun p : 𝒪[K]ˣ × K => ((p.1 : 𝒪[K]) : K)) :=
        (coe_unit_cont (K := K)).measurable.comp measurable_fst
      have hw : Measurable (fun z : 𝒪[K]ˣ => (τ (resUnit z) : ℂ)) :=
        (measurable_of_countable (fun r : 𝓀[K]ˣ => (τ r : ℂ))).comp (resUnit_measurable hπ)
      have ha : Measurable a := (continuous_const.mul (continuous_id.pow 2)).measurable
      exact ((hCD.comp hc).measurable.comp ((ha.comp measurable_snd).mul hz)).mul
        (hw.comp measurable_fst)
    · intro p
      change ‖(ψ _ : ℂ) * (τ _ : ℂ)‖ ≤ 1
      simp [norm_mul, Circle.norm_coe]
  have hav : (∫ z, gaussian ψ μ π m (π ^ (2*k+r) * ((z : 𝒪[K]) : K)) *
      (τ (resUnit z) : ℂ) ∂ν) = ∫ z, ∫ x in B, f z x ∂μ ∂ν := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [gauss_ball hπ, ← integral_mul_const]
    apply setIntegral_congr_fun (ball_measurable π (-(m : ℤ)))
    intro x _
    have he : (π ^ (2*k+r) * ((z : 𝒪[K]) : K)) * x^2 = a x * ((z : 𝒪[K]) : K) := by dsimp [a]; ring
    dsimp [f]
    rw [he]
  rw [hav, integral_integral_swap hf]
  change (∫ x in B, meanCoeff ψ ν τ (a x) ∂μ) = _
  have hsub : ball π (-(k : ℤ)) ⊆ B := ball_antitone hπ (by omega)
  have hi : IntegrableOn (fun x => meanCoeff ψ ν τ (a x)) B μ := hf.integral_prod_right
  have h0 : (∫ x in B \ ball π (-(k : ℤ)), meanCoeff ψ ν τ (a x) ∂μ) = 0 := by
    rw [setIntegral_congr_fun ((ball_measurable π _).diff (ball_measurable π _)) (g := fun _ => (0 : ℂ))]
    · simp
    · intro x hx
      apply avg_nonintegralCoeff hπ μ ν ψ hc hψ' τ
      have hx0 : x ≠ 0 := by intro hz; apply hx.2; simp [ball, hz]
      obtain ⟨j, hj⟩ := valuation_exists_exponent hπ hx0
      have hj' : j < -(k : ℤ) := by
        apply lt_of_not_ge
        intro h
        apply hx.2
        change valuation K x ≤ valuation K π ^ (-(k : ℤ))
        rw [hj, zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
        exact h
      change 1 < valuation K (π ^ (2*k+r) * x^2)
      rw [map_mul, map_pow, map_pow, hj, ← zpow_natCast (valuation K π) (2*k+r),
        ← zpow_natCast (valuation K π ^ j) 2, ← zpow_mul, ← zpow_add₀ hπ.val_ne_zero,
        one_lt_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
      omega
  exact sub_eq_zero.mp ((setIntegral_sdiff (ball_measurable π _) hi hsub).symm.trans h0)

private lemma integral_arg_even (π x : K) (k : ℕ) :
    π ^ (2*k) * x^2 = (π^k*x)^2 := by rw [Nat.mul_comm 2 k, pow_mul, mul_pow]

private lemma integral_arg_odd (π x : K) (k : ℕ) :
    π ^ (2*k+1) * x^2 = π * (π^k*x)^2 := by
  rw [pow_succ', mul_assoc, integral_arg_even]

private noncomputable def weightedIntegral (ψ : AddChar K Circle) (μ : Measure K)
    (ν : Measure 𝒪[K]ˣ) (π : K) (τ : 𝓀[K]ˣ →* Circle) (n : ℕ) : ℂ :=
  ∫ z, normalizedIndex ψ μ π n z * (τ (resUnit z) : ℂ) ∂ν

private lemma weightedIntegral_unfold (ψ : AddChar K Circle) (μ : Measure K)
    (ν : Measure 𝒪[K]ˣ) (π : K) (τ : 𝓀[K]ˣ →* Circle) (n : ℕ) :
    weightedIntegral ψ μ ν π τ n = ((Real.sqrt (Nat.card 𝓀[K]) : ℂ) ^ n)⁻¹ *
      (gaussian ψ μ π (cutoff (K := K)) 1)⁻¹ *
      ∫ z, gaussian ψ μ π (cutoff (K := K)+n) (π^n * ((z : 𝒪[K]) : K)) * (τ (resUnit z) : ℂ) ∂ν := by
  unfold weightedIntegral normalizedIndex
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [div_eq_mul_inv]
  ring

private lemma sqrt_q_sq : (Real.sqrt (Nat.card 𝓀[K]) : ℂ) ^ 2 = (Nat.card 𝓀[K] : ℂ) := by
  norm_cast
  exact Real.sq_sqrt (by positivity)

private lemma calc_even (hπ : (valuation K).IsUniformizer π)
    (ν : Measure 𝒪[K]ˣ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    [Fintype 𝓀[K]] [Fintype 𝓀[K]ˣ] (ψ : AddChar K Circle) (hc : Continuous ψ)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1)
    (τ : 𝓀[K]ˣ →* Circle) (k : ℕ) :
    weightedIntegral ψ μ ν π τ (2*k) =
      ((μ.real (ball π 1) : ℂ) / gaussian ψ μ π (cutoff (K := K)) 1) *
      (Fintype.card 𝓀[K]ˣ : ℂ)⁻¹ *
      ∑ r : 𝓀[K], ∑ u : 𝓀[K]ˣ, (psiResidue ψ (r^2 * (u : 𝓀[K])) : ℂ) * (τ u : ℂ) := by
  rw [weightedIntegral_unfold, show 2*k = 2*k+0 by omega,
    averaged_gauss hπ ν ψ hc hψ' τ k 0 _ (by omega) (by omega)]
  letI := localField_secondCountable hπ
  let f : K → ℂ := fun x => meanCoeff ψ ν τ (π^(2*k+0)*x^2)
  let g : 𝓀[K] → ℂ := fun r => (Fintype.card 𝓀[K]ˣ : ℂ)⁻¹ *
    ∑ u : 𝓀[K]ˣ, (psiResidue ψ (r^2 * (u : 𝓀[K])) : ℂ) * (τ u : ℂ)
  have hi : IntegrableOn f (ball π (-(k : ℤ))) μ := by
    letI : IsFiniteMeasure (μ.restrict (ball π (-(k : ℤ)))) := ⟨by
      simpa [Measure.restrict_apply_univ] using (ball_compact π (-(k : ℤ))).measure_lt_top (μ := μ)⟩
    apply Integrable.integral_prod_right (f := fun p : 𝒪[K]ˣ × K =>
      (ψ ((π^(2*k+0)*p.2^2) * ((p.1 : 𝒪[K]) : K)) : ℂ) * (τ (resUnit p.1) : ℂ))
    apply bounded_integrable
    · have hz : Measurable (fun p : 𝒪[K]ˣ × K => ((p.1 : 𝒪[K]) : K)) :=
        (coe_unit_cont (K := K)).measurable.comp measurable_fst
      have hw : Measurable (fun z : 𝒪[K]ˣ => (τ (resUnit z) : ℂ)) :=
        (measurable_of_countable (fun r : 𝓀[K]ˣ => (τ r : ℂ))).comp (resUnit_measurable hπ)
      have hCD : Continuous fun u : Circle => (u : ℂ) := continuous_subtype_val
      exact ((hCD.comp hc).measurable.comp (((measurable_const.mul (measurable_snd.pow_const 2))).mul hz)).mul
        (hw.comp measurable_fst)
    · intro p
      simp only [norm_mul, Circle.norm_coe, mul_one, le_refl]
  have he := add_residue_partition hπ (-(k : ℤ)) f g hi (by
    intro x hx
    have ha : (rescaleInt hπ hx : K) = π ^ k * x := by
      change π ^ (-(-(k : ℤ))) * x = _
      simp
    have hb : π^(2*k+0)*x^2 = (((rescaleInt hπ hx)^2 : 𝒪[K]) : K) := by
      rw [Nat.add_zero, integral_arg_even, Subring.coe_pow, ha]
    dsimp [f, g, meanCoeff]
    rw [show π^(2*k)*x^2 = _ from by simpa only [Nat.add_zero] using hb,
      avg_integralCoeff hπ ν ψ hψ, map_pow])
  change _ * _ * (∫ x in ball π (-(k : ℤ)), f x ∂μ) = _
  rw [he, ← Finset.mul_sum, show -(k : ℤ) + 1 = 1 - k by omega, ball_volume_shift hπ 1]
  simp only [Nat.add_zero, pow_mul, sqrt_q_sq (K := K), Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    div_eq_mul_inv]
  have hne : (Nat.card 𝓀[K] : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.card_pos.ne'))
  field_simp

private lemma calc_odd (hπ : (valuation K).IsUniformizer π)
    (ν : Measure 𝒪[K]ˣ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    [Fintype 𝓀[K]ˣ] (ψ : AddChar K Circle) (hc : Continuous ψ)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1)
    (τ : 𝓀[K]ˣ →* Circle) (k : ℕ) :
    weightedIntegral ψ μ ν π τ (2*k+1) = oddValue ψ μ π *
      ((Fintype.card 𝓀[K]ˣ : ℂ)⁻¹ * ∑ u : 𝓀[K]ˣ, (τ u : ℂ)) := by
  rw [weightedIntegral_unfold, averaged_gauss hπ ν ψ hc hψ' τ k 1 _ (by omega) (by omega)]
  let D : ℂ := (Fintype.card 𝓀[K]ˣ : ℂ)⁻¹ * ∑ u : 𝓀[K]ˣ, (τ u : ℂ)
  rw [setIntegral_congr_fun (ball_measurable π (-(k : ℤ))) (g := fun _ => D)]
  · rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter, Complex.real_smul]
    unfold oddValue
    change _ * _ * ((μ.real (ball π (-(k : ℤ))) : ℂ) * D) =
      (μ.real (ball π 0) : ℂ) / (_ * _) * D
    rw [show -(k : ℤ) = 0-k by omega, ball_volume_shift hπ 0, pow_succ, pow_mul, sqrt_q_sq (K := K)]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_mul_inv]
    have hne : (Nat.card 𝓀[K] : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    field_simp
  · intro x hx
    change meanCoeff ψ ν τ (π ^ (2*k+1) * x^2) = D
    have hx' : π ^ k * x ∈ ball π 0 := by
      have hx' := (ball_scale_iff hπ (k : ℤ) (-(k : ℤ)) x).2 hx
      simpa using hx'
    have hπb : π ∈ ball π 1 := by simp [ball]
    have hy : π * (π^k*x)^2 ∈ ball π 1 := by
      have hy := ball_mul hπ hπb (ball_mul hπ hx' hx')
      simpa [pow_two] using hy
    have hψa (z : 𝒪[K]ˣ) : ψ ((π ^ (2*k+1) * x^2) * ((z : 𝒪[K]) : K)) = 1 := by
      apply hψ _
      rw [integral_arg_odd, map_mul, val_unit, mul_one]
      exact (memBallLt hπ _).1 hy
    unfold meanCoeff D
    simp_rw [hψa, Circle.coe_one, one_mul]
    exact unit_average hπ ν (fun u : 𝓀[K]ˣ => (τ u : ℂ))

end Integration

-- The remaining Gauss sums are over the residue field.
section FiniteField

variable {F : Type} [Field F] [Fintype F] [Fintype Fˣ]

private lemma sum_with_units (f : F → ℂ) : (∑ x, f x) = f 0 + ∑ u : Fˣ, f u := by
  classical
  let e : Fˣ ≃ {x : F // x ≠ 0} :=
    ⟨fun u => ⟨u, u.ne_zero⟩, fun x => Units.mk0 x x.2,
      fun u => Units.ext rfl, fun x => Subtype.ext rfl⟩
  let E := (Equiv.optionCongr e).trans (Equiv.optionSubtypeNe (0 : F))
  have hh : (∑ x, f (E x)) = (∑ x, f x) := Fintype.sum_equiv E _ _ (fun _ => rfl)
  rw [← hh, Fintype.sum_option]
  rfl

private lemma circle_neq_one {u : Circle} (h : u ≠ 1) : (u : ℂ) ≠ 1 := by
  intro he
  exact h (Subtype.val_injective (by simpa using he))

private lemma sum_twist_zero (τ : Fˣ →* Circle) (hτ : τ ≠ 1) :
    ∑ u : Fˣ, (τ u : ℂ) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, τ v ≠ 1 := by
    by_contra! h
    exact hτ (MonoidHom.ext (fun v => by simpa using h v))
  let S : ℂ := ∑ u : Fˣ, (τ u : ℂ)
  have he : (τ v : ℂ) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun u => by simp [map_mul, Circle.coe_mul])
  have hzero : ((τ v : ℂ) - 1) * S = 0 := by rw [sub_mul, he, one_mul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (circle_neq_one hv))

private noncomputable def rowSum (β : AddChar F ℂ) (τ : Fˣ →* Circle) (r : F) : ℂ :=
  ∑ u : Fˣ, β (r^2 * (u : F)) * (τ u : ℂ)

private lemma row_scale (β : AddChar F ℂ) (τ : Fˣ →* Circle) (r : F) (v : Fˣ) :
    (τ v : ℂ)^2 * rowSum β τ ((v : F)*r) = rowSum β τ r := by
  unfold rowSum
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft (v^2))
  intro u
  change (τ v : ℂ)^2 * (β (((v : F)*r)^2 * (u : F)) * (τ u : ℂ)) =
    β (r^2 * ((v^2*u : Fˣ) : F)) * (τ (v^2*u) : ℂ)
  simp only [τ.map_mul, τ.map_pow, Circle.coe_mul, Circle.coe_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [show ((v : F)*r)^2 * (u : F) = r^2 * ((v : F)^2 * (u : F)) by ring]
  ring

private lemma double_sum_nonquadratic (β : AddChar F ℂ) (τ : Fˣ →* Circle)
    (hτ : ∃ v, τ v ^ 2 ≠ 1) : ∑ r : F, rowSum β τ r = 0 := by
  obtain ⟨v, hv⟩ := hτ
  let S := ∑ r : F, rowSum β τ r
  have he : (τ v : ℂ)^2 * S = S := by
    have hE : (∑ r : F, rowSum β τ ((v : F)*r)) = S :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (v : F) v.ne_zero) _ _ (fun _ => rfl)
    calc
      (τ v : ℂ)^2 * S = (τ v : ℂ)^2 * ∑ r : F, rowSum β τ ((v : F)*r) := by rw [hE]
      _ = S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun r _ => row_scale β τ r v)
  have hzero : ((τ v : ℂ)^2-1)*S = 0 := by rw [sub_mul, he, one_mul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr (by simpa only [Circle.coe_pow] using circle_neq_one hv))

private lemma double_sum_trivial (β : AddChar F ℂ) (hβ : β ≠ 1) :
    ∑ r : F, rowSum β 1 r = 0 := by
  classical
  have htotal : ∑ r : F, β r = 0 := AddChar.sum_eq_zero_of_ne_one hβ
  have hG : rowSum β 1 1 = -1 := by
    rw [sum_with_units] at htotal
    simp only [AddChar.map_zero_eq_one] at htotal
    unfold rowSum
    simp only [one_pow, one_mul, MonoidHom.one_apply, Circle.coe_one, mul_one]
    linear_combination htotal
  rw [sum_with_units]
  have hzero : rowSum β 1 0 = (Fintype.card Fˣ : ℂ) := by
    simp [rowSum, AddChar.map_zero_eq_one]
  have hu (u : Fˣ) : rowSum β 1 (u : F) = -1 := by
    have h := row_scale β (1 : Fˣ →* Circle) 1 u
    simpa [hG, Circle.coe_one] using h
  rw [hzero]
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma cyclic_square_hom_unique {A : Type} [Group A] [IsCyclic A]
    (φ χ : A →* ℂˣ) (hφ : φ ≠ 1) (hχ : χ ≠ 1)
    (hφ₂ : ∀ u, (φ u : ℂ)^2 = 1) (hχ₂ : ∀ u, (χ u : ℂ)^2 = 1) : φ = χ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  have hgen (θ : A →* ℂˣ) (hn : θ ≠ 1) : (θ g : ℂ) ≠ 1 := by
    intro h
    have he : θ g = 1 := Units.ext h
    apply hn
    ext u
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
    simp [he]
  have hgenEq : φ g = χ g := by
    apply Units.ext
    exact ((sq_eq_one_iff.1 (hφ₂ g)).resolve_left (hgen φ hφ)).trans
      (((sq_eq_one_iff.1 (hχ₂ g)).resolve_left (hgen χ hχ)).symm)
  apply MonoidHom.ext
  intro u
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
  rw [map_zpow, map_zpow, hgenEq]

private lemma quadratic_twist_value [DecidableEq F] (τ : Fˣ →* Circle) (hτ : τ ≠ 1)
    (hτ₂ : ∀ u, τ u ^ 2 = 1) (hF : ringChar F ≠ 2) (u : Fˣ) :
    (τ u : ℂ) = (quadraticChar F (u : F) : ℂ) := by
  let φ := Circle.toUnits.comp τ
  let χ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (quadraticChar F).toUnitHom
  have hφ : φ ≠ 1 := by
    intro h
    apply hτ
    apply MonoidHom.ext
    intro a
    have e := congrArg (fun f : Fˣ →* ℂˣ => (f a : ℂ)) h
    apply Subtype.val_injective
    simpa [φ] using e
  have hχ : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := F) hF
    intro h
    have e := congrArg (fun f : Fˣ →* ℂˣ => (f a : ℂ)) h
    change (quadraticChar F (a : F) : ℂ) = 1 at e
    norm_num [ha] at e
  have hφ₂ : ∀ a, (φ a : ℂ)^2 = 1 := by
    intro a
    simpa only [φ, MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0,
      Circle.coe_pow, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) (hτ₂ a)
  have hχ₂ : ∀ a, (χ a : ℂ)^2 = 1 := by
    intro a
    change (quadraticChar F (a : F) : ℂ)^2 = 1
    exact_mod_cast (quadraticChar_sq_one (F := F) a.ne_zero)
  have h := cyclic_square_hom_unique φ χ hφ hχ hφ₂ hχ₂
  exact congrArg (fun f : Fˣ →* ℂˣ => (f u : ℂ)) h

private lemma square_gauss_sum (β : AddChar F ℂ) (hβ : β ≠ 1)
    (τ : Fˣ →* Circle) (hτ : τ ≠ 1) (hτ₂ : ∀ u, τ u ^ 2 = 1) (hF : ringChar F ≠ 2) :
    (∑ r : F, β (r^2)) = rowSum β τ 1 := by
  classical
  have hquad : (∑ r : F, β (r^2)) = ∑ a : F, ((quadraticChar F a : ℂ) + 1) * β a := by
    rw [← Finset.sum_fiberwise' Finset.univ (fun r : F => r^2) (fun a => β a)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (by simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hF a)
  rw [hquad]
  simp_rw [add_mul, one_mul]
  rw [Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hβ, add_zero, sum_with_units]
  simp only [MulChar.map_zero, Int.cast_zero, zero_mul, zero_add, rowSum, one_pow, one_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [quadratic_twist_value τ hτ hτ₂ hF u, mul_comm]

private lemma double_sum_quadratic (β : AddChar F ℂ) (hβ : β ≠ 1)
    (τ : Fˣ →* Circle) (hτ : τ ≠ 1) (hτ₂ : ∀ u, τ u ^ 2 = 1) (hF : ringChar F ≠ 2) :
    (∑ r : F, rowSum β τ r) = (Fintype.card Fˣ : ℂ) * ∑ r : F, β (r^2) := by
  classical
  rw [sum_with_units]
  have hzero : rowSum β τ 0 = 0 := by
    simpa only [rowSum, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, AddChar.map_zero_eq_one,
      one_mul] using sum_twist_zero τ hτ
  have hu (u : Fˣ) : rowSum β τ (u : F) = rowSum β τ 1 := by
    have h := congrArg (fun v : Circle => (v : ℂ)) (hτ₂ u)
    simp only [Circle.coe_pow, Circle.coe_one] at h
    simpa only [h, one_mul, mul_one] using row_scale β τ 1 u
  simp only [hzero, zero_add, hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [square_gauss_sum β hβ τ hτ hτ₂ hF]

end FiniteField

section Solution

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace 𝒪[K]ˣ] [BorelSpace 𝒪[K]ˣ]
  {π : K} {μ : Measure K} [μ.IsAddHaarMeasure]

private noncomputable def residueChar (ψ : AddChar K Circle)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) : AddChar 𝓀[K] ℂ where
  toFun r := (psiResidue ψ r : ℂ)
  map_zero_eq_one' := by
    have h := psiResidue_apply ψ hψ (0 : 𝒪[K])
    simpa [AddChar.map_zero_eq_one] using congrArg (fun z : Circle => (z : ℂ)) h
  map_add_eq_mul' := fun r s => by rw [psiResidue_add ψ hψ, Circle.coe_mul]

private lemma residueChar_ne_one (ψ : AddChar K Circle)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1) :
    residueChar ψ hψ ≠ 1 := by
  obtain ⟨r, hr⟩ := psiResidue_ne_one ψ hψ hψ'
  intro h
  exact circle_neq_one hr (congrArg (fun f : AddChar 𝓀[K] ℂ => f r) h)

private lemma reference_gauss (hπ : (valuation K).IsUniformizer π)
    [Fintype 𝓀[K]] (ψ : AddChar K Circle) (hc : Continuous ψ)
    (hψ : ∀ x : K, valuation K x < 1 → ψ x = 1) (hψ' : ∃ x ∈ ball π 0, ψ x ≠ 1)
    (h2 : (2 : 𝓀[K]) ≠ 0) :
    gaussian ψ μ π (cutoff (K := K)) 1 =
      (μ.real (ball π 1) : ℂ) * ∑ r : 𝓀[K], residueChar ψ hψ (r^2) := by
  have h2val : valuation K (2 : K) = 1 := by
    have hu : IsUnit (2 : 𝒪[K]) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
      rwa [map_ofNat]
    have h := Valuation.Integers.one_of_isUnit (Valuation.integer.integers (valuation K)) hu
    change valuation K ((𝒪[K]).subtype 2) = 1 at h
    rwa [map_ofNat] at h
  rw [gauss_ball hπ]
  have hS := gaussian_support (a := (1 : K)) (i := -((cutoff (K := K) : ℕ) : ℤ)) (j := 0)
    (μ := μ) hπ ψ hc hψ hψ' (by omega) (by omega) (by
      intro y hy
      apply (memBallLt hπ _).1
      simp only [one_mul, pow_two]
      exact ball_antitone hπ (by norm_num : (1 : ℤ) ≤ 1+1) (ball_mul hπ hy hy)) (by
      intro x hx
      have hx' : 1 < valuation K x := lt_of_not_ge (by simpa [ball] using hx)
      have hx0 : x ≠ 0 := by intro he; simp [he] at hx'
      obtain ⟨j, hj⟩ := valuation_exists_exponent hπ hx0
      have hj' : j < 0 := (one_lt_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one).1 (hj ▸ hx')
      rw [mul_one, map_mul, h2val, one_mul, hj, zpow_le_zpow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
      omega)
  rw [hS]
  apply add_residue_partition hπ 0 (fun x => (ψ (1*x^2) : ℂ)) (fun r => residueChar ψ hψ (r^2))
    (gauss_integrable ψ hc 1 0)
  intro x hx
  have h := psiResidue_apply ψ hψ ((rescaleInt hπ hx)^2)
  simp only [map_pow] at h
  have hcast : (rescaleInt hπ hx : K) = x := by
    change π ^ (-(0 : ℤ)) * x = x
    simp
  change (ψ (1*x^2) : ℂ) = (psiResidue ψ (IsLocalRing.residue 𝒪[K] (rescaleInt hπ hx)^2) : ℂ)
  have ht := congrArg (fun t : Circle => (t : ℂ)) h.symm
  have he : ((((rescaleInt hπ hx)^2 : 𝒪[K]) : K)) = x^2 := by
    rw [Subring.coe_pow, hcast]
  change (ψ (((rescaleInt hπ hx)^2 : 𝒪[K]) : K) : ℂ) = _ at ht
  rw [he] at ht
  exact (congrArg (fun t : K => (ψ t : ℂ)) (one_mul _)).trans ht

end Solution

end OMA.S_mo_187236

open OMA.S_mo_187236 MeasureTheory ValuativeRel
open scoped ValuativeRel

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_187236.main := by
  classical
  intro K _ _ _ _ _ _ _ _ _ ψ μ ν _ _ _ π hπ hc hψ hψ'
  letI := Fintype.ofFinite 𝓀[K]
  letI := Fintype.ofFinite 𝓀[K]ˣ
  have hψ₀ : ∃ x ∈ ball π 0, ψ x ≠ 1 := by simpa [ball] using hψ'
  have hG := gauss_ne_zero (μ := μ) hπ ψ hc hψ hψ₀
  have hcard : (Fintype.card 𝓀[K]ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let β := residueChar ψ hψ
  have hβ := residueChar_ne_one ψ hψ hψ₀
  have hEvenZero (τ : 𝓀[K]ˣ →* Circle) (n : ℕ) (hn : Even n)
      (ht : τ = 1 ∨ ∃ u, τ u ^ 2 ≠ 1) : weightedIntegral ψ μ ν π τ n = 0 := by
    obtain ⟨k, rfl⟩ := hn
    rw [← two_mul, calc_even hπ ν ψ hc hψ hψ₀]
    change _ * _ * (∑ r : 𝓀[K], rowSum β τ r) = _
    rcases ht with rfl | ht
    · rw [double_sum_trivial β hβ, mul_zero]
    · rw [double_sum_nonquadratic β τ ht, mul_zero]
  have hOdd (τ : 𝓀[K]ˣ →* Circle) (n : ℕ) (hn : Odd n) :
      weightedIntegral ψ μ ν π τ n = oddValue ψ μ π *
        ((Fintype.card 𝓀[K]ˣ : ℂ)⁻¹ * ∑ u : 𝓀[K]ˣ, (τ u : ℂ)) := by
    obtain ⟨k, rfl⟩ := hn
    exact calc_odd hπ ν ψ hc hψ hψ₀ τ k
  have hOddOne (n : ℕ) (hn : Odd n) : weightedIntegral ψ μ ν π 1 n = oddValue ψ μ π := by
    rw [hOdd _ _ hn]
    simp [Circle.coe_one, nsmul_eq_mul, hcard]
  refine ⟨hG, gauss_stabilizes hπ ψ hc hψ hψ₀, ?_, ?_⟩
  · intro n _
    have h : (∫ z, normalizedIndex ψ μ π n z ∂ν) = weightedIntegral ψ μ ν π 1 n := by
      simp [weightedIntegral, Circle.coe_one]
    rw [h]
    by_cases hn : Even n
    · rw [if_pos hn, hEvenZero _ _ hn (Or.inl rfl)]
    · rw [if_neg hn, hOddOne n (Nat.not_even_iff_odd.1 hn)]
  · intro n τ hp
    change (Odd n → τ = 1 → weightedIntegral ψ μ ν π τ n = oddValue ψ μ π) ∧
      (Odd n → τ ≠ 1 → weightedIntegral ψ μ ν π τ n = 0) ∧
      (Even n → τ ≠ 1 → (∀ u, τ u ^ 2 = 1) → weightedIntegral ψ μ ν π τ n = 1) ∧
      (Even n → (τ = 1 ∨ ∃ u, τ u ^ 2 ≠ 1) → weightedIntegral ψ μ ν π τ n = 0)
    refine ⟨?_, ?_, ?_, hEvenZero τ n⟩
    · rintro hn rfl
      exact hOddOne n hn
    · intro hn hτ
      rw [hOdd τ n hn, sum_twist_zero τ hτ, mul_zero, mul_zero]
    · intro hn ht hq
      obtain ⟨k, rfl⟩ := hn
      rw [← two_mul, calc_even hπ ν ψ hc hψ hψ₀]
      change (μ.real (ball π 1) : ℂ) / gaussian ψ μ π (cutoff (K := K)) 1 * _ *
        (∑ r : 𝓀[K], rowSum β τ r) = 1
      have hch : ringChar 𝓀[K] ≠ 2 := by
        intro he
        exact hp (by simpa [he] using CharP.cast_eq_zero 𝓀[K] (ringChar 𝓀[K]))
      rw [double_sum_quadratic β hβ τ ht hq hch]
      have hr := reference_gauss (μ := μ) hπ ψ hc hψ hψ₀ hp
      change gaussian ψ μ π (cutoff (K := K)) 1 =
        (μ.real (ball π 1) : ℂ) * ∑ r : 𝓀[K], β (r^2) at hr
      field_simp
      linear_combination -hr
