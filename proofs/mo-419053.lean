import OMAStatements.S_mo_419053

namespace OMA.P_mo_419053
open OMA.S_mo_419053 MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap ENNReal RealInnerProductSpace

private lemma fourier_ae {d : ℕ} {g : Tang d → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    (𝓕 g) =ᵐ[volume] (𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure (Tang d))) := by
  let G := h2.toLp g
  let T : Lp ℂ 2 (volume : Measure (Tang d)) := 𝓕 G
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp T).locallyIntegrable (by norm_num))
  intro ψ hψ hk
  let φ : 𝓢(Tang d,ℂ) := (hk.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)).toSchwartzMap
    (show ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) from Complex.ofRealCLM.contDiff.comp hψ)
  have hφ (x) : φ x = (ψ x : ℂ) := rfl
  have hdist := congrArg (fun D : 𝓢'(Tang d,ℂ) => D φ) (Lp.fourier_toTemperedDistribution_eq G)
  change (G : 𝓢'(Tang d,ℂ)) (𝓕 φ) = (T : 𝓢'(Tang d,ℂ)) φ at hdist
  simp only [Lp.toTemperedDistribution_apply] at hdist
  have hflip : (∫ x, (𝓕 g) x * φ x) = ∫ x, g x * (𝓕 φ) x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Tang d))
      Real.continuous_fourierChar continuous_inner h1 φ.integrable
  calc
    (∫ x, ψ x • (𝓕 g) x) = ∫ x, (𝓕 g) x * φ x := by
      congr 1; ext x; rw [hφ,Complex.real_smul]; ring
    _ = _ := hflip
    _ = ∫ x, (𝓕 φ) x • G x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      change g x * _ = _ * (h2.toLp g) x
      rw [hx,mul_comm]
    _ = _ := hdist
    _ = ∫ x, ψ x • T x := by
      apply integral_congr_ae; exact Eventually.of_forall fun x => by change φ x • T x = ψ x • T x; rw [hφ,Complex.real_smul]; rfl

private lemma mass_eq {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℂ) :
    ∫⁻ x, ‖f x‖ₑ^2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num)).symm

private lemma plancherel {d : ℕ} {g : Tang d → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    (∫⁻ x, ‖(𝓕 g) x‖ₑ^2) = ∫⁻ x, ‖g x‖ₑ^2 := by
  rw [mass_eq,mass_eq,eLpNorm_congr_ae (fourier_ae h1 h2),← Lp.enorm_def,← Lp.enorm_toLp h2]
  simp only [← ofReal_norm, Lp.norm_fourier_eq]

private lemma htCont {d} : Continuous (height (d := d)) := by unfold height; fun_prop
private lemma signedCont {d} (c : Patch d) : Continuous (signedHeight c) := by
  unfold signedHeight
  cases c.2 <;> simp only [Bool.false_eq_true,if_false,if_true] <;> first | exact htCont.neg | exact htCont

private lemma rootLe {d} (u : Tang d) : Real.sqrt (height u) ≤ 1 := by
  apply (Real.sqrt_le_one).mpr
  apply (Real.sqrt_le_one).mpr
  linarith [sq_nonneg ‖u‖]

private lemma rootCompact {d} : HasCompactSupport (fun u : Tang d => Real.sqrt (height u)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Tang d) 1) ?_
  intro u hu
  have h : 1 < ‖u‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hu
  have hz : 1-‖u‖^2 ≤ 0 := by nlinarith [sq_nonneg (‖u‖-1)]
  simp [height,Real.sqrt_eq_zero_of_nonpos hz]

private lemma baseInt {d} {f : Ambient d → ℂ} {c : Patch d} (h : MemLp (datum f c) 2) :
    Integrable (fun u => Real.sqrt (height u) • datum f c u) :=
  (h.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    htCont.sqrt rootCompact

private lemma phaseCont {d} (c : Patch d) (t : ℝ) :
    Continuous (fun u : Tang d => Real.fourierChar (-(t*signedHeight c u))) :=
  Real.continuous_fourierChar.comp (continuous_const.mul (signedCont c)).neg

private lemma modMeas {d} {f : Ambient d → ℂ} {c : Patch d} (h : MemLp (datum f c) 2) (t : ℝ) :
    AEStronglyMeasurable (modulated f c t) volume :=
  (phaseCont c t).aestronglyMeasurable.smul (htCont.sqrt.aestronglyMeasurable.smul h.1)

private lemma modNorm {d} (f : Ambient d → ℂ) (c : Patch d) (t : ℝ) (u : Tang d) :
    ‖modulated f c t u‖ ≤ ‖datum f c u‖ := by
  simp only [modulated,Circle.norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (rootLe _)

private lemma patchContinuous {d} {f : Ambient d → ℂ} {c : Patch d} (h : MemLp (datum f c) 2) :
    Continuous (patchFourier f c) := by
  have hpr : Continuous (fun ξ : Ambient d => WithLp.toLp 2 (c.1.removeNth ξ)) := by
    apply (PiLp.continuous_toLp _ _).comp
    exact continuous_pi fun j => continuous_apply _
  change Continuous (fun ξ : Ambient d => 𝓕 (modulated f c (ξ c.1)) (WithLp.toLp 2 (c.1.removeNth ξ)))
  simp only [Real.fourier_eq]
  apply continuous_of_dominated (bound := fun u => ‖Real.sqrt (height u) • datum f c u‖)
  · intro ξ
    exact (Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg)).aestronglyMeasurable.smul (modMeas h _)
  · exact fun _ => Eventually.of_forall fun u => by simp [modulated]
  · exact (baseInt h).norm
  · apply Eventually.of_forall
    intro u
    unfold modulated
    exact (Real.continuous_fourierChar.comp (continuous_const.inner hpr).neg).smul
      ((Real.continuous_fourierChar.comp ((continuous_apply _).mul continuous_const).neg).smul
        continuous_const)

private noncomputable def weight (s t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1+t^2)^(-s))
private noncomputable def radial {d} (s : ℝ) (ξ : Ambient d) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ∑ i, (ξ i)^2)^(-s))

private lemma wmeas (s : ℝ) : Measurable (weight s) := by unfold weight; fun_prop

private lemma weightFin (s : ℝ) (hs : 1/2 < s) : (∫⁻ t, weight s t) < ⊤ := by
  have h : Integrable (fun t : ℝ => ((1 : ℝ)+‖t‖^2)^(-(2*s)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; linarith)
  have h' := h.hasFiniteIntegral
  change (∫⁻ t : ℝ, ‖((1 : ℝ)+‖t‖^2)^(-(2*s)/2)‖ₑ) < ⊤ at h'
  have hpos (t : ℝ) : 0 ≤ (1+t^2)^(-s) := Real.rpow_nonneg (by positivity) _
  simpa only [weight,← ofReal_norm,Real.norm_eq_abs,sq_abs,
    show -(2*s)/2 = -s by ring,abs_of_nonneg (hpos _)] using h'

private lemma radialLe {d} (s : ℝ) (hs : 0 ≤ s) (ξ : Ambient d) (i : Fin (d+1)) :
    radial s ξ ≤ weight s (ξ i) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hs)
  exact add_le_add_right (Finset.single_le_sum (fun k _ => sq_nonneg (ξ k)) (Finset.mem_univ i)) 1

private lemma pieceBound {d} {f : Ambient d → ℂ} {c : Patch d} (h : MemLp (datum f c) 2)
    (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ ξ, ‖patchFourier f c ξ‖ₑ^2 * radial s ξ) ≤
    (∫⁻ t, weight s t) * ∫⁻ u, ‖datum f c u‖ₑ^2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) c.1
  let Q (z : ℝ × (Fin d → ℝ)) := ‖𝓕 (modulated f c z.1) (WithLp.toLp 2 z.2)‖ₑ^2 * weight s z.1
  have hv (t : ℝ) : (∫⁻ v : Fin d → ℝ, ‖𝓕 (modulated f c t) (WithLp.toLp 2 v)‖ₑ^2) ≤
      ∫⁻ u, ‖datum f c u‖ₑ^2 := by
    have h1 : Integrable (modulated f c t) :=
      (baseInt h).mono (modMeas h t) (Eventually.of_forall fun u => by simp [modulated])
    have h2 : MemLp (modulated f c t) 2 := h.mono (modMeas h t)
      (Eventually.of_forall (modNorm f c t))
    rw [(PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun u => ‖𝓕 (modulated f c t) u‖ₑ^2),plancherel h1 h2]
    exact lintegral_mono fun u => by gcongr; simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (modNorm f c t u)
  calc
    _ ≤ ∫⁻ ξ, Q (e ξ) := lintegral_mono fun ξ =>
      mul_le_mul_right (radialLe s hs ξ c.1) _
    _ = ∫⁻ z, Q z := (volume_preserving_piFinSuccAbove _ c.1).lintegral_comp_emb
      e.measurableEmbedding Q
    _ ≤ ∫⁻ t, ∫⁻ v, Q (t,v) := lintegral_prod_le Q
    _ ≤ ∫⁻ t, weight s t * ∫⁻ u, ‖datum f c u‖ₑ^2 := by
      apply lintegral_mono
      intro t
      dsimp only [Q]
      rw [lintegral_mul_const' (weight s t) _ (show weight s t ≠ ⊤ from ENNReal.ofReal_ne_top),mul_comm]
      exact mul_le_mul_right (hv t) _
    _ = _ := lintegral_mul_const _ (wmeas s)

private lemma sumBound {ι : Type} [Fintype ι] (a : ι → ℂ) :
    ‖∑ i, a i‖ₑ^2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, ‖a i‖ₑ^2 := by
  have H : ‖∑ i, a i‖^2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖a i‖^2 := calc
    _ ≤ (∑ i, ‖a i‖)^2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i‖))
  have hh := ENNReal.ofReal_le_ofReal H
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖a i‖)] using hh

end OMA.P_mo_419053

open OMA.P_mo_419053 OMA.S_mo_419053 MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_419053.main := by
  intro d s hs
  let n : ℝ≥0∞ := Fintype.card (Patch d)
  let K := ∫⁻ t, weight s t
  refine ⟨n*K,ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (weightFin s hs),?_⟩
  intro f hf
  change (∫⁻ ξ, ‖∑ c, patchFourier f c ξ‖ₑ^2 * radial s ξ) ≤ _
  have hm (c : Patch d) : Measurable (fun ξ => ‖patchFourier f c ξ‖ₑ^2 * radial s ξ) := by
    have hc := (patchContinuous (hf c)).measurable
    unfold radial
    fun_prop
  calc
    _ ≤ ∫⁻ ξ, n * ∑ c, (‖patchFourier f c ξ‖ₑ^2 * radial s ξ) := by
      apply lintegral_mono
      intro ξ
      dsimp only
      rw [← Finset.sum_mul,← mul_assoc]
      exact mul_le_mul_left (sumBound _) _
    _ = n * ∑ c, ∫⁻ ξ, ‖patchFourier f c ξ‖ₑ^2 * radial s ξ := by
      rw [lintegral_const_mul' n _ (ENNReal.natCast_ne_top _),lintegral_finsetSum _ (fun i _ => hm i)]
    _ ≤ n * ∑ c, (K * ∫⁻ u, ‖datum f c u‖ₑ^2) :=
      mul_le_mul_right (Finset.sum_le_sum (fun i _ => pieceBound (hf i) s (by linarith))) _
    _ = _ := by rw [← Finset.mul_sum,mul_assoc]
