import OMAStatements.S_mo_234913
import Mathlib

-- MathOverflow 234913. Credit: @mjkang-estrella.

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal Real

namespace OMA.S_mo_234913

-- The real and imaginary parts of the resolvent have elementary primitives.
private lemma cosh_inv_bound (s : ℝ) :
    (Real.cosh s)⁻¹ ≤ 2 * Real.exp (-s) := by
  rw [inv_eq_one_div, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.cosh_pos s) (Real.exp_pos s)]
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-s)]

private lemma resolvent_bound (v s : ℝ) :
    ‖((Real.cosh s : ℂ) + (v : ℂ) * I)⁻¹‖ ≤ (Real.cosh s)⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (Real.cosh_pos s)
  simpa using (Complex.re_le_norm ((Real.cosh s : ℂ) + (v : ℂ) * I))

private lemma resolvent_integrable (v : ℝ) :
    IntegrableOn (fun s : ℝ => ((Real.cosh s : ℂ) + (v : ℂ) * I)⁻¹) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono'
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun s => (resolvent_bound v s).trans (cosh_inv_bound s)

private lemma sinh_atTop : Tendsto Real.sinh atTop atTop := by
  have h : Tendsto (fun x : ℝ => (Real.exp x - 1) / 2) atTop atTop := by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      Real.tendsto_exp_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Real.sinh_eq]
  have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  linarith

private lemma tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => Real.exp (-(2*s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hd := (h1.sub h).div (h1.add h)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)
  change Tendsto (fun s : ℝ => (1 - Real.exp (-(2*s))) / (1 + Real.exp (-(2*s))))
    atTop (𝓝 ((1 - 0) / (1 + 0))) at hd
  rw [sub_zero, add_zero, div_one] at hd
  refine hd.congr ?_
  intro s
  rw [Real.tanh_eq]
  have he : Real.exp (-(2*s)) * Real.exp s = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := Real.exp_pos s
  have hn := Real.exp_pos (-s)
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination -2 * he

private lemma resolvent_integral (v : ℝ) :
    (∫ s : ℝ in Ioi 0, ((Real.cosh s : ℂ) + (v : ℂ) * I)⁻¹) =
      ((Real.pi / 2 : ℝ) - (Real.arsinh v : ℂ) * I) /
        (Real.sqrt (1 + v ^ 2) : ℝ) := by
  let A := Real.sqrt (1 + v ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAA : A ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hvc : v / A = Real.tanh (Real.arsinh v) := (Real.tanh_arsinh v).symm
  have hbound (s : ℝ) : |v / A * Real.tanh s| < 1 := by
    rw [abs_mul, hvc]
    calc
      _ ≤ |Real.tanh (Real.arsinh v)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one s).le (abs_nonneg _)
      _ < 1 := by simpa using Real.abs_tanh_lt_one (Real.arsinh v)
  let z (s : ℝ) := v / A * Real.tanh s
  let reP (s : ℝ) := Real.arctan (Real.sinh s / A) / A
  let imP (s : ℝ) := -(Real.log ((1 + z s) / (1 - z s)) / (2 * A))
  let f (s : ℝ) := ((Real.cosh s : ℂ) + (v : ℂ) * I)⁻¹
  have hre (s : ℝ) : (f s).re = Real.cosh s / (Real.cosh s ^ 2 + v ^ 2) := by
    dsimp only [f]
    rw [Complex.inv_re, Complex.normSq_add_mul_I]
    simp
  have him (s : ℝ) : (f s).im = -v / (Real.cosh s ^ 2 + v ^ 2) := by
    dsimp only [f]
    rw [Complex.inv_im, Complex.normSq_add_mul_I]
    simp
  have rder (s : ℝ) : HasDerivAt reP (f s).re s := by
    have hd : HasDerivAt reP
        (1 / (1 + (Real.sinh s / A) ^ 2) * (Real.cosh s / A) / A) s :=
      (((Real.hasDerivAt_arctan _).comp s ((Real.hasDerivAt_sinh s).div_const A)).div_const A)
    rw [hre]
    have hc := Real.cosh_sq_sub_sinh_sq s
    have hden : 0 < Real.cosh s ^ 2 + v ^ 2 := by positivity
    have hh : 1 + (Real.sinh s / A) ^ 2 = (Real.cosh s ^ 2 + v ^ 2) / A ^ 2 := by
      field_simp [hA.ne']
      linarith
    rwa [hh, show 1 / ((Real.cosh s ^ 2 + v ^ 2) / A ^ 2) *
        (Real.cosh s / A) / A = Real.cosh s / (Real.cosh s ^ 2 + v ^ 2) by
          field_simp [hden.ne', hA.ne']] at hd
  have ider (s : ℝ) : HasDerivAt imP (f s).im s := by
    have hc := Real.cosh_pos s
    have hcs := Real.cosh_sq_sub_sinh_sq s
    have hz : HasDerivAt z (v / A * (1 / Real.cosh s ^ 2)) s := by
      apply HasDerivAt.const_mul
      rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u by
        funext u; exact Real.tanh_eq_sinh_div_cosh u]
      convert (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc.ne' using 1
      · rfl
      · congr 1
        linarith
    obtain ⟨hl, hu⟩ := abs_lt.mp (hbound s)
    change -1 < z s at hl
    change z s < 1 at hu
    have hp : 0 < 1 + z s := by linarith
    have hm : 0 < 1 - z s := by linarith
    have hd := ((hz.const_add 1).div (hz.const_sub 1) hm.ne').log (div_pos hp hm).ne'
    have hd' : HasDerivAt imP
        (-((v / A * (1 / Real.cosh s ^ 2) * (1 - z s) -
          (1 + z s) * -(v / A * (1 / Real.cosh s ^ 2))) / (1 - z s) ^ 2 /
          ((1 + z s) / (1 - z s)) / (2 * A))) s := (hd.div_const (2*A)).neg
    rw [him]
    convert hd' using 1
    have hden : 0 < Real.cosh s ^ 2 + v ^ 2 := by positivity
    have hz₀ : z s = v * Real.sinh s / (A * Real.cosh s) := by
      dsimp only [z]
      rw [Real.tanh_eq_sinh_div_cosh]
      ring
    have hsq : (A * Real.cosh s)^2 * (1 - z s ^ 2) = Real.cosh s ^ 2 + v ^ 2 := by
      rw [hz₀]
      field_simp [hA.ne', hc.ne']
      rw [show A ^ 2 * Real.cosh s ^ 2 - v ^ 2 * Real.sinh s ^ 2 =
        Real.cosh s ^ 2 + v ^ 2 by
        linear_combination Real.cosh s ^ 2 * hAA + v ^ 2 * hcs]
    rw [← hsq]
    have hh : 1 - z s ^ 2 ≠ 0 := by
      have := mul_pos hp hm
      nlinarith
    field_simp [hA.ne', hc.ne', hp.ne', hm.ne', hh]
    ring
  have rlim : Tendsto reP atTop (𝓝 (Real.pi / 2 / A)) := by
    exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (sinh_atTop.atTop_div_const hA)).div_const A
  have ilim : Tendsto imP atTop (𝓝 (-(Real.arsinh v / A))) := by
    have hz : Tendsto z atTop (𝓝 (v / A)) := by
      simpa [z] using tanh_atTop.const_mul (v / A)
    have hl := Real.neg_one_lt_tanh (Real.arsinh v)
    have hu := Real.tanh_lt_one (Real.arsinh v)
    rw [← hvc] at hl hu
    have hp : 0 < 1 + v / A := by linarith
    have hm : 0 < 1 - v / A := by linarith
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht := (h1.add hz).div (h1.sub hz) hm.ne'
    have ht' := ((Real.continuousAt_log (div_pos hp hm).ne').tendsto.comp ht).div_const
      (2 * A) |>.neg
    have ha : Real.artanh (v / A) = Real.arsinh v := by
      rw [hvc, Real.artanh_tanh]
    rw [Real.artanh_eq_half_log ⟨hl.le, hu.le⟩] at ha
    have he : -(Real.log ((1 + v / A) / (1 - v / A)) / (2 * A)) =
        -(Real.arsinh v / A) := by rw [← ha]; ring
    rw [he] at ht'
    exact ht'
  have hf : IntegrableOn f (Ioi 0) := resolvent_integrable v
  have rh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => rder s) hf.re rlim
  have ih := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => ider s) hf.im ilim
  have r0 : reP 0 = 0 := by simp [reP]
  have i0 : imP 0 = 0 := by simp [imP, z]
  apply Complex.ext
  · change (∫ s in Ioi (0 : ℝ), f s).re = _
    rw [show (∫ s in Ioi (0 : ℝ), f s).re = ∫ s in Ioi (0 : ℝ), (f s).re from (integral_re hf).symm, rh, r0, sub_zero]
    simp [A, Complex.div_ofReal_re]
  · change (∫ s in Ioi (0 : ℝ), f s).im = _
    rw [show (∫ s in Ioi (0 : ℝ), f s).im = ∫ s in Ioi (0 : ℝ), (f s).im from (integral_im hf).symm, ih, i0, sub_zero]
    simp [A, Complex.div_ofReal_im, neg_div]

-- A finite measure packages the elementary Laplace integral of the resolvent.
private noncomputable def positiveVolume : Measure ℝ := volume.restrict (Ioi 0)

private instance : SFinite positiveVolume := by
  unfold positiveVolume
  infer_instance

private noncomputable def planeVolume : Measure (ℝ × ℝ) :=
  positiveVolume.prod positiveVolume

private noncomputable def kernelWeight (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(Real.cosh p.1 * p.2))

private lemma kernelWeight_pos (p : ℝ × ℝ) : 0 < kernelWeight p := Real.exp_pos _

private lemma kernelWeight_continuous : Continuous kernelWeight := by
  unfold kernelWeight
  fun_prop

private lemma kernelWeight_integrable : Integrable kernelWeight planeVolume := by
  change Integrable kernelWeight (positiveVolume.prod positiveVolume)
  refine (integrable_prod_iff kernelWeight_continuous.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · apply ae_of_all
    intro s
    simpa [kernelWeight, positiveVolume, neg_mul, IntegrableOn] using
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Real.cosh_pos s)) 0
  · have hf (s : ℝ) : (∫ y, ‖kernelWeight (s, y)‖ ∂positiveVolume) =
        (Real.cosh s)⁻¹ := by
      simp only [kernelWeight, Real.norm_of_nonneg (Real.exp_pos _).le, positiveVolume, ← neg_mul]
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (Real.cosh_pos s))]
      simp
    simp_rw [hf]
    exact ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun s => by simpa [norm_inv, Real.norm_of_nonneg (Real.cosh_pos s).le] using cosh_inv_bound s)

private noncomputable def kernelMeasure : Measure (ℝ × ℝ) :=
  planeVolume.withDensity (fun p => ENNReal.ofReal (kernelWeight p))

private instance : IsFiniteMeasure kernelMeasure :=
  isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => (kernelWeight_pos p).le)).mp
      kernelWeight_integrable.2).ne

private lemma kernelMeasure_y_pos : ∀ᵐ p ∂kernelMeasure, 0 < p.2 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi

private lemma kernelMeasure_integral (g : ℝ × ℝ → ℂ) :
    (∫ p, g p ∂kernelMeasure) =
      ∫ p, (kernelWeight p : ℂ) * g p ∂planeVolume := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul
    kernelWeight_continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext p
  rw [ENNReal.toReal_ofReal (kernelWeight_pos p).le, Complex.real_smul]

private noncomputable def wave (v y : ℝ) : ℂ :=
  Complex.exp (↑(-v * y : ℝ) * I)

private lemma wave_norm (v y : ℝ) : ‖wave v y‖ = 1 := by simp [wave, Complex.norm_exp]

private lemma wave_sub_bound (v y : ℝ) : ‖wave v y - 1‖ ≤ ‖v‖ * ‖y‖ := by
  simpa [wave, mul_comm I, norm_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -v * y))

private lemma wave_deriv (v y : ℝ) :
    HasDerivAt (fun w => wave w y) (-(y : ℂ) * I * wave v y) v := by
  have h := (((hasDerivAt_id v).neg.mul_const y).ofReal_comp.mul_const I).cexp
  simpa [wave, mul_comm, mul_left_comm] using h

private lemma kernelWave_integral (v : ℝ) :
    (∫ p, wave v p.2 ∂kernelMeasure) =
      ∫ s in Ioi (0 : ℝ), ((Real.cosh s : ℂ) + (v : ℂ) * I)⁻¹ := by
  rw [kernelMeasure_integral]
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => (kernelWeight p : ℂ) * wave v p.2) planeVolume := by
    unfold wave kernelWeight
    fun_prop
  have hint : Integrable
      (fun p : ℝ × ℝ => (kernelWeight p : ℂ) * wave v p.2) planeVolume := by
    apply kernelWeight_integrable.mono hmeas
    simp [wave_norm]
  rw [show planeVolume = positiveVolume.prod positiveVolume from rfl, integral_prod _ hint]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  have h (y : ℝ) : (kernelWeight (s,y) : ℂ) * wave v y =
      Complex.exp (-((Real.cosh s : ℂ) + (v : ℂ) * I) * (y : ℂ)) := by
    simp only [kernelWeight, wave, Complex.ofReal_exp, ← Complex.exp_add, ofReal_mul, ofReal_neg]
    congr 1
    ring
  simp_rw [h, positiveVolume]
  rw [integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr (Real.cosh_pos s))]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private noncomputable def exponent (v : ℝ) : ℂ :=
  -((Real.arsinh v : ℂ)^2 + (Real.pi : ℂ) * (Real.arsinh v : ℂ) * I) / 2

private lemma exponent_deriv (v : ℝ) : HasDerivAt exponent
    (-I * ((Real.pi / 2 : ℝ) - (Real.arsinh v : ℂ) * I) /
      (Real.sqrt (1 + v ^ 2) : ℝ)) v := by
  have h := (Real.hasDerivAt_arsinh v).ofReal_comp
  have hd := (((h.pow 2).add ((h.const_mul (Real.pi : ℂ)).mul_const I)).neg.div_const 2)
  have hd' : HasDerivAt exponent
      (-(2 * (Real.arsinh v : ℂ)^1 * ↑((Real.sqrt (1 + v ^ 2))⁻¹) +
        (Real.pi : ℂ) * ↑((Real.sqrt (1 + v ^ 2))⁻¹) * I) / 2) v := hd
  convert hd' using 1
  push_cast
  simp only [pow_one, div_eq_mul_inv]
  ring_nf
  simp [I_sq]
  ring

private lemma exponent_integral (v : ℝ) :
    (∫ p, (wave v p.2 - 1) / (p.2 : ℂ) ∂kernelMeasure) = exponent v := by
  let F (w : ℝ) (p : ℝ × ℝ) := (wave w p.2 - 1) / (p.2 : ℂ)
  let D (w : ℝ) (p : ℝ × ℝ) := -I * wave w p.2
  have hm (w : ℝ) : AEStronglyMeasurable (F w) kernelMeasure := by
    apply Measurable.aestronglyMeasurable
    unfold F wave
    fun_prop
  have hd (w : ℝ) : AEStronglyMeasurable (D w) kernelMeasure := by
    unfold D wave
    fun_prop
  have hF (w : ℝ) : Integrable (F w) kernelMeasure := by
    apply (integrable_const ‖w‖).mono' (hm w)
    filter_upwards [kernelMeasure_y_pos] with p hp
    change ‖(wave w p.2 - 1) / (p.2 : ℂ)‖ ≤ ‖w‖
    rw [norm_div, Complex.norm_real, div_le_iff₀ (norm_pos_iff.mpr hp.ne')]
    exact wave_sub_bound w p.2
  have hD (w : ℝ) : HasDerivAt (fun v => ∫ p, F v p ∂kernelMeasure)
      (∫ p, D w p ∂kernelMeasure) w := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := univ) (bound := fun _ => 1) univ_mem
      (Filter.Eventually.of_forall hm) (hF w) (hd w) ?_ (integrable_const _) ?_).2
    · exact ae_of_all _ fun p v _ => by simp [D, wave_norm]
    · filter_upwards [kernelMeasure_y_pos] with p hp
      intro w _
      have h := ((wave_deriv w p.2).sub_const 1).div_const (p.2 : ℂ)
      have hh : (p.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
      have hh' : ((-(p.2 : ℂ) * I * wave w p.2 - 0) / (p.2 : ℂ)) = D w p := by
        dsimp [D]
        field_simp [hh]
        ring
      rw [← hh']
      simpa only [sub_zero] using h
  have hex (w : ℝ) : (∫ p, D w p ∂kernelMeasure) =
      -I * ((Real.pi / 2 : ℝ) - (Real.arsinh w : ℂ) * I) /
        (Real.sqrt (1 + w ^ 2) : ℝ) := by
    simp_rw [D, integral_const_mul, kernelWave_integral, resolvent_integral, mul_div_assoc]
  have hzero (w : ℝ) : HasDerivAt ((fun w => ∫ p, F w p ∂kernelMeasure) - exponent) 0 w := by
    simpa only [hex, sub_self] using (hD w).sub (exponent_deriv w)
  have he := is_const_of_deriv_eq_zero (fun w => (hzero w).differentiableAt)
    (fun w => (hzero w).deriv) v 0
  have h0 : (∫ p, F 0 p ∂kernelMeasure) - exponent 0 = 0 := by
    simp [F, wave, exponent]
  change (∫ p, F v p ∂kernelMeasure) - exponent v =
    (∫ p, F 0 p ∂kernelMeasure) - exponent 0 at he
  exact sub_eq_zero.mp (he.trans h0)

open ProbabilityTheory
open scoped NNReal

private lemma charFun_eq_wave (μ : Measure ℝ) (v : ℝ) :
    charFun μ (-v) = ∫ y, wave v y ∂μ := by
  rw [charFun_apply_real]
  congr 1
  funext y
  simp only [wave, ofReal_mul, ofReal_neg]

private noncomputable def gaussianBell (s : ℝ≥0) (y : ℝ) : ℝ :=
  Real.exp (-(s : ℝ) * y ^ 2 / 2)

private noncomputable def gaussianAverage (s : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  ∫ v, (f v).re ∂gaussianReal 0 s

private lemma gaussianBell_pow (s : ℝ≥0) (n : ℕ) (y : ℝ) :
    gaussianBell s y ^ n = gaussianBell ((n : ℝ≥0) * s) y := by
  unfold gaussianBell
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma gaussianBell_integrable (s : ℝ≥0) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (gaussianBell s) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · unfold gaussianBell
    fun_prop
  · apply ae_of_all
    intro y
    unfold gaussianBell
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr s.coe_nonneg) (sq_nonneg y)) (by norm_num)

private lemma gaussianAverage_char (s : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianAverage s (fun v => charFun μ (-v)) = ∫ y, gaussianBell s y ∂μ := by
  let γ := gaussianReal 0 s
  have h : Integrable (fun p : ℝ × ℝ => wave p.1 p.2) (γ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono'
    · unfold wave
      fun_prop
    · exact ae_of_all _ fun p => (wave_norm p.1 p.2).le
  have hi : Integrable (fun v => ∫ y, wave v y ∂μ) γ := h.integral_prod_left
  have hp (y : ℝ) : (∫ v, wave v y ∂γ) = (gaussianBell s y : ℂ) := by
    have he (v : ℝ) : wave v y = wave y v := by
      unfold wave
      rw [neg_mul, neg_mul, mul_comm v y]
    simp_rw [he, ← charFun_eq_wave, γ, charFun_gaussianReal, gaussianBell, Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  unfold gaussianAverage
  simp_rw [charFun_eq_wave]
  change (∫ v, (∫ y, wave v y ∂μ).re ∂γ) = _
  rw [(show (∫ v, (∫ y, wave v y ∂μ).re ∂γ) =
    (∫ v, ∫ y, wave v y ∂μ ∂γ).re from integral_re hi)]
  rw [integral_integral_swap h]
  simp_rw [hp]
  rw [show (∫ y, (gaussianBell s y : ℂ) ∂μ) = ↑(∫ y, gaussianBell s y ∂μ) from integral_ofReal]
  simp

-- Jensen's inequality survives bounded pointwise convergence of the transforms.
private def gaussianMomentInequality (f : ℝ → ℂ) : Prop :=
  ∀ (s : ℝ≥0) (n : ℕ),
    gaussianAverage s f ^ n ≤ gaussianAverage ((n : ℝ≥0) * s) f

private lemma gaussianMoment_char (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianMomentInequality (fun v => charFun μ (-v)) := by
  intro s n
  rw [gaussianAverage_char, gaussianAverage_char]
  have h := (convexOn_pow (𝕜 := ℝ) n).map_integral_le
    (μ := μ) (f := gaussianBell s) (continuousOn_pow n) isClosed_Ici
    (ae_of_all _ fun y => (Real.exp_pos _).le) (gaussianBell_integrable s μ)
    (by
      have he : (fun x : ℝ => x ^ n) ∘ gaussianBell s =
          gaussianBell ((n : ℝ≥0) * s) := funext (gaussianBell_pow s n)
      rw [he]
      exact gaussianBell_integrable ((n : ℝ≥0) * s) μ)
  simpa only [gaussianBell_pow] using h

private lemma gaussianAverage_limit {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n v, ‖F n v‖ ≤ 1)
    (ht : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 (f v))) (s : ℝ≥0) :
    Tendsto (fun n => gaussianAverage s (F n)) atTop (𝓝 (gaussianAverage s f)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (Complex.continuous_re.measurable.comp (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ fun v => (Complex.abs_re_le_norm (F n v)).trans (hb n v)
  · exact ae_of_all _ fun v => (Complex.continuous_re.tendsto _).comp (ht v)

private lemma gaussianMoment_limit {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n v, ‖F n v‖ ≤ 1)
    (ht : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 (f v)))
    (hI : ∀ n, gaussianMomentInequality (F n)) :
    gaussianMomentInequality f := by
  intro s n
  exact le_of_tendsto_of_tendsto ((gaussianAverage_limit hm hb ht s).pow n)
    (gaussianAverage_limit hm hb ht _) (Filter.Eventually.of_forall fun i => hI i s n)

private lemma gaussianAverage_scale (s : ℝ≥0) {f : ℝ → ℂ} (hf : Continuous f) :
    gaussianAverage s f = ∫ v, (f (Real.sqrt s * v)).re ∂gaussianReal 0 1 := by
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt s)
  have he : NNReal.mk (Real.sqrt (s : ℝ) ^ 2) (sq_nonneg _) = s := by
    ext
    exact Real.sq_sqrt s.coe_nonneg
  rw [he, mul_one, mul_zero] at hm
  rw [gaussianAverage, ← hm]
  exact integral_map (by fun_prop) (show AEStronglyMeasurable
    (fun v => (f v).re) _ from (Complex.continuous_re.comp hf).aestronglyMeasurable)

private lemma gaussianAverage_positive {f : ℝ → ℂ} (hf : Continuous f)
    (h0 : f 0 = 1) (hb : ∀ v, ‖f v‖ ≤ 1) (hI : gaussianMomentInequality f)
    (s : ℝ≥0) : 0 < gaussianAverage s f := by
  let r (n : ℕ) : ℝ≥0 := s / (n + 1 : ℕ)
  have hρ : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
        Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop)
    simpa [r, div_eq_mul_inv] using h.const_mul (s : ℝ)
  have ht : Tendsto (fun n => gaussianAverage (r n) f) atTop (𝓝 (1 : ℝ)) := by
    simp_rw [gaussianAverage_scale _ hf]
    have he : (∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1) = 1 := by simp
    rw [← he]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact (Complex.continuous_re.comp (hf.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ fun v => (Complex.abs_re_le_norm _).trans (hb _)
    · apply ae_of_all
      intro v
      have hz : Tendsto (fun n => Real.sqrt (r n : ℝ) * v) atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp hρ).mul_const v
      simpa [h0, Function.comp_def] using ((Complex.continuous_re.comp hf).tendsto 0).comp hz
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  have he : (((n + 1 : ℕ) : ℝ≥0) * r n) = s := by
    dsimp [r]
    rw [mul_div_cancel₀]
    positivity
  have h := hI (r n) (n+1)
  rw [he] at h
  exact (pow_pos hn _).trans_le h

open scoped MeasureTheory

private lemma integrable_wave (v : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (wave v) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · unfold wave
    fun_prop
  · exact ae_of_all _ fun y => (wave_norm v y).le

private noncomputable def convolutionPower (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => μ ∗ convolutionPower μ n

private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (convolutionPower μ n) := by
  induction n with
  | zero => unfold convolutionPower; infer_instance
  | succ n ih => unfold convolutionPower; infer_instance

private lemma convolutionPower_char (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ) (n : ℕ) : charFun (convolutionPower μ n) v = charFun μ v ^ n := by
  induction n with
  | zero => simp [convolutionPower, charFun_dirac]
  | succ n ih => rw [convolutionPower, charFun_conv, ih, pow_succ']

-- Finite convolutions approximate the exponential of a finite jump exponent.
private noncomputable def binomialBase (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  if ν.real univ ≤ n ∧ 0 < n then
    ENNReal.ofReal (1 - ν.real univ / n) • Measure.dirac 0 +
      ENNReal.ofReal (1 / n : ℝ) • ν
  else Measure.dirac 0

private instance (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (binomialBase ν n) := by
  unfold binomialBase
  split_ifs with hn
  · constructor
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.2
    have h : 0 ≤ 1 - ν.real univ / n := by
      rw [sub_nonneg, div_le_iff₀ hn']
      simpa using hn.1
    have hv : ENNReal.ofReal (ν.real univ) = ν univ :=
      ENNReal.ofReal_toReal (measure_ne_top ν _)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one, ← hv,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / n),
      ← ENNReal.ofReal_add h (by positivity : (0 : ℝ) ≤ 1 / n * ν.real univ)]
    rw [show 1 - ν.real univ / n + 1 / (n : ℝ) * ν.real univ = 1 by ring]
    simp
  · infer_instance

private lemma binomialBase_char (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ)
    (hn : ν.real univ ≤ n ∧ 0 < n) (v : ℝ) :
    charFun (binomialBase ν n) (-v) =
      1 + (charFun ν (-v) - (ν.real univ : ℂ)) / (n : ℂ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn.2
  have h : 0 ≤ 1 - ν.real univ / n := by
    rw [sub_nonneg, div_le_iff₀ hn']
    simpa using hn.1
  simp only [binomialBase, if_pos hn, charFun_eq_wave]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h, ENNReal.toReal_ofReal (by positivity), integral_dirac]
  · simp [wave, Complex.real_smul]
    ring
  · exact (integrable_wave v (Measure.dirac 0)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_wave v ν).smul_measure ENNReal.ofReal_ne_top

private lemma exponentialOfFiniteMeasure_moment (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (∀ v, ‖Complex.exp (charFun ν (-v) - (ν.real univ : ℂ))‖ ≤ 1) ∧
    gaussianMomentInequality (fun v => Complex.exp (charFun ν (-v) - (ν.real univ : ℂ))) := by
  let μ (n : ℕ) : Measure ℝ := convolutionPower (binomialBase ν n) n
  let F (n : ℕ) (v : ℝ) := charFun (μ n) (-v)
  have (n : ℕ) : IsProbabilityMeasure (μ n) := by
    dsimp [μ]
    infer_instance
  have ht (v : ℝ) : Tendsto (fun n => F n v) atTop
      (𝓝 (Complex.exp (charFun ν (-v) - (ν.real univ : ℂ)))) := by
    apply (Complex.tendsto_one_add_div_pow_exp (charFun ν (-v) -
      (ν.real univ : ℂ))).congr'
    have he : ∀ᶠ n : ℕ in atTop, ν.real univ ≤ n :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
    filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    dsimp [F, μ]
    rw [convolutionPower_char, binomialBase_char _ _ ⟨hn, hn'⟩]
  have hb (n : ℕ) (v : ℝ) : ‖F n v‖ ≤ 1 := norm_charFun_le_one _
  refine ⟨fun v => le_of_tendsto' ((continuous_norm.tendsto _).comp (ht v))
    (fun n => hb n v), ?_⟩
  exact gaussianMoment_limit
    (fun n => (measurable_charFun (μ := μ n)).comp measurable_neg) hb ht
    (fun n => gaussianMoment_char (μ n))

-- Truncation of the jump weight keeps the measures finite.
private noncomputable def jumpScale (t : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  t⁻¹ / max (1 / (n + 1 : ℝ)) p.2

private lemma jumpScale_continuous (t : ℝ) (n : ℕ) : Continuous (jumpScale t n) := by
  unfold jumpScale
  apply continuous_const.div (continuous_const.max continuous_snd)
  intro p
  exact (lt_of_lt_of_le (by positivity : 0 < (1 : ℝ) / (n + 1)) (le_max_left _ _)).ne'

private lemma jumpScale_nonneg {t : ℝ} (ht : 0 < t) (n : ℕ) (p : ℝ × ℝ) :
    0 ≤ jumpScale t n p := by
  apply div_nonneg (inv_nonneg.mpr ht.le)
  exact (le_of_lt (by positivity : 0 < (1 : ℝ) / (n + 1))).trans (le_max_left _ _)

private noncomputable def jumpMass (t : ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  kernelMeasure.withDensity (fun p => ENNReal.ofReal (jumpScale t n p))

private noncomputable def jumpMeasure (t : ℝ) (n : ℕ) : Measure ℝ :=
  (jumpMass t n).map Prod.snd

private instance (t : ℝ) (n : ℕ) : IsFiniteMeasure (jumpMass t n) := by
  have h (p : ℝ × ℝ) : jumpScale t n p ≤ |t⁻¹| * (n + 1) := by
    calc
      _ ≤ |t⁻¹| / max (1 / (n + 1 : ℝ)) p.2 :=
        div_le_div_of_nonneg_right (le_abs_self _) (by
          exact (le_of_lt (by positivity : 0 < (1 : ℝ) / (n + 1))).trans (le_max_left _ _))
      _ ≤ |t⁻¹| / (1 / (n + 1 : ℝ)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_max_left _ _)
      _ = _ := by rw [one_div, div_inv_eq_mul]
  refine isFiniteMeasure_withDensity
    ((lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (h p))).trans_lt ?_).ne
  simp [lintegral_const, ENNReal.mul_lt_top, measure_lt_top]

private instance (t : ℝ) (n : ℕ) : IsFiniteMeasure (jumpMeasure t n) := by
  unfold jumpMeasure
  infer_instance

private lemma jumpMeasure_exponent {t : ℝ} (ht : 0 < t) (n : ℕ) (v : ℝ) :
    charFun (jumpMeasure t n) (-v) - ((jumpMeasure t n).real univ : ℂ) =
      ∫ p, (jumpScale t n p : ℂ) * (wave v p.2 - 1) ∂kernelMeasure := by
  rw [charFun_eq_wave, ← show (∫ _ : ℝ, (1 : ℂ) ∂jumpMeasure t n) =
    ((jumpMeasure t n).real univ : ℂ) by simp [integral_const, Complex.real_smul]]
  rw [← integral_sub (integrable_wave _ _) (integrable_const _), jumpMeasure,
    integral_map measurable_snd.aemeasurable (by unfold wave; fun_prop), jumpMass,
    integral_withDensity_eq_integral_toReal_smul
      (jumpScale_continuous t n).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext p
  rw [ENNReal.toReal_ofReal (jumpScale_nonneg ht n p), Complex.real_smul]

private lemma jumpExponent_limit {t : ℝ} (ht : 0 < t) (v : ℝ) :
    Tendsto (fun n => charFun (jumpMeasure t n) (-v) - ((jumpMeasure t n).real univ : ℂ))
      atTop (𝓝 (exponent v / (t : ℂ))) := by
  simp_rw [jumpMeasure_exponent ht]
  rw [← exponent_integral, div_eq_mul_inv, ← integral_mul_const]
  apply tendsto_integral_of_dominated_convergence (fun _ => t⁻¹ * ‖v‖)
  · intro n
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp (jumpScale_continuous t n)).mul
      (show Continuous (fun p : ℝ × ℝ => wave v p.2 - 1) by unfold wave; fun_prop)
  · exact integrable_const _
  · intro n
    filter_upwards [kernelMeasure_y_pos] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jumpScale_nonneg ht n p)]
    calc
      _ ≤ jumpScale t n p * (‖v‖ * ‖p.2‖) :=
        mul_le_mul_of_nonneg_left (wave_sub_bound v p.2) (jumpScale_nonneg ht n p)
      _ ≤ (t⁻¹ / p.2) * (‖v‖ * ‖p.2‖) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hp (le_max_right _ _)
      _ = _ := by rw [Real.norm_of_nonneg hp.le]; field_simp
  · filter_upwards [kernelMeasure_y_pos] with p hp
    have hc : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
      have hh := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
          Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop)
      change Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) at hh
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using hh
    apply tendsto_const_nhds.congr'
    filter_upwards [hc.eventually (gt_mem_nhds hp)] with n hn
    change ((wave v p.2 - 1) / (p.2 : ℂ)) * (t : ℂ)⁻¹ =
      (jumpScale t n p : ℂ) * (wave v p.2 - 1)
    unfold jumpScale
    rw [max_eq_right hn.le]
    push_cast
    ring

private noncomputable def oscillatoryTransform (t v : ℝ) : ℂ :=
  Complex.exp (exponent v / (t : ℂ))

private lemma oscillatoryTransform_moment {t : ℝ} (ht : 0 < t) :
    (∀ v, ‖oscillatoryTransform t v‖ ≤ 1) ∧
      gaussianMomentInequality (oscillatoryTransform t) := by
  let F (n : ℕ) (v : ℝ) :=
    Complex.exp (charFun (jumpMeasure t n) (-v) - ((jumpMeasure t n).real univ : ℂ))
  have ht' (v : ℝ) : Tendsto (fun n => F n v) atTop (𝓝 (oscillatoryTransform t v)) :=
    (Complex.continuous_exp.tendsto _).comp (jumpExponent_limit ht v)
  have hF (n : ℕ) := exponentialOfFiniteMeasure_moment (jumpMeasure t n)
  have hb (n : ℕ) (v : ℝ) : ‖F n v‖ ≤ 1 := (hF n).1 v
  refine ⟨fun v => le_of_tendsto' ((continuous_norm.tendsto _).comp (ht' v))
    (fun n => hb n v), ?_⟩
  exact gaussianMoment_limit (fun n => Complex.continuous_exp.measurable.comp
      (((measurable_charFun (μ := jumpMeasure t n)).comp measurable_neg).sub measurable_const))
    hb ht' (fun n => (hF n).2)

private lemma sinh_substitution_value (t u : ℝ) :
    (oscillatoryTransform t (Real.sinh u)).re =
      Real.exp (-(u ^ 2) / (2 * t)) * Real.cos (Real.pi * u / (2 * t)) := by
  rw [oscillatoryTransform, exponent, Real.arsinh_sinh, Complex.exp_re]
  have ht (z : ℂ) : (-(z / 2) / (t : ℂ)) = -z / (2 * (t : ℂ)) := by
    rw [← neg_div, div_div]
  rw [neg_div, ht]
  simp only [← ofReal_ofNat, ← ofReal_mul, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, ← ofReal_pow,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_add, add_zero,
    mul_one]
  rw [neg_div (2 * t) (Real.pi * u), Real.cos_neg]

private lemma oscillatoryTransform_continuous (t : ℝ) :
    Continuous (oscillatoryTransform t) := by
  have ha : Continuous (fun v : ℝ => (Real.arsinh v : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_arsinh
  have hi : Continuous (fun v : ℝ => (Real.pi : ℂ) * (Real.arsinh v : ℂ) * I) :=
    (continuous_const.mul ha).mul continuous_const
  have he : Continuous exponent := ((ha.pow 2).add hi).neg.div_const 2
  exact Complex.continuous_exp.comp (he.div_const (t : ℂ))

private lemma gaussianIntegral_positive (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    0 < ∫ v : ℝ, Real.exp (-(v ^ 2) / (2 * x)) * (oscillatoryTransform t v).re := by
  let σ : ℝ≥0 := NNReal.mk x hx.le
  have hσ : σ ≠ 0 := by
    intro h
    exact hx.ne' (congrArg NNReal.toReal h)
  obtain ⟨hb, hm⟩ := oscillatoryTransform_moment ht
  have h0 : oscillatoryTransform t 0 = 1 := by
    simp [oscillatoryTransform, exponent]
  have hp := gaussianAverage_positive (oscillatoryTransform_continuous t) h0 hb hm σ
  have he : gaussianAverage σ (oscillatoryTransform t) =
      (Real.sqrt (2 * Real.pi * x))⁻¹ *
        (∫ v : ℝ, Real.exp (-(v ^ 2) / (2 * x)) * (oscillatoryTransform t v).re) := by
    unfold gaussianAverage
    rw [integral_gaussianReal_eq_integral_smul hσ, ← integral_const_mul]
    congr 1
    funext v
    have hs : (σ : ℝ) = x := rfl
    simp only [gaussianPDFReal, hs, sub_zero, smul_eq_mul, mul_assoc]
  rw [he] at hp
  exact pos_of_mul_pos_right hp (by positivity)

private theorem main_proof (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    0 < ∫ u : ℝ, Real.exp (-(Real.cosh u ^ 2) / (2 * x)) *
      Real.exp (-(u ^ 2) / (2 * t)) *
        Real.cos (Real.pi * u / (2 * t)) * Real.cosh u := by
  let g (v : ℝ) := Real.exp (-(v^2) / (2*x)) * (oscillatoryTransform t v).re
  have hgp : 0 < ∫ v, g v := gaussianIntegral_positive x t hx ht
  have hs := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_sinh u).hasDerivWithinAt)
    (Real.sinh_strictMono.monotone.monotoneOn univ) g
  simp only [Set.image_univ, Real.sinh_surjective.range_eq, Measure.restrict_univ] at hs
  have hE (u : ℝ) :
      Real.exp (-(Real.cosh u ^ 2) / (2*x)) =
      Real.exp (-(1 : ℝ) / (2*x)) * Real.exp (-(Real.sinh u ^ 2) / (2*x)) := by
    rw [← Real.exp_add]
    congr 1
    rw [show Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq u]]
    ring
  have he (u : ℝ) :
      Real.exp (-(Real.cosh u ^ 2) / (2*x)) * Real.exp (-(u^2) / (2*t)) *
        Real.cos (Real.pi*u / (2*t)) * Real.cosh u =
      Real.exp (-(1 : ℝ) / (2*x)) * (Real.cosh u • g (Real.sinh u)) := by
    rw [hE]
    dsimp [g]
    rw [sinh_substitution_value]
    ring
  calc
    0 < Real.exp (-(1 : ℝ) / (2*x)) * (∫ v, g v) :=
      mul_pos (Real.exp_pos _) hgp
    _ = ∫ u : ℝ, Real.exp (-(Real.cosh u ^ 2) / (2 * x)) *
          Real.exp (-(u ^ 2) / (2 * t)) *
          Real.cos (Real.pi * u / (2 * t)) * Real.cosh u := by
      rw [hs, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun u => (he u).symm)

end OMA.S_mo_234913

theorem OMA.solution : type_of% @OMA.S_mo_234913.main :=
  OMA.S_mo_234913.main_proof
