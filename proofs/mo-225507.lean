import OMAStatements.S_mo_225507
import Mathlib

namespace OMA.S_mo_225507

open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap ComplexOrder ContDiff Topology

private noncomputable def weight (a t : ℝ) : ℝ :=
  Real.exp (-a * Real.cosh t)

private noncomputable def realK (a v : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, weight a t * Real.cos (v * t)

private theorem K_imaginary (a v : ℝ) :
    K ((v : ℂ) * Complex.I) a = (realK a v : ℂ) := by
  unfold K realK
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [show (v : ℂ) * Complex.I * (t : ℂ) = ((v * t : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.ofReal_mul]
  rfl

private theorem sq_le_four_cosh (t : ℝ) : t ^ 2 ≤ 4 * Real.cosh t := by
  have hexp := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) 2
  norm_num at hexp
  have hpos := Real.exp_pos (-|t|)
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  rw [← Real.cosh_abs t, Real.cosh_eq]
  linarith

private noncomputable def tiltedWeight (a b t : ℝ) : ℂ :=
  (Real.exp (-a * Real.cosh t + b * t) : ℂ)

private theorem tiltedWeight_smooth (a b : ℝ) : ContDiff ℝ ∞ (tiltedWeight a b) := by
  change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ fun t => Real.exp (-a * Real.cosh t + b * t))
  exact Complex.ofRealCLM.contDiff.comp (by fun_prop)

private theorem tiltedWeight_deriv (a b : ℝ) :
    deriv (tiltedWeight a b) = fun t =>
      (b : ℂ) * tiltedWeight a b t -
        ((a / 2 : ℝ) : ℂ) * (tiltedWeight a (b + 1) t - tiltedWeight a (b - 1) t) := by
  funext t
  have h := (((Real.hasDerivAt_cosh t).const_mul (-a)).add
    ((hasDerivAt_id t).const_mul b)).exp.ofReal_comp
  change deriv (fun t : ℝ => (Real.exp (-a * Real.cosh t + b * t) : ℂ)) t = _
  rw [show deriv (fun t : ℝ => (Real.exp (-a * Real.cosh t + b * t) : ℂ)) t = _ from h.deriv]
  have hp : -a * Real.cosh t + (b + 1) * t = (-a * Real.cosh t + b * t) + t := by ring
  have hm : -a * Real.cosh t + (b - 1) * t = (-a * Real.cosh t + b * t) + (-t) := by ring
  simp only [tiltedWeight, hp, hm, Real.exp_add, Real.sinh_eq, id_eq, Pi.add_apply,
    mul_one, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

private theorem tiltedWeight_decay {a : ℝ} (ha : 0 < a) (p n : ℕ) (b : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖t‖ ^ p * ‖iteratedDeriv n (tiltedWeight a b) t‖ ≤ C := by
  induction n generalizing b with
  | zero =>
    let q := |b| + 1
    let c := q ^ 2 / a
    refine ⟨(p.factorial : ℝ) * Real.exp c, fun t => ?_⟩
    have hs := sq_le_four_cosh t
    have hbt : b * t ≤ |b| * |t| := (le_abs_self _).trans_eq (abs_mul b t)
    have hquad : q * |t| ≤ a * t ^ 2 / 4 + c := by
      have hh := mul_nonneg ha.le (sq_nonneg (|t| - 2 * q / a))
      have he : a * (|t| - 2 * q / a) ^ 2 = a * |t| ^ 2 - 4 * q * |t| + 4 * c := by
        dsimp [c]
        field_simp
        ring
      rw [he, sq_abs] at hh
      nlinarith only [hh]
    have hc : -a * Real.cosh t + b * t ≤ c - |t| := by
      have hmul := mul_le_mul_of_nonneg_left hs ha.le
      dsimp [q] at hquad
      linarith
    have hp := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) p
    have hfac : (0 : ℝ) < p.factorial := by positivity
    have hp' := (div_le_iff₀ hfac).mp hp
    simp only [iteratedDeriv_zero, tiltedWeight, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      |t| ^ p * Real.exp (-a * Real.cosh t + b * t)
          ≤ (Real.exp |t| * (p.factorial : ℝ)) * Real.exp (c - |t|) :=
        mul_le_mul hp' (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le (by positivity)
      _ = (p.factorial : ℝ) * Real.exp c := by
        rw [mul_comm (Real.exp |t|), mul_assoc, ← Real.exp_add]
        congr 2
        ring
  | succ n ih =>
    obtain ⟨Cb, hb⟩ := ih b
    obtain ⟨Cp, hp⟩ := ih (b + 1)
    obtain ⟨Cm, hm⟩ := ih (b - 1)
    refine ⟨‖(b : ℂ)‖ * Cb + ‖((a / 2 : ℝ) : ℂ)‖ * (Cp + Cm), fun t => ?_⟩
    have hs (c : ℝ) : ContDiffAt ℝ n (tiltedWeight a c) t :=
      (tiltedWeight_smooth a c).contDiffAt.of_le (by exact_mod_cast le_top)
    have hd := (hs (b + 1)).sub (hs (b - 1))
    rw [iteratedDeriv_succ', tiltedWeight_deriv, iteratedDeriv_fun_sub
      (contDiffAt_const.mul (hs b)) (contDiffAt_const.mul hd),
      iteratedDeriv_const_mul _ (hs b), iteratedDeriv_const_mul _ hd,
      iteratedDeriv_fun_sub (hs (b + 1)) (hs (b - 1))]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, mul_add, mul_left_comm (‖t‖ ^ p),
      mul_left_comm (‖t‖ ^ p)]
    gcongr
    · exact hb t
    · exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
        (by simpa only [mul_add] using add_le_add (hp t) (hm t))

private noncomputable def kernel (a : ℝ) (ha : 0 < a) : 𝓢(ℝ, ℂ) where
  toFun := tiltedWeight a 0
  smooth' := tiltedWeight_smooth a 0
  decay' p n := by
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact tiltedWeight_decay ha p n 0

private theorem kernel_apply (a : ℝ) (ha : 0 < a) (t : ℝ) :
    kernel a ha t = (weight a t : ℂ) := by
  change tiltedWeight a 0 t = _
  simp [tiltedWeight, weight]

private theorem weight_integrable {a : ℝ} (ha : 0 < a) : Integrable (weight a) := by
  have h := (kernel a ha).integrable (μ := volume).norm
  unfold weight
  simpa only [kernel_apply, Complex.norm_real, Real.norm_eq_abs, weight,
    abs_of_pos (Real.exp_pos _)] using h

private theorem realK_integrand_bound (a v t : ℝ) :
    ‖weight a t * Real.cos (v * t)‖ ≤ weight a t := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < weight a t from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private theorem realK_integrable {a : ℝ} (ha : 0 < a) (v : ℝ) :
    Integrable (fun t => weight a t * Real.cos (v * t)) := by
  apply (weight_integrable ha).mono'
  · exact (by unfold weight; fun_prop : Continuous _).aestronglyMeasurable
  · exact ae_of_all _ (realK_integrand_bound a v)

private theorem realK_continuous {a : ℝ} (ha : 0 < a) : Continuous (realK a) := by
  unfold realK
  refine continuous_of_dominated (bound := weight a) (fun v => ?_)
    (fun v => ae_of_all _ (realK_integrand_bound a v))
    (weight_integrable ha).integrableOn (ae_of_all _ fun t => ?_)
  · exact (by unfold weight; fun_prop : Continuous _).aestronglyMeasurable
  · fun_prop

private theorem weight_integral_pos {a l u : ℝ} (ha : 0 < a) (hlu : l < u) :
    0 < ∫ t : ℝ in Ioo l u, weight a t := by
  rw [integral_pos_iff_support_of_nonneg (f := weight a) (fun t => (Real.exp_pos _).le)
    (weight_integrable ha).integrableOn]
  have hsupport : Function.support (weight a) = univ :=
    Set.eq_univ_of_forall fun t => (Real.exp_pos _).ne'
  rw [hsupport, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)

private theorem realK_zero_pos {a : ℝ} (ha : 0 < a) : 0 < realK a 0 := by
  simp only [realK, zero_mul, Real.cos_zero, mul_one]
  refine (weight_integral_pos ha (show (0 : ℝ) < 1 by norm_num)).trans_le ?_
  exact setIntegral_mono_set (weight_integrable ha).integrableOn
    (ae_of_all _ fun t => (Real.exp_pos _).le) (ae_of_all _ fun t ht => ht.1)

private theorem fourier_kernel (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    𝓕 (kernel a ha : ℝ → ℂ) ξ = ((2 * realK a (2 * Real.pi * ξ) : ℝ) : ℂ) := by
  let w : ℝ → ℂ := fun t =>
    Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) * (weight a t : ℂ)
  have hw : Integrable w := by
    apply (weight_integrable ha).mono'
    · have hc : Continuous (fun t : ℝ => (-2 * Real.pi * t * ξ : ℝ)) := by fun_prop
      have hwc : Continuous (weight a) := by unfold weight; fun_prop
      exact ((Complex.continuous_ofReal.comp hc).mul continuous_const).cexp.mul
        (Complex.continuous_ofReal.comp hwc) |>.aestronglyMeasurable
    · filter_upwards with t
      simp [w, Complex.norm_exp, Complex.mul_re, weight]
  have hneg : Integrable (fun t => w (-t)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).mpr hw
  have hsum (t : ℝ) : w t + w (-t) =
      ((2 * (weight a t * Real.cos ((2 * Real.pi * ξ) * t)) : ℝ) : ℂ) := by
    have harg : -2 * Real.pi * t * ξ = -((2 * Real.pi * ξ) * t) := by ring
    have harg' : -2 * Real.pi * (-t) * ξ = (2 * Real.pi * ξ) * t := by ring
    dsimp only [w]
    rw [harg, harg']
    simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, weight, Real.cosh_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_cos]
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, kernel_apply]
  change (∫ t, w t) = _
  calc
    (∫ t, w t) = (∫ t in Ioi 0, w t) + ∫ t in Iic 0, w t := by
      simpa only [compl_Ioi] using (integral_add_compl measurableSet_Ioi hw).symm
    _ = ∫ t in Ioi 0, (w t + w (-t)) := by
      rw [integral_add hw.integrableOn hneg.integrableOn, integral_comp_neg_Ioi, neg_zero]
    _ = _ := by
      simp_rw [hsum, integral_complex_ofReal, integral_const_mul, realK]

private noncomputable def entireWeight (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * Complex.cosh z)

private theorem entireWeight_smooth (a : ℝ) : ContDiff ℂ ∞ (entireWeight a) := by
  unfold entireWeight
  fun_prop

private theorem real_derivatives_entire {f : ℂ → ℂ} (hf : ContDiff ℂ ∞ f) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun t : ℝ => f t) t = iteratedDeriv n f (t : ℂ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hd : Differentiable ℂ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top (n := n))
    exact (hd (t : ℂ)).hasDerivAt.comp_ofReal.deriv

private noncomputable def imaginaryWeight (a : ℝ) (z : ℂ) : ℂ :=
  entireWeight a (Complex.I * z)

private theorem imaginaryWeight_smooth (a : ℝ) : ContDiff ℂ ∞ (imaginaryWeight a) := by
  exact (entireWeight_smooth a).comp (by fun_prop)

private theorem imaginaryWeight_deriv_integral (a : ℝ) (ha : 0 < a) (n : ℕ) :
    iteratedDeriv n (imaginaryWeight a) 0 =
      ∫ ξ : ℝ, (((2 * Real.pi * ξ) ^ n : ℝ) : ℂ) * 𝓕 (kernel a ha : ℝ → ℂ) ξ := by
  let f := kernel a ha
  let h : 𝓢(ℝ, ℂ) := 𝓕 f
  have hround : (fun t : ℝ => entireWeight a t) = 𝓕 (h : ℝ → ℂ) := by
    funext t
    have hfi : Integrable (𝓕 (f : ℝ → ℂ)) := h.integrable
    have hi := congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) (-t)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hi
    change 𝓕 (h : ℝ → ℂ) t = f (-t) at hi
    rw [hi, show f (-t) = (weight a (-t) : ℂ) from kernel_apply a ha (-t), weight, Real.cosh_neg]
    simp [entireWeight, Complex.ofReal_exp, Complex.ofReal_cosh]
  have hi (j : ℕ) (hj : j ≤ (⊤ : ℕ∞)) :
      Integrable (fun ξ : ℝ => ξ ^ j • h ξ) := by
    apply (h.integrable_pow_mul volume j).mono'
    · exact (continuous_id.pow j |>.smul h.continuous).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_smul, norm_pow]
  unfold imaginaryWeight
  have hs : ContDiff ℂ n (entireWeight a) := (entireWeight_smooth a).of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_comp_const_mul hs]
  dsimp only
  rw [mul_zero, ← Complex.ofReal_zero, ← real_derivatives_entire (entireWeight_smooth a), hround,
    Real.iteratedDeriv_fourier hi (by exact le_top), Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, one_mul]
  rw [← mul_assoc, ← mul_pow, Complex.ofReal_pow]
  congr 2
  push_cast
  calc
    Complex.I * (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
        (-2 * (Real.pi : ℂ) * (t : ℂ)) * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private theorem imaginaryWeight_deriv_nonneg (a : ℝ) (ha : 0 < a)
    (hK : ∀ v, 0 ≤ realK a v) (n : ℕ) : 0 ≤ iteratedDeriv n (imaginaryWeight a) 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [imaginaryWeight_deriv_integral a ha n]
    simp_rw [fourier_kernel, ← Complex.ofReal_mul, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr <| integral_nonneg fun t =>
      mul_nonneg (hn.pow_nonneg _) (mul_nonneg (by norm_num) (hK _))
  · have heven : (fun z => imaginaryWeight a (-z)) = imaginaryWeight a := by
      funext z
      simp [imaginaryWeight, entireWeight, mul_neg, Complex.cosh_neg]
    have h := iteratedDeriv_comp_neg n (imaginaryWeight a) 0
    rw [heven, neg_zero, smul_eq_mul, hn.neg_one_pow, neg_one_mul] at h
    have hz : iteratedDeriv n (imaginaryWeight a) 0 = 0 := by linear_combination h / 2
    rw [hz]

private theorem realK_exists_neg {a : ℝ} (ha : 0 < a) : ∃ v, realK a v < 0 := by
  by_contra! hK
  let g := imaginaryWeight a
  let d : ℂ → ℂ := fun z => g (2 * z) - g z
  have hgs {n : ℕ∞ω} (hn : n ≤ ∞) : ContDiff ℂ n g := (imaginaryWeight_smooth a).of_le hn
  have hd (n : ℕ) : 0 ≤ iteratedDeriv n d 0 := by
    change 0 ≤ iteratedDeriv n (fun z : ℂ => g (2 * z) - g z) 0
    have hs : ContDiff ℂ n g := hgs (by exact_mod_cast le_top)
    have hdouble : ContDiff ℂ n (fun z : ℂ => g (2 * z)) :=
      hs.comp (by fun_prop : ContDiff ℂ n (fun z : ℂ => 2 * z))
    rw [iteratedDeriv_fun_sub hdouble.contDiffAt hs.contDiffAt, iteratedDeriv_comp_const_mul hs]
    dsimp only
    rw [mul_zero, ← sub_one_mul]
    refine mul_nonneg ?_ (imaginaryWeight_deriv_nonneg a ha hK n)
    rw [show (2 : ℂ) ^ n - 1 = (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hdiff : Differentiable ℂ d := by
    have hg' := (hgs (n := 1) (by decide)).differentiable one_ne_zero
    exact (hg'.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 2 * z))).sub hg'
  have h := hdiff.nonneg_of_iteratedDeriv_nonneg hd (z := (Real.pi : ℂ))
    (Complex.zero_le_real.mpr Real.pi_pos.le)
  have hg (r : ℝ) : g (r : ℂ) = (Real.exp (-a * Real.cos r) : ℂ) := by
    simp [g, imaginaryWeight, entireWeight, mul_comm Complex.I, Complex.cosh_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]
  change 0 ≤ g (2 * (Real.pi : ℂ)) - g (Real.pi : ℂ) at h
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hg, hg, Real.cos_two_pi, Real.cos_pi,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h
  have hp : Real.exp (-a) < Real.exp a := Real.exp_lt_exp.mpr (by linarith)
  simp at h
  linarith

-- At large argument the positive part near the origin dominates the tail.
private theorem realK_eventually_pos_witness (v : ℝ) : ∃ x > 0, 0 < realK x v := by
  let b := Real.pi / (3 * (|v| + 1))
  have hb : 0 < b := by dsimp [b]; positivity [Real.pi_pos]
  have hcos (t : ℝ) (ht : 0 ≤ t) (htb : t ≤ b) : 1 / 2 ≤ Real.cos (v * t) := by
    have hbound : |v * t| ≤ Real.pi / 3 := calc
      |v * t| = |v| * t := by rw [abs_mul, abs_of_nonneg ht]
      _ ≤ (|v| + 1) * b := mul_le_mul (by linarith) htb ht (by positivity)
      _ = Real.pi / 3 := by
        dsimp [b]
        field_simp
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (v * t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hbound
  let c := Real.cosh b
  let d := c - Real.cosh (b / 2)
  have hd : 0 < d := by
    apply sub_pos.mpr
    rw [Real.cosh_lt_cosh, abs_of_pos hb, abs_of_pos (half_pos hb)]
    linarith
  let S := Ioi (0 : ℝ)
  let U := Ioo (0 : ℝ) (b / 2)
  let M := ∫ t in U, weight 1 t
  let C := ∫ t in S, weight 1 t
  have hM : 0 < M := weight_integral_pos one_pos (half_pos hb)
  let s := max 1 (2 * (C + 1) / (M * d))
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
  have hs' : 2 * (C + 1) ≤ s * (M * d) :=
    (div_le_iff₀ (mul_pos hM hd)).mp (le_max_right _ _)
  let B := Real.exp (s * d) / 2
  have hlarge : C < B * M := by
    have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s * d)) hM.le
    dsimp [B]
    nlinarith only [hx, hs', hM]
  have hscaled (t : ℝ) :
      Real.exp (s * c) * (weight (s + 1) t * Real.cos (v * t)) =
        Real.exp (s * (c - Real.cosh t)) * weight 1 t * Real.cos (v * t) := by
    dsimp [weight]
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hpoint (t : ℝ) (ht : t ∈ S) :
      B * U.indicator (weight 1) t - weight 1 t ≤
        Real.exp (s * c) * (weight (s + 1) t * Real.cos (v * t)) := by
    rw [hscaled]
    have ht' : 0 < t := ht
    have hweight : 0 < weight 1 t := Real.exp_pos _
    by_cases htb : t < b / 2
    · rw [indicator_of_mem (show t ∈ U from ⟨ht', htb⟩)]
      have hd' : s * d ≤ s * (c - Real.cosh t) := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        apply sub_le_sub_left
        exact Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos ht', abs_of_pos (half_pos hb)]
          exact htb.le)
      calc
        B * weight 1 t - weight 1 t ≤ B * weight 1 t := sub_le_self _ hweight.le
        _ = (Real.exp (s * d) * weight 1 t) * (1 / 2) := by dsimp [B]; ring
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd') hweight.le)
          (hcos t ht'.le (by linarith)) (by norm_num)
          (mul_nonneg (Real.exp_pos _).le hweight.le)
    · rw [indicator_of_notMem (show t ∉ U from fun htU => htb htU.2), mul_zero, zero_sub]
      by_cases htb' : t ≤ b
      · have hcos' : 0 ≤ Real.cos (v * t) := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
          (hcos t ht'.le htb')
        exact (neg_nonpos.mpr hweight.le).trans
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hweight.le) hcos')
      · have hc : c ≤ Real.cosh t := Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos hb, abs_of_pos ht']
          exact (lt_of_not_ge htb').le)
        have he : Real.exp (s * (c - Real.cosh t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hc))
        have hmul := mul_le_of_le_one_left hweight.le he
        calc
          -weight 1 t ≤ -(Real.exp (s * (c - Real.cosh t)) * weight 1 t) := neg_le_neg hmul
          _ = (Real.exp (s * (c - Real.cosh t)) * weight 1 t) * (-1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _)
            (mul_nonneg (Real.exp_pos _).le hweight.le)
  have hw : Integrable (weight 1) := weight_integrable one_pos
  have hU : MeasurableSet U := measurableSet_Ioo
  have hsub : U ⊆ S := fun _ ht => ht.1
  have hsx : 0 < s + 1 := by positivity
  have hB : Integrable (fun t => B * U.indicator (weight 1) t) := (hw.indicator hU).const_mul _
  have hintegral :
      B * M - C ≤ Real.exp (s * c) * realK (s + 1) v := by
    have h := integral_mono_ae
      (μ := volume.restrict S)
      (hB.sub hw).integrableOn
      ((realK_integrable hsx v).const_mul (Real.exp (s * c))).integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpoint))
    simp only [Pi.sub_apply] at h
    rw [integral_sub hB.integrableOn hw.integrableOn, integral_const_mul,
      integral_indicator hU, Measure.restrict_restrict_of_subset hsub, integral_const_mul] at h
    exact h
  refine ⟨s + 1, hsx, ?_⟩
  exact pos_of_mul_pos_right ((sub_pos.mpr hlarge).trans_le hintegral) (Real.exp_pos _).le

private theorem realK_zero_sequence {a : ℝ} (ha : 0 < a) :
    ∃ v : ℝ, ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 v) ∧
      realK a v = 0 ∧ ∀ n, 0 < realK a (u n) := by
  obtain ⟨w, hw⟩ := realK_exists_neg ha
  have h0 := realK_zero_pos ha
  let c (n : ℕ) := realK a 0 / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 < c n := div_pos h0 (by positivity)
  have hle (n : ℕ) : c n ≤ realK a 0 :=
    div_le_self h0.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hv (n : ℕ) : c n ∈ (realK a) '' (uIcc 0 w) :=
    intermediate_value_uIcc (realK_continuous ha).continuousOn
      (mem_uIcc.mpr (Or.inr ⟨hw.le.trans (hc n).le, hle n⟩))
  choose u hu heq using hv
  obtain ⟨v, -, φ, hφ, ht⟩ := isCompact_uIcc.tendsto_subseq hu
  have hz : Tendsto c atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (realK a 0)).comp
      (tendsto_add_atTop_nat 1) using 1
    funext n
    simp [c]
  have hvzero : realK a v = 0 := by
    apply tendsto_nhds_unique ((realK_continuous ha).continuousAt.tendsto.comp ht)
    have hcv := hz.comp hφ.tendsto_atTop
    convert hcv using 1
    funext n
    exact heq (φ n)
  exact ⟨v, u ∘ φ, ht, hvzero, fun n => (heq (φ n)).symm ▸ hc (φ n)⟩

private theorem bound_failure (δ : ℝ) (hδ : δ < 1 / 2) (P : Polynomial ℝ) :
    ∃ μ : ℂ, ∃ y : ℝ,
      -(1 / 2 : ℝ) + δ < μ.re ∧ μ.re < 1 / 2 - δ ∧
      0 < y ∧ K μ (2 * Real.pi) ≠ 0 ∧
      P.eval μ.im <
        Real.sqrt y * ‖K μ (2 * Real.pi * y)‖ / ‖K μ (2 * Real.pi)‖ := by
  let a := 2 * Real.pi
  have ha : 0 < a := by dsimp [a]; positivity [Real.pi_pos]
  obtain ⟨v, u, hu, hz, hpos⟩ := realK_zero_sequence ha
  obtain ⟨x, hx, hv⟩ := realK_eventually_pos_witness v
  let y := x / a
  have hy : 0 < y := div_pos hx ha
  have hay : a * y = x := by dsimp [y]; field_simp
  have hnum : 0 < Real.sqrt y * |realK x v| := mul_pos (Real.sqrt_pos.2 hy) (abs_pos.2 hv.ne')
  let D := fun w : ℝ => Real.sqrt y * |realK x w| - P.eval w * realK a w
  have hD : Continuous D :=
    (continuous_const.mul (realK_continuous hx).abs).sub
      (P.continuous.mul (realK_continuous ha))
  have hDv : 0 < D v := by simpa [D, hz] using hnum
  have hdn : Tendsto (D ∘ u) atTop (𝓝 (D v)) := hD.continuousAt.tendsto.comp hu
  obtain ⟨n, hn⟩ := (hdn.eventually (Ioi_mem_nhds hDv)).exists
  have hdn' : 0 < D (u n) := hn
  refine ⟨(u n : ℂ) * Complex.I, y, ?_, ?_, hy, ?_, ?_⟩
  · simp [Complex.mul_re]
    linarith
  · simp [Complex.mul_re]
    linarith
  · change K ((u n : ℂ) * Complex.I) a ≠ 0
    rw [K_imaginary, Complex.ofReal_ne_zero]
    exact (hpos n).ne'
  · change P.eval (((u n : ℂ) * Complex.I).im) <
      Real.sqrt y * ‖K ((u n : ℂ) * Complex.I) (a * y)‖ /
        ‖K ((u n : ℂ) * Complex.I) a‖
    rw [hay, K_imaginary, K_imaginary]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hpos n)]
    exact (lt_div_iff₀ (hpos n)).mpr (sub_pos.mp hdn')

end OMA.S_mo_225507

open OMA.S_mo_225507

theorem OMA.solution : type_of% @OMA.S_mo_225507.main := by
  intro δ _ _
  constructor
  · intro h
    obtain ⟨μ, y, hlo, hhi, _⟩ := h 0
    linarith
  · exact bound_failure δ
