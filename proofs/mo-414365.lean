import OMAStatements.S_mo_414365

open Complex Filter Set MeasureTheory Topology
open scoped Interval ComplexConjugate

namespace OMA.ZetaContour

open OMA.S_mo_414365

noncomputable def line (a t : ℝ) : ℂ := (a : ℂ) + t * I

@[simp] lemma line_re (a t : ℝ) : (line a t).re = a := by simp [line]
@[simp] lemma line_im (a t : ℝ) : (line a t).im = t := by simp [line, mul_im]

/- The Dirichlet series with interval-integral corrections extends across Re z = 1. -/

noncomputable def inversePower (x : ℝ) (z : ℂ) : ℂ := exp (-(Real.log x : ℂ) * z)

lemma inversePower_eq {x : ℝ} (hx : 0 < x) (z : ℂ) :
    inversePower x z = (x : ℂ) ^ (-z) := by
  rw [inversePower, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  ring_nf

lemma norm_inversePower {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ‖inversePower x z‖ = x ^ (-z.re) := by
  rw [inversePower_eq hx, norm_cpow_eq_rpow_re_of_pos hx, neg_re]

lemma inversePower_deriv {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun x : ℝ => inversePower x z) (-z * inversePower x (z+1)) x := by
  have hl := (Real.hasDerivAt_log hx.ne').ofReal_comp
  have he := ((hl.neg).mul_const z).cexp
  convert he using 1
  · rfl
  change -z * exp (-(Real.log x : ℂ) * (z+1)) =
    exp (-(Real.log x : ℂ) * z) * (-(↑x⁻¹ : ℂ) * z)
  rw [show -(Real.log x : ℂ) * (z + 1) =
    -(Real.log x : ℂ) * z + -(Real.log x : ℂ) by ring, exp_add, ← ofReal_neg,
    ← ofReal_exp, Real.exp_neg, Real.exp_log hx, ofReal_inv]
  ring

lemma residual_primitive_deriv {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun x : ℝ => inversePower x (z-1)) ((1-z) * inversePower x z) x := by
  convert inversePower_deriv hx (z-1) using 1 <;> ring_nf

noncomputable def residual (n : ℕ) (z : ℂ) : ℂ :=
  (z-1) * inversePower (n+1) z + (inversePower (n+2) (z-1) - inversePower (n+1) (z-1))

lemma residual_bound (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    ‖residual n z‖ ≤ ‖z-1‖ * ‖z‖ * ((n : ℝ)+1) ^ (-z.re-1) := by
  let a : ℝ := n+1
  let b : ℝ := n+2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hba : b-a = 1 := by dsimp [a,b]; ring
  have hcont : ContinuousOn (fun x => inversePower x z) (Icc a b) :=
    fun x hx => (inversePower_deriv (ha.trans_le hx.1) z).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun x => inversePower x z) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => residual_primitive_deriv (ha.trans_le ((uIcc_of_le hab ▸ hx).1)) z)
    (hint.const_mul (1-z))
  rw [intervalIntegral.integral_const_mul] at hd
  have hres : residual n z =
      (z-1) * (∫ x in a..b, inversePower a z - inversePower x z) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, hba, one_smul]
    change (z-1) * inversePower a z + (inversePower b (z-1) - inversePower a (z-1)) = _
    rw [← hd]
    ring
  have hdiff (x : ℝ) (hx : x ∈ Icc a b) :
      ‖inversePower x z - inversePower a z‖ ≤ ‖z‖ * a ^ (-z.re-1) := by
    have hv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => inversePower u z) (f' := fun u => -z * inversePower u (z+1))
      (C := ‖z‖ * a ^ (-z.re-1))
      (fun u hu => (inversePower_deriv (ha.trans_le hu.1) z).hasDerivWithinAt)
      (fun u hu => by
        rw [norm_mul, norm_neg, norm_inversePower (ha.trans_le hu.1), add_re, one_re, neg_add]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha hu.1 (by linarith)) (norm_nonneg _))
      ⟨le_rfl, hab⟩ hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hv
    exact hv.trans (by
      conv_rhs => rw [← mul_one (‖z‖ * a ^ (-z.re-1))]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity))
  rw [hres, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hB := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := ‖z‖ * a ^ (-z.re-1)) (f := fun x => inversePower a z - inversePower x z) (by
      intro x hx
      rw [norm_sub_rev]
      exact hdiff x (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx))
  simpa [hba] using hB

lemma residual_bound_of (a : ℝ) (ha : 0 < a) (n : ℕ) (z : ℂ) (hz : a ≤ z.re) :
    ‖residual n z‖ ≤ ‖z-1‖ * ‖z‖ * ((n : ℝ)+1) ^ (-a-1) :=
  (residual_bound n z (ha.trans_le hz)).trans <|
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)) (by positivity)

lemma summable_rpow_succ {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => ((n : ℝ)+1) ^ (-a-1)) := by
  exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow (p := -a-1) |>.mpr (by linarith)) |>.congr
    (by intro n; push_cast; rfl)

lemma summable_norm_residual {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n => ‖residual n z‖) :=
  ((summable_rpow_succ hz).mul_left (‖z-1‖ * ‖z‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => residual_bound n z hz)

noncomputable def regularNumerator (z : ℂ) : ℂ := 1 + ∑' n, residual n z

lemma differentiable_regularNumerator :
    DifferentiableOn ℂ regularNumerator {z | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  let U : Set ℂ := {w | z.re / 2 < w.re ∧ ‖w‖ < ‖z‖ + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℂ (fun w => ∑' n, residual n w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_rpow_succ (half_pos hz)).mul_left ((‖z‖+2)*(‖z‖+1))) ?_ hU ?_
    · intro n
      apply Differentiable.differentiableOn
      unfold residual inversePower
      fun_prop
    · intro n w hw
      have hw₁ : z.re / 2 < w.re := hw.1
      have hw₂ : ‖w‖ < ‖z‖ + 1 := hw.2
      have hw₃ := norm_sub_le w (1 : ℂ)
      rw [norm_one] at hw₃
      have hw₄ : ‖w-1‖ ≤ ‖z‖+2 := by linarith
      exact (residual_bound_of _ (half_pos hz) n w hw₁.le).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul hw₄ hw₂.le (norm_nonneg _) (by positivity))
          (by positivity)
  exact (differentiableAt_const (c := (1 : ℂ))).add
    (hdiff.differentiableAt (hU.mem_nhds hzU)) |>.differentiableWithinAt

lemma inversePower_succ_eq (n : ℕ) (z : ℂ) :
    inversePower ((n : ℝ)+1) z = 1 / ((n : ℂ)+1)^z := by
  rw [inversePower_eq (by positivity), cpow_neg, one_div]
  push_cast
  rfl

lemma zeta_eq_tsum_inversePower {z : ℂ} (hz : 1 < z.re) :
    riemannZeta z = ∑' n : ℕ, inversePower ((n : ℝ)+1) z := by
  simp [inversePower_succ_eq, zeta_eq_tsum_one_div_nat_add_one_cpow hz]

lemma summable_inversePower {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n : ℕ => inversePower ((n : ℝ)+1) z) := by
  apply Summable.of_norm
  have h := summable_rpow_succ (sub_pos.mpr hz)
  simp only [neg_sub, sub_sub_cancel_left] at h
  exact h.congr (fun n => by rw [norm_inversePower (by positivity)])

lemma sum_residual (z : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, residual n z =
      (z-1) * (∑ n ∈ Finset.range N, inversePower ((n : ℝ)+1) z) +
        (inversePower ((N : ℝ)+1) (z-1) - 1) := by
  simp only [residual, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have h := Finset.sum_range_sub' (fun n : ℕ => inversePower ((n : ℝ)+1) (z-1)) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, inversePower, Real.log_one,
    ofReal_zero, neg_zero, zero_mul, exp_zero] at h ⊢
  have hr (i : ℕ) : (i : ℝ) + 1 + 1 = (i : ℝ) + 2 := by ring
  simp only [hr] at h
  have hn := congrArg Neg.neg h
  rw [← Finset.sum_neg_distrib] at hn
  simpa only [neg_sub] using hn

lemma regularNumerator_eq_right {z : ℂ} (hz : 1 < z.re) :
    regularNumerator z = (z-1) * riemannZeta z := by
  have h1 : Tendsto (fun n : ℕ => inversePower ((n : ℝ)+1) (z-1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbase : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert (tendsto_rpow_neg_atTop (sub_pos.mpr hz)).comp hbase using 1
    ext n
    simp [norm_inversePower (by positivity : 0 < (n : ℝ)+1)]
  have h2 := (summable_inversePower hz).hasSum.tendsto_sum_nat
  rw [← zeta_eq_tsum_inversePower hz] at h2
  have ht : Tendsto (fun _ : ℕ => z-1) atTop (𝓝 (z-1)) := tendsto_const_nhds
  have h3 := (ht.mul h2).add (h1.sub (tendsto_const_nhds (x := (1:ℂ))))
  have h4 := (summable_norm_residual (zero_lt_one.trans hz)).of_norm.hasSum.tendsto_sum_nat
  simp only [sum_residual] at h4
  unfold regularNumerator
  rw [tendsto_nhds_unique h4 h3]
  ring

noncomputable def regularized (z : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w-1) * riemannZeta w) 1 1 z

lemma differentiable_regularized : DifferentiableOn ℂ regularized univ :=
  (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (univ_mem : (univ : Set ℂ) ∈ 𝓝 1)).mp
    ⟨by
      have hd : DifferentiableOn ℂ (fun z : ℂ => (z-1) * riemannZeta z) (univ \ {1}) := by
        intro z hz
        exact ((differentiableAt_id.sub (differentiableAt_const _)).mul
          (differentiableAt_riemannZeta (by simpa using hz))).differentiableWithinAt
      exact hd.congr (fun z hz => Function.update_of_ne (by simpa using hz) _ _),
     continuousAt_update_same.mpr riemannZeta_residue_one⟩

lemma regularNumerator_eq_regularized {z : ℂ} (hz : 0 < z.re) :
    regularNumerator z = regularized z := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (differentiable_regularNumerator.analyticOnNhd (isOpen_lt continuous_const continuous_re))
    (differentiable_regularized.mono (subset_univ _)
      |>.analyticOnNhd (isOpen_lt continuous_const continuous_re))
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num) ?_ hz
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (2:ℂ) ∈ {z | 1 < re z} by norm_num)] with w hw
  change 1 < w.re at hw
  have hw1 : w ≠ 1 := by intro h; simp [h] at hw
  simp only [regularized, Function.update_of_ne hw1, regularNumerator_eq_right hw]

noncomputable def normalizedZeta (z : ℂ) : ℂ := regularNumerator z / z

lemma normalizedZeta_eq {z : ℂ} (hz : 0 < z.re) (h1 : z ≠ 1) :
    normalizedZeta z = ((z-1)/z) * riemannZeta z := by
  simp only [normalizedZeta, regularNumerator_eq_regularized hz, regularized, Function.update_of_ne h1]
  ring

lemma differentiable_normalizedZeta {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ normalizedZeta z :=
  (differentiable_regularNumerator.differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hz)).div differentiableAt_id
      (by intro h; simp [h] at hz)

noncomputable def boundConstant : ℝ := ∑' n : ℕ, ((n : ℝ)+1) ^ (-(1/2 : ℝ)-1)

lemma boundConstant_nonneg : 0 ≤ boundConstant := tsum_nonneg (fun _ => by positivity)

lemma norm_regularNumerator {z : ℂ} (hz : 1/2 ≤ z.re) :
    ‖regularNumerator z‖ ≤ 1 + ‖z-1‖ * ‖z‖ * boundConstant := by
  have hz0 : 0 < z.re := by linarith
  unfold regularNumerator
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  apply add_le_add_right
  refine (norm_tsum_le_tsum_norm (summable_norm_residual hz0)).trans ?_
  rw [boundConstant, ← tsum_mul_left]
  exact (summable_norm_residual hz0).tsum_le_tsum
    (fun n => residual_bound_of _ (by norm_num) n z hz)
    ((summable_rpow_succ (a := 1/2) (by norm_num)).mul_left _)

lemma norm_normalizedZeta {z : ℂ} (hz : 1/2 ≤ z.re) :
    ‖normalizedZeta z‖ ≤ 2 + ‖z-1‖ * boundConstant := by
  have hzn : 1/2 ≤ ‖z‖ := hz.trans (re_le_norm z)
  have hzp : 0 < ‖z‖ := by linarith
  rw [normalizedZeta, norm_div]
  apply (div_le_iff₀ hzp).mpr
  calc
    _ ≤ 1 + ‖z-1‖ * ‖z‖ * boundConstant := norm_regularNumerator hz
    _ ≤ (2 + ‖z-1‖ * boundConstant) * ‖z‖ := by nlinarith only [hzn]

lemma norm_normalizedZeta_line {R x : ℝ} (hR : 1/2 ≤ R) (hx : x ∈ Icc (1/2) R) (t : ℝ) :
    ‖normalizedZeta (line x t)‖ ≤ (2+(R+1)*boundConstant) * (1+|t|) := by
  have h := norm_normalizedZeta (z := line x t) (by simpa using hx.1)
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hR0 : 0 ≤ R := by linarith
  have ht : 0 ≤ |t| := abs_nonneg t
  have hn : ‖line x t - 1‖ ≤ R + |t| + 1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    apply add_le_add_left
    exact (norm_add_le _ _).trans (by
      simp [line, norm_mul, abs_of_nonneg hx0, Real.norm_eq_abs, hx.2])
  apply h.trans
  have H := mul_le_mul_of_nonneg_right hn boundConstant_nonneg
  have H' := mul_nonneg (mul_nonneg hR0 boundConstant_nonneg) ht
  nlinarith only [H, H', ht]

@[simp] lemma conj_line (a t : ℝ) : conj (line a t) = line a (-t) := by
  simp [line, mul_neg]

lemma norm_zeta_on_critical (t : ℝ) :
    ‖normalizedZeta (line (1/2) t)‖ = ‖riemannZeta (line (1/2) t)‖ := by
  let z := line (1/2) t
  have hre : z.re = 1/2 := line_re _ _
  have hz1 : z ≠ 1 := by intro h; rw [h, one_re] at hre; norm_num at hre
  have hz0 : ‖z‖ ≠ 0 := by
    have := re_le_norm z
    rw [hre] at this
    linarith
  have hconj : z-1 = -(conj z) := by apply Complex.ext <;> simp [z, sub_re, sub_im] <;> norm_num <;> linarith
  change ‖normalizedZeta z‖ = _
  rw [normalizedZeta_eq (by linarith) hz1, norm_mul, norm_div, hconj, norm_neg,
    norm_conj, div_self hz0, one_mul]

lemma normalizedZeta_conj (z : ℂ) (hz : 0 < z.re) :
    normalizedZeta (conj z) = conj (normalizedZeta z) := by
  have hterm (n : ℕ) : residual n (conj z) = conj (residual n z) := by
    simp only [residual, inversePower, map_add, map_mul, map_sub, map_neg, map_one, conj_ofReal,
      ← exp_conj]
  unfold normalizedZeta regularNumerator
  rw [map_div₀, map_add, map_one]
  congr 2
  simp_rw [hterm]
  exact (conjCLE.toContinuousLinearMap.map_tsum (summable_norm_residual hz).of_norm).symm

lemma norm_zeta_critical_neg (t : ℝ) :
    ‖riemannZeta (line (1/2) (-t))‖ = ‖riemannZeta (line (1/2) t)‖ := by
  rw [← norm_zeta_on_critical, ← norm_zeta_on_critical, ← conj_line, normalizedZeta_conj,
    norm_conj]
  norm_num

/- Far to the right, the first Dirichlet term dominates uniformly in height. -/

lemma zeta_close_bound {z : ℂ} (hz : 2 ≤ z.re) :
    ‖riemannZeta z - 1‖ ≤
      (∑' n : ℕ, ((n : ℝ)+2) ^ (-2 : ℝ)) * (2 : ℝ) ^ (2-z.re) := by
  have hz1 : 1 < z.re := by linarith
  have hsum := (summable_inversePower hz1).tsum_eq_zero_add
  rw [← zeta_eq_tsum_inversePower hz1] at hsum
  simp only [Nat.cast_zero, zero_add, inversePower, Real.log_one, ofReal_zero, neg_zero,
    zero_mul, exp_zero] at hsum
  have hsucc (n : ℕ) : ((n+1 : ℕ) : ℝ)+1 = (n : ℝ)+2 := by push_cast; ring
  simp only [hsucc] at hsum
  rw [hsum, add_sub_cancel_left]
  have hs : Summable (fun n : ℕ => ((n : ℝ)+2) ^ (-2 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow (p := -2) |>.mpr (by norm_num))
  have hbound (n : ℕ) : ‖exp (-(Real.log ((n : ℝ)+2) : ℂ) * z)‖ ≤
      ((n : ℝ)+2) ^ (-2 : ℝ) * (2 : ℝ) ^ (2-z.re) := by
    change ‖inversePower ((n : ℝ)+2) z‖ ≤ _
    rw [norm_inversePower (by positivity), show -z.re = -2+(2-z.re) by ring,
      Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)) (by positivity)
  have hn := (hs.mul_right ((2 : ℝ) ^ (2-z.re))).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm hn).trans (by
    rw [← tsum_mul_right]
    exact hn.tsum_le_tsum hbound (hs.mul_right _))

lemma normalizedZeta_tendsto_one : Tendsto normalizedZeta (comap re atTop) (𝓝 1) := by
  let F := comap re (atTop : Filter ℝ)
  have hre : Tendsto re F atTop := tendsto_comap
  have hRe : ∀ᶠ z in F, 2 ≤ z.re := hre.eventually (eventually_ge_atTop 2)
  have hpow : Tendsto (fun z : ℂ => (2 : ℝ) ^ (2-z.re)) F (𝓝 0) := by
    have hb : Tendsto (fun z : ℂ => z.re-2) F atTop :=
      tendsto_atTop_add_const_right F (-2) hre
    have hh := (tendsto_rpow_atTop_of_base_lt_one (1/2 : ℝ) (by norm_num) (by norm_num)).comp hb
    refine hh.congr' ?_
    filter_upwards [] with z
    simp only [Function.comp_def]
    rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      show (2 : ℝ)-z.re = -(z.re-2) by ring, Real.rpow_neg (by norm_num)]
  have hzeta : Tendsto riemannZeta F (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hpow.const_mul (∑' n : ℕ, ((n : ℝ)+2) ^ (-2 : ℝ)))
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · exact hRe.mono (fun _ hz => zeta_close_bound hz)
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) F atTop :=
    tendsto_atTop_mono' F (Eventually.of_forall re_le_norm) hre
  have hinv : Tendsto (fun z : ℂ => z⁻¹) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simp only [norm_inv]
      exact hnorm.inv_tendsto_atTop)
  have H : Tendsto (fun z : ℂ => (1-z⁻¹) * riemannZeta z) F (𝓝 1) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1:ℂ))).sub hinv).mul hzeta
  refine H.congr' (hRe.mono fun z hz => ?_)
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
  have hz1 : z ≠ 1 := by intro h; norm_num [h] at hz
  rw [normalizedZeta_eq (by linarith) hz1, sub_div, div_self hz0, one_div]

lemma exists_rightLine_close (m : ℕ) :
    ∃ R : ℝ, 1/2 < R ∧ ∀ t : ℝ, ‖normalizedZeta (line R t) ^ m - 1‖ < 1/2 := by
  have hh := normalizedZeta_tendsto_one.pow m
  rw [one_pow] at hh
  have hclose := hh.eventually (Metric.ball_mem_nhds (1:ℂ) (by norm_num : 0 < (1/2:ℝ)))
  rw [eventually_comap, eventually_atTop] at hclose
  obtain ⟨R, hR⟩ := hclose
  refine ⟨max R 2, by linarith [le_max_right R (2:ℝ)], fun t => ?_⟩
  simpa only [dist_eq_norm] using hR _ (le_max_left R 2) (line (max R 2) t) (line_re _ _)

lemma power_bound (m : ℕ) {R x : ℝ} (hR : 1/2 ≤ R) (hx : x ∈ Icc (1/2) R) (t : ℝ) :
    ‖normalizedZeta (line x t) ^ m‖ ≤
      ((2+(R+1)*boundConstant)*2)^m * (1+|t|^m) := by
  let C := 2+(R+1)*boundConstant
  have hC : 0 ≤ C := by
    have hR₀ : 0 ≤ R+1 := by linarith
    dsimp [C]
    positivity [boundConstant_nonneg]
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_normalizedZeta_line hR hx t) _).trans
  by_cases ht : |t| ≤ 1
  · apply (pow_le_pow_left₀ (by positivity : 0 ≤ C*(1+|t|))
      (mul_le_mul_of_nonneg_left (by linarith : 1+|t| ≤ 2) hC) _).trans
    exact le_mul_of_one_le_right (pow_nonneg (mul_nonneg hC (by norm_num)) _) (by linarith [pow_nonneg (abs_nonneg t) m])
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ C*(1+|t|))
      (mul_le_mul_of_nonneg_left (by linarith : 1+|t| ≤ 2*|t|) hC) m
    have he : (C*(2*|t|))^m = (C*2)^m*|t|^m := by rw [← mul_assoc, mul_pow]
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith : |t|^m ≤ 1+|t|^m)
      (pow_nonneg (mul_nonneg hC (by norm_num : (0:ℝ) ≤ 2)) m))

/- A Gaussian weight allows contour shifts on an unbounded vertical strip. -/

noncomputable def weightedZeta (m : ℕ) (R b : ℝ) (z : ℂ) : ℂ :=
  exp ((b : ℂ) * (z - R)^2) * normalizedZeta z ^ m

lemma norm_gaussian_line (R b x t : ℝ) :
    ‖exp ((b : ℂ) * (line x t - R)^2)‖ =
      Real.exp (b*(x-R)^2) * Real.exp (-b*t^2) := by
  rw [norm_exp, ← Real.exp_add]
  congr 1
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, pow_two, sub_re, sub_im,
    line_re, line_im]
  ring

noncomputable def gaussianMajorant (m : ℕ) (b t : ℝ) : ℝ :=
  (1+|t|^m) * Real.exp (-b*t^2)

lemma integrable_gaussianMajorant (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (gaussianMajorant m b) := by
  have h := ((integrable_rpow_mul_exp_neg_mul_sq hb
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < (m : ℝ)))).norm
  have h' : Integrable (fun x : ℝ => |x|^m * Real.exp (-b*x^2)) := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)] using h
  have heq : gaussianMajorant m b = fun x => Real.exp (-b*x^2) +
      |x|^m * Real.exp (-b*x^2) := by ext x; simp [gaussianMajorant, add_mul]
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).add h' 

lemma tendsto_gaussianMajorant (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (gaussianMajorant m b) atTop (𝓝 0) := by
  have h (s : ℝ) :
      Tendsto (fun t : ℝ => |t| ^ s * Real.exp (-b*t^2)) atTop (𝓝 0) :=
    (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb s).mono_left atTop_le_cocompact
  convert (h 0).add (h m) using 1
  · ext x
    simp [gaussianMajorant, add_mul, Real.rpow_natCast]
  · simp

lemma norm_weightedZeta_bound (m : ℕ) {R x b : ℝ} (hR : 1/2 ≤ R) (hb : 0 < b)
    (hx : x ∈ Icc (1/2) R) (t : ℝ) :
    ‖weightedZeta m R b (line x t)‖ ≤
      (Real.exp (b*(1/2-R)^2) * ((2+(R+1)*boundConstant)*2)^m) *
        gaussianMajorant m b t := by
  have hsq : (x-R)^2 ≤ (1/2-R)^2 := by
    have ha : |x-R| ≤ |1/2-R| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hR)]
      linarith [hx.1]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [weightedZeta, norm_mul, norm_gaussian_line]
  calc
    _ ≤ (Real.exp (b*(1/2-R)^2) * Real.exp (-b*t^2)) *
        (((2+(R+1)*boundConstant)*2)^m * (1+|t|^m)) := by
      apply mul_le_mul _ (power_bound m hR hx t) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hb.le))
        (by positivity)
    _ = _ := by unfold gaussianMajorant; ring

lemma weightedZeta_differentiable (m : ℕ) (R b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (weightedZeta m R b) z := by
  unfold weightedZeta
  apply DifferentiableAt.mul _ ((differentiable_normalizedZeta hz).pow m)
  fun_prop

lemma weightedZeta_integrable (m : ℕ) {R x b : ℝ} (hR : 1/2 ≤ R) (hb : 0 < b)
    (hx : x ∈ Icc (1/2) R) :
    Integrable (fun t : ℝ => weightedZeta m R b (line x t)) := by
  apply ((integrable_gaussianMajorant m hb).const_mul _).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (weightedZeta_differentiable m R b (by simp; linarith [hx.1])).continuousAt.comp
      (by unfold line; fun_prop)
  · exact Eventually.of_forall (norm_weightedZeta_bound m hR hb hx)

lemma horizontal_tendsto_zero (m : ℕ) {R b d : ℝ} (hR : 1/2 ≤ R) (hb : 0 < b)
    (hd : |d| = 1) :
    Tendsto (fun t : ℝ => ∫ x in (1/2:ℝ)..R, weightedZeta m R b (line x (d*t)))
      atTop (𝓝 0) := by
  let C := (Real.exp (b*(1/2-R)^2) * ((2+(R+1)*boundConstant)*2)^m) * |R-1/2|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_gaussianMajorant m hb).const_mul C)
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · apply Eventually.of_forall
    intro t
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b := R)
      (f := fun x => weightedZeta m R b (line x (d*t)))
      (C := (Real.exp (b*(1/2-R)^2) * ((2+(R+1)*boundConstant)*2)^m) *
        gaussianMajorant m b (d*t))
      (fun x hx => by
        have hx' : x ∈ [[(1/2:ℝ),R]] := uIoc_subset_uIcc hx
        rw [uIcc_of_le hR] at hx'
        exact norm_weightedZeta_bound m hR hb hx' _)
    have hG : gaussianMajorant m b (d*t) = gaussianMajorant m b t := by
      have hd' : d^2 = 1 := by rw [← sq_abs d, hd, one_pow]
      simp [gaussianMajorant, abs_mul, hd, mul_pow, hd']
    rw [hG] at h
    exact h.trans_eq (by dsimp [C]; ring)

lemma contour_shift (m : ℕ) {R b : ℝ} (hR : 1/2 ≤ R) (hb : 0 < b) :
    (∫ t : ℝ, weightedZeta m R b (line (1/2) t)) =
      ∫ t : ℝ, weightedZeta m R b (line R t) := by
  let f := weightedZeta m R b
  have hd (t : ℝ) :
      DifferentiableOn ℂ f
        ([[ (line (1/2) (-t)).re, (line R t).re ]] ×ℂ
         [[ (line (1/2) (-t)).im, (line R t).im ]]) := by
    intro z hz
    have h := (mem_reProdIm.mp hz).1
    rw [line_re, line_re, uIcc_of_le hR] at h
    exact (weightedZeta_differentiable m R b (by linarith [h.1])).differentiableWithinAt
  have hrect (t : ℝ) :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (line (1/2) (-t))
      (line R t) (hd t)
  simp only [line_re, line_im, smul_eq_mul] at hrect
  have hbottom := horizontal_tendsto_zero m hR hb (d := -1) (by norm_num)
  simp only [neg_mul, one_mul] at hbottom
  have htop := horizontal_tendsto_zero m hR hb (d := 1) (by norm_num)
  simp only [one_mul] at htop
  have hl := intervalIntegral_tendsto_integral
    (weightedZeta_integrable m hR hb (left_mem_Icc.mpr hR)) tendsto_neg_atTop_atBot tendsto_id
  have hr := intervalIntegral_tendsto_integral
    (weightedZeta_integrable m hR hb (right_mem_Icc.mpr hR)) tendsto_neg_atTop_atBot tendsto_id
  have hI : Tendsto (fun _ : ℝ => I) atTop (𝓝 I) := tendsto_const_nhds
  have hh := ((hbottom.sub htop).add (hI.mul hr)).sub (hI.mul hl)
  simp only [sub_self, zero_add] at hh
  have he : I * (∫ t, f (line R t)) - I * (∫ t, f (line (1/2) t)) = 0 :=
    tendsto_nhds_unique hh
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 0)).congr
        (fun t => (hrect t).symm))
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp he)).symm

lemma gaussian_right (R b t : ℝ) :
    exp ((b : ℂ) * (line R t - R)^2) = (Real.exp (-b*t^2) : ℂ) := by
  rw [ofReal_exp]
  congr 1
  simp only [line, ofReal_mul, ofReal_neg, ofReal_pow, add_sub_cancel_left]
  rw [mul_pow, I_sq]
  ring

lemma not_integrable_critical_power (m : ℕ) :
    ¬ Integrable (fun t : ℝ => ‖riemannZeta (line (1/2) t)‖ ^ m) := by
  intro h
  obtain ⟨R, hR, hclose⟩ := exists_rightLine_close m
  let A := ∫ t : ℝ, ‖riemannZeta (line (1/2) t)‖ ^ m
  let M := Real.exp ((1/2-R)^2) * A
  have hA : 0 ≤ A := integral_nonneg (fun t => pow_nonneg (norm_nonneg _) _)
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hA
  have hp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  obtain ⟨T, hT⟩ := exists_gt (max 1 (2*M / √Real.pi))
  have hT₁ : 1 ≤ T := (le_max_left _ _).trans hT.le
  have hT₀ : 0 < T := by linarith
  have hTl : 2*M < T * √Real.pi :=
    (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hT)
  let b : ℝ := (T^2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := by
    dsimp [b]
    apply inv_le_one_of_one_le₀
    nlinarith only [sq_nonneg (T-1), hT₁]
  let g := fun t : ℝ => Real.exp (-b*t^2)
  have hgint : Integrable g := integrable_exp_neg_mul_sq hb
  have hright := weightedZeta_integrable m hR.le hb (right_mem_Icc.mpr hR.le)
  have hrpoint (t : ℝ) :
      g t / 2 ≤ (weightedZeta m R b (line R t)).re := by
    have h := (abs_re_le_norm (normalizedZeta (line R t)^m-1)).trans_lt (hclose t)
    rw [sub_re, one_re] at h
    have hF : 1/2 ≤ (normalizedZeta (line R t)^m).re := by
      have := (abs_lt.mp h).1
      linarith
    rw [weightedZeta, gaussian_right, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    change g t / 2 ≤ g t * _
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
  have hr := integral_mono (hgint.div_const 2) hright.re hrpoint
  rw [integral_div] at hr
  change (∫ t, g t) / 2 ≤ ∫ t, reCLM (weightedZeta m R b (line R t)) at hr
  rw [reCLM.integral_comp_comm hright] at hr
  have hl := weightedZeta_integrable m hR.le hb (left_mem_Icc.mpr hR.le)
  have hlpoint (t : ℝ) :
      ‖weightedZeta m R b (line (1/2) t)‖ ≤
        Real.exp ((1/2-R)^2) * ‖riemannZeta (line (1/2) t)‖ ^ m := by
    rw [weightedZeta, norm_mul, norm_gaussian_line, norm_pow, norm_zeta_on_critical]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hgauss : Real.exp (-b*t^2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hb.le (sq_nonneg _)))
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hgauss).trans
      (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hb₁) (sq_nonneg (1/2-R))]))
  have hlbound := integral_mono hl.norm (h.const_mul (Real.exp ((1/2-R)^2))) hlpoint
  rw [integral_const_mul] at hlbound
  have hc := contour_shift m hR.le hb
  have hbnd : (∫ t, g t) / 2 ≤ M :=
    hr.trans ((re_le_norm _).trans (hc ▸ (norm_integral_le_integral_norm _).trans hlbound))
  have hG : (∫ t, g t) = T * √Real.pi := by
    change (∫ t : ℝ, Real.exp (-b*t^2)) = _
    rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le]
    dsimp [b]
    rw [Real.sqrt_inv, Real.sqrt_sq hT₀.le, div_inv_eq_mul, mul_comm]
  rw [hG] at hbnd
  linarith

/- Reflection gives the two-sided exponential bounds for the gamma factor. -/

lemma sin_pi_critical (t : ℝ) : sin ((Real.pi : ℂ) * line (1/2) t) =
    (Real.cosh (Real.pi*t) : ℂ) := by
  have he : (Real.pi : ℂ) * line (1/2) t = (Real.pi*t : ℝ) * I + (Real.pi : ℂ)/2 := by
    push_cast
    unfold line
    push_cast
    ring
  rw [he, sin_add_pi_div_two, cos_mul_I, ofReal_cosh]

lemma norm_gamma_critical_sq (t : ℝ) :
    ‖Gamma (line (1/2) t)‖^2 = Real.pi / Real.cosh (Real.pi*t) := by
  have hsub : 1-line (1/2) t = conj (line (1/2) t) := by
    apply Complex.ext <;> norm_num [sub_re, sub_im]
  have h := congrArg norm (Gamma_mul_Gamma_one_sub (line (1/2) t))
  rw [hsub, Gamma_conj, sin_pi_critical, norm_mul, norm_conj, ← sq, norm_div,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _)] at h
  exact h

lemma gamma_critical_bounds (t : ℝ) :
    √Real.pi * Real.exp (-Real.pi*|t|/2) ≤ ‖Gamma (line (1/2) t)‖ ∧
      ‖Gamma (line (1/2) t)‖ ≤ √(2*Real.pi) * Real.exp (-Real.pi*|t|/2) := by
  let x := Real.pi*|t|
  have hx : 0 ≤ x := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have hc : Real.cosh (Real.pi*t) = Real.cosh x := by
    rcases le_or_gt 0 t with ht | ht
    · simp [x, abs_of_nonneg ht]
    · simp [x, abs_of_neg ht, mul_neg, Real.cosh_neg]
  have ha : Real.exp x / 2 ≤ Real.cosh x :=
    Real.cosh_eq x ▸ (by linarith [Real.exp_pos (-x)])
  have hB : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  have hExp : Real.exp (-x/2)^2 = Real.exp (-x) := by
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hSq := norm_gamma_critical_sq t
  rw [hc] at hSq
  have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [show -Real.pi*|t|/2 = -x/2 by dsimp [x]; ring]
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, hExp, hSq, hinv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (Real.cosh_pos _) hB
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi), hExp, hSq, hinv]
    rw [show (2*Real.pi) * (Real.exp x)⁻¹ = Real.pi / (Real.exp x/2) by ring]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ha

lemma even_integrable_of_right {f : ℝ → ℝ} (he : Function.Even f)
    (h : IntegrableOn f (Ioi (0:ℝ))) : Integrable f := by
  have h' : IntegrableOn f (Ioi (-(0:ℝ))) := by rwa [neg_zero]
  have hleft : IntegrableOn (fun t : ℝ => f (-t)) (Iio (0:ℝ)) := h'.comp_neg_Iio
  have hr : IntegrableOn f (Ici (0:ℝ)) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr h
  have hl : IntegrableOn f (Iio (0:ℝ)) :=
    hleft.congr_fun (fun t _ => he t) measurableSet_Iio
  rw [← integrableOn_univ, ← Iio_union_Ici]
  exact hl.union hr

noncomputable def expMajorant (m : ℕ) (b t : ℝ) : ℝ :=
  (1+|t|^m) * Real.exp (-b*|t|)

lemma integrable_expMajorant (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (expMajorant m b) := by
  apply even_integrable_of_right (by intro t; simp [expMajorant])
  have h (s : ℝ) (hs : -1 < s) :
      IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-b*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hs
      (zero_lt_one : (0:ℝ) < 1) hb
  have hsum := (h 0 (by norm_num)).add (h m (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  exact hsum.congr_fun (fun t ht => by
    change 0 < t at ht
    simp [expMajorant, abs_of_pos ht, add_mul, Real.rpow_natCast]) measurableSet_Ioi

lemma verticalPoint_eq_line (t : ℝ) : verticalPoint t = line (1/2) t := by
  simp [verticalPoint, line]

lemma critical_ne_one (t : ℝ) : line (1/2) t ≠ 1 := by
  intro h
  have := congrArg re h
  norm_num at this

lemma continuous_zeta_critical : Continuous (fun t : ℝ => riemannZeta (line (1/2) t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_riemannZeta (critical_ne_one t)).continuousAt.comp
      (by unfold line; fun_prop)

lemma continuous_original (k : ℕ) (s L : ℂ) : Continuous (verticalIntegrand k s L) := by
  have hg : Continuous (fun t : ℝ => Gamma (line (1/2) t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_Gamma _ (fun n h => by
        have hn := congrArg re h
        norm_num [neg_re] at hn
        linarith [Nat.cast_nonneg (α := ℝ) n])).comp (by unfold line; fun_prop)
  unfold verticalIntegrand
  simp only [verticalPoint_eq_line]
  refine (((continuous_const.mul (hg.pow k)).mul (continuous_zeta_critical.pow _))).mul ?_
  unfold line
  fun_prop

noncomputable def prefactor (s L : ℂ) : ℝ :=
  ‖exp (I*s/2)‖ * Real.exp (-L.re/2)

lemma prefactor_pos (s L : ℂ) : 0 < prefactor s L :=
  mul_pos (norm_pos_iff.mpr (exp_ne_zero _)) (Real.exp_pos _)

noncomputable def moment (k : ℕ) (t : ℝ) : ℝ :=
  ‖riemannZeta (line (1/2) t)‖^(2*k)

lemma moment_nonneg (k : ℕ) (t : ℝ) : 0 ≤ moment k t := by unfold moment; positivity

lemma moment_even (k : ℕ) : Function.Even (moment k) :=
  fun t => by unfold moment; rw [norm_zeta_critical_neg]

lemma original_norm (k : ℕ) (s L : ℂ) (t : ℝ) :
    ‖verticalIntegrand k s L t‖ =
      (prefactor s L * moment k t) * (‖Gamma (line (1/2) t)‖^k * Real.exp (t*L.im)) := by
  have h : (-(line (1/2) t) * L).re = -L.re/2 + t*L.im := by
    simp [mul_re, neg_re]
    ring
  have hw : ‖exp (-(line (1/2) t)*L)‖ = Real.exp (-L.re/2) * Real.exp (t*L.im) := by
    rw [norm_exp, h, Real.exp_add]
  rw [verticalIntegrand, verticalPoint_eq_line, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hw, prefactor, moment]
  ring

lemma weighted_gamma_factor (a u t : ℝ) (k : ℕ) :
    (a * Real.exp (-Real.pi*|t|/2))^k * Real.exp (t*u) =
      a^k * Real.exp (t*u - (k:ℝ)*Real.pi/2*|t|) := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma original_norm_lower (k : ℕ) (s L : ℂ) (t : ℝ) :
    (prefactor s L * (√Real.pi)^k) * moment k t *
      Real.exp (t*L.im - (k:ℝ)*Real.pi/2*|t|) ≤ ‖verticalIntegrand k s L t‖ := by
  rw [original_norm, mul_assoc (prefactor s L), mul_comm ((√Real.pi)^k),
    ← mul_assoc, mul_assoc (prefactor s L * moment k t), ← weighted_gamma_factor]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (gamma_critical_bounds t).1 k) (Real.exp_pos _).le)
    (mul_nonneg (prefactor_pos s L).le (moment_nonneg k t))

lemma original_norm_upper (k : ℕ) (s L : ℂ) (t : ℝ) :
    ‖verticalIntegrand k s L t‖ ≤ (prefactor s L * (√(2*Real.pi))^k) * moment k t *
      Real.exp (t*L.im - (k:ℝ)*Real.pi/2*|t|) := by
  rw [original_norm, show (prefactor s L * (√(2*Real.pi))^k) * moment k t *
      Real.exp (t*L.im - (k:ℝ)*Real.pi/2*|t|) =
      (prefactor s L * moment k t) * ((√(2*Real.pi))^k *
        Real.exp (t*L.im - (k:ℝ)*Real.pi/2*|t|)) by ring, ← weighted_gamma_factor]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (gamma_critical_bounds t).2 k) (Real.exp_pos _).le)
    (mul_nonneg (prefactor_pos s L).le (moment_nonneg k t))

set_option maxHeartbeats 800000 in
lemma integral_exact_region (k : ℕ) (s L : ℂ) :
    Integrable (verticalIntegrand k s L) ↔ |L.im| < (k:ℝ)*Real.pi/2 := by
  let K : ℝ := (k:ℝ)*Real.pi/2
  let C : ℝ := prefactor s L * (√Real.pi)^k
  have hC : 0 < C := mul_pos (prefactor_pos s L) (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
  constructor
  · intro h
    by_contra hn
    have hK : K ≤ |L.im| := le_of_not_gt hn
    have hm : Continuous (moment k) := continuous_zeta_critical.norm.pow _
    have hcomp (S : Set ℝ) (hS : MeasurableSet S)
        (hs : ∀ t ∈ S, 0 ≤ t*L.im-K*|t|) :
        IntegrableOn (moment k) S := by
      apply ((h.norm.integrableOn (s := S)).div_const C).mono' hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem hS] with t ht
      rw [Real.norm_of_nonneg (moment_nonneg k t), le_div_iff₀ hC, mul_comm]
      exact (le_mul_of_one_le_right (mul_nonneg hC.le (moment_nonneg k t))
        (Real.one_le_exp_iff.mpr (hs t ht))).trans (original_norm_lower k s L t)
    have hright : IntegrableOn (moment k) (Ioi (0:ℝ)) := by
      rcases le_or_gt 0 L.im with hpos | hneg
      · rw [abs_of_nonneg hpos] at hK
        apply hcomp _ measurableSet_Ioi
        intro t ht
        change 0 < t at ht
        rw [abs_of_pos ht, mul_comm t L.im, ← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr hK) ht.le
      · rw [abs_of_neg hneg] at hK
        have hh : IntegrableOn (moment k) (Iio (0:ℝ)) := by
          apply hcomp _ measurableSet_Iio
          intro t ht
          change t < 0 at ht
          rw [abs_of_neg ht, mul_neg, sub_neg_eq_add, mul_comm t L.im, ← add_mul]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) ht.le
        have hh' : IntegrableOn (moment k) (Iio (-(0:ℝ))) := by rwa [neg_zero]
        have hr : IntegrableOn (fun t : ℝ => moment k (-t)) (Ioi (0:ℝ)) := hh'.comp_neg_Ioi
        exact hr.congr_fun (fun t _ => moment_even k t) measurableSet_Ioi
    exact not_integrable_critical_power (2*k) (even_integrable_of_right (moment_even k) hright)
  · intro h
    let b := K-|L.im|
    have hb : 0 < b := sub_pos.mpr h
    let D : ℝ := prefactor s L * (√(2*Real.pi))^k
    have hD : 0 ≤ D := mul_nonneg (prefactor_pos s L).le (by positivity)
    let B : ℝ := ((2+((1/2:ℝ)+1)*boundConstant)*2)^(2*k)
    have hB : 0 ≤ B := by dsimp [B]; positivity [boundConstant_nonneg]
    apply ((integrable_expMajorant (2*k) hb).const_mul (D*B)).mono'
      (continuous_original k s L).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    have hpow : moment k t ≤ B*(1+|t|^(2*k)) := by
      simpa only [moment, norm_pow, norm_zeta_on_critical] using
        power_bound (2*k) (R := 1/2) le_rfl (left_mem_Icc.mpr le_rfl) t
    have he : t*L.im-K*|t| ≤ -b*|t| := by
      have habs := le_abs_self (t*L.im)
      rw [abs_mul] at habs
      dsimp [b]
      linarith
    calc
      _ ≤ (D * moment k t) * Real.exp (t*L.im-K*|t|) := original_norm_upper k s L t
      _ ≤ (D * (B*(1+|t|^(2*k)))) * Real.exp (-b*|t|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hD) (Real.exp_le_exp.mpr he)
          (Real.exp_pos _).le (by positivity)
      _ = D*B * expMajorant (2*k) b t := by unfold expMajorant; ring

end OMA.ZetaContour


theorem OMA.solution : type_of% @OMA.S_mo_414365.main := by
  intro k s L _ _
  exact OMA.ZetaContour.integral_exact_region k s L
