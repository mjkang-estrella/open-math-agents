import OMAStatements.S_mo_299256
import Mathlib

open Set Filter
open scoped Topology BigOperators Interval

namespace OMA.S_mo_299256

private noncomputable def coeff (k n : ℕ) : ℝ :=
  ((n.factorial : ℝ) * ((n + k).factorial : ℝ))⁻¹

private noncomputable def series (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, coeff k n * t ^ n

private theorem factorial_pos_real (n : ℕ) : (0 : ℝ) < n.factorial := by
  exact_mod_cast Nat.factorial_pos n

private theorem coeff_pos (k n : ℕ) : 0 < coeff k n :=
  inv_pos.mpr (mul_pos (factorial_pos_real n) (factorial_pos_real (n + k)))

private theorem coeff_le (k n : ℕ) : coeff k n ≤ (n.factorial : ℝ)⁻¹ := by
  have h : (1 : ℝ) ≤ (n + k).factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n + k))
  unfold coeff
  apply inv_anti₀ (factorial_pos_real n)
  simpa using mul_le_mul_of_nonneg_left h (factorial_pos_real n).le

private theorem term_bound (k n : ℕ) {t R : ℝ} (ht : |t| ≤ R) :
    ‖coeff k n * t ^ n‖ ≤ R ^ n / n.factorial := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coeff_pos k n), abs_pow, div_eq_mul_inv, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht _) (coeff_le k n)
    (coeff_pos k n).le (pow_nonneg ((abs_nonneg t).trans ht) _)

private theorem series_summable (k : ℕ) (t : ℝ) :
    Summable (fun n : ℕ => coeff k n * t ^ n) :=
  .of_norm_bounded (Real.summable_pow_div_factorial |t|) fun n => term_bound k n le_rfl

private theorem coeff_shift (k n : ℕ) :
    ((n : ℝ) + 1) * coeff k (n + 1) = coeff (k + 1) n := by
  have h : n + 1 + k = n + (k + 1) := by omega
  simp only [coeff, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one, h]
  ring_nf
  field_simp [ne_of_gt (factorial_pos_real n), ne_of_gt (factorial_pos_real (n + (k + 1)))]

private theorem coeff_one (n : ℕ) :
    ((n : ℝ) + 1) * coeff 1 n = coeff 0 n := by
  simp only [coeff, Nat.add_zero, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ne_of_gt (factorial_pos_real n), h]

/-- The primitive starting at zero of each factorial series. -/
private theorem hasDerivAt_primitive (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, (coeff k n / ((n : ℝ) + 1)) * x ^ (n + 1))
      (series k t) t := by
  let R := |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have ht : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp [R]
    linarith
  apply hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected _ _ (Metric.mem_ball_self hR) _ ht
  · intro n y _
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    convert (hasDerivAt_pow (n + 1) y).const_mul (coeff k n / ((n : ℝ) + 1)) using 1 <;> try rfl
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  · intro n y hy
    apply term_bound
    simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
  · simpa only [zero_pow (Nat.succ_ne_zero _), mul_zero] using
      (summable_zero : Summable fun _ : ℕ => (0 : ℝ))

private theorem hasDerivAt_series (k : ℕ) (t : ℝ) :
    HasDerivAt (series k) (series (k + 1) t) t := by
  have rewrite_series (x : ℝ) :
      series k x = coeff k 0 +
        ∑' n : ℕ, (coeff (k + 1) n / ((n : ℝ) + 1)) * x ^ (n + 1) := by
    unfold series
    rw [(series_summable k x).tsum_eq_zero_add, pow_zero, mul_one]
    congr 1
    apply tsum_congr
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← coeff_shift k n, mul_comm ((n : ℝ) + 1), mul_div_cancel_right₀ _ hn]
  rw [show series k = _ from funext rewrite_series]
  exact (hasDerivAt_primitive (k + 1) t).const_add (coeff k 0)

private theorem continuous_series (k : ℕ) : Continuous (series k) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_series k t).continuousAt

private theorem hasDerivAt_mul_series_one (t : ℝ) :
    HasDerivAt (fun x => x * series 1 x) (series 0 t) t := by
  have rewrite_primitive (x : ℝ) :
      (∑' n : ℕ, (coeff 0 n / ((n : ℝ) + 1)) * x ^ (n + 1)) = x * series 1 x := by
    unfold series
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← coeff_one n, mul_comm ((n : ℝ) + 1), mul_div_cancel_right₀ _ hn, pow_succ]
    ring
  simpa only [rewrite_primitive] using hasDerivAt_primitive 0 t

private theorem series_zero (k : ℕ) : series k 0 = coeff k 0 := by
  unfold series
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private theorem coeff_one_step (n : ℕ) :
    (((n : ℝ) + 1) * ((n : ℝ) + 2)) * coeff 1 (n + 1) = coeff 1 n := by
  have h : ((n : ℝ) + 2) * coeff 2 n = coeff 1 n := by
    have he : n + 2 = (n + 1) + 1 := by omega
    simp only [coeff, he, Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hn : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 by ring]
    field_simp [ne_of_gt (factorial_pos_real n), ne_of_gt (factorial_pos_real (n + 1)), hn]
  calc
    _ = ((n : ℝ) + 2) * (((n : ℝ) + 1) * coeff 1 (n + 1)) := by ring
    _ = _ := by rw [coeff_shift, h]

/-- Pairing terms bounds the sign of an alternating tail starting with a positive term. -/
private theorem tail_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ)
    (hm : q ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2)) :
    0 ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * (coeff 1 (n + m) * q ^ (n + m)) := by
  let u (n : ℕ) := coeff 1 (n + m) * q ^ (n + m)
  have hsum : Summable u := (summable_nat_add_iff m).2 (series_summable 1 q)
  have hanti : Antitone u := by
    apply antitone_nat_of_succ_le
    intro n
    have hn : (m : ℝ) ≤ (n + m : ℕ) := by exact_mod_cast Nat.le_add_left m n
    have hq' : q ≤ (((n + m : ℕ) : ℝ) + 1) * (((n + m : ℕ) : ℝ) + 2) :=
      hm.trans (by gcongr)
    dsimp [u]
    rw [show n + 1 + m = n + m + 1 by omega, pow_succ]
    calc
      _ = (coeff 1 (n + m + 1) * q ^ (n + m)) * q := by ring
      _ ≤ (coeff 1 (n + m + 1) * q ^ (n + m)) *
          ((((n + m : ℕ) : ℝ) + 1) * (((n + m : ℕ) : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hq' (mul_nonneg (coeff_pos _ _).le (pow_nonneg hq _))
      _ = coeff 1 (n + m) * q ^ (n + m) := by rw [← coeff_one_step (n + m)]; ring
  simpa [u] using hanti.alternating_series_le_tendsto hsum.tendsto_alternating_series_tsum 0

private theorem series_one_split (q : ℝ) (m : ℕ) :
    series 1 (-q) = (∑ n ∈ Finset.range m, coeff 1 n * (-q) ^ n) +
      (-1 : ℝ) ^ m * ∑' n : ℕ, (-1 : ℝ) ^ n * (coeff 1 (n + m) * q ^ (n + m)) := by
  unfold series
  rw [← (series_summable 1 (-q)).sum_add_tsum_nat_add m, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [show -q = (-1 : ℝ) * q by ring, mul_pow, pow_add (-1 : ℝ)]
  ring

private theorem series_one_neg_one_pos : 0 < series 1 (-1) := by
  have h := tail_nonneg (q := 1) (by norm_num) 2 (by norm_num)
  have hs := series_one_split 1 2
  have hsum : (∑ n ∈ Finset.range 2, coeff 1 n * (-(1 : ℝ)) ^ n) = 1 / 2 := by
    norm_num [Finset.sum_range_succ, coeff, Nat.factorial_succ]
  rw [hsum, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] at hs
  linarith

private theorem series_one_neg_four_neg : series 1 (-4) < 0 := by
  have h := tail_nonneg (q := 4) (by norm_num) 5 (by norm_num)
  have hs := series_one_split 4 5
  have hsum : (∑ n ∈ Finset.range 5, coeff 1 n * (-(4 : ℝ)) ^ n) = -(1 / 45) := by
    norm_num [Finset.sum_range_succ, coeff, Nat.factorial_succ]
  rw [hsum, show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul] at hs
  linarith

private noncomputable def argument (a r : ℝ) : ℝ := -(a ^ 2 / 4) * r ^ 2
private noncomputable def mode (a r : ℝ) : ℝ := series 0 (argument a r)
private noncomputable def slope (a r : ℝ) : ℝ := -(a ^ 2 / 2) * r * series 1 (argument a r)
private noncomputable def flux (a r : ℝ) : ℝ := 2 * (argument a r * series 1 (argument a r))

private theorem mode_eq (a r : ℝ) : mode a r = besselJ0 (a * r) := by
  unfold mode series besselJ0
  have h : argument a r = -((a * r / 2) ^ 2) := by unfold argument; ring
  simp only [h, coeff, Nat.add_zero, div_eq_mul_inv, pow_two, mul_comm]

private theorem hasDerivAt_argument (a r : ℝ) :
    HasDerivAt (argument a) (-(a ^ 2 / 2) * r) r := by
  convert (hasDerivAt_pow 2 r).const_mul (-(a ^ 2 / 4)) using 1 <;> try rfl
  norm_num
  ring

private theorem hasDerivAt_mode (a r : ℝ) : HasDerivAt (mode a) (slope a r) r := by
  convert (hasDerivAt_series 0 (argument a r)).comp r (hasDerivAt_argument a r) using 1 <;> try rfl
  unfold slope
  ring

private theorem continuous_mode (a : ℝ) : Continuous (mode a) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_mode a r).continuousAt

private theorem continuous_slope (a : ℝ) : Continuous (slope a) := by
  have hc : Continuous (argument a) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_argument a r).continuousAt
  exact (continuous_const.mul continuous_id).mul ((continuous_series 1).comp hc)

private theorem flux_eq (a r : ℝ) : flux a r = r * slope a r := by
  unfold flux slope
  rw [← mul_assoc, show 2 * argument a r = r * (-(a ^ 2 / 2) * r) by unfold argument; ring]
  ring

private theorem hasDerivAt_flux (a r : ℝ) : HasDerivAt (flux a) (-(a ^ 2) * r * mode a r) r := by
  convert ((hasDerivAt_mul_series_one (argument a r)).comp r
    (hasDerivAt_argument a r)).const_mul 2 using 1 <;> try rfl
  unfold mode
  ring

private theorem mode_zero (a : ℝ) : mode a 0 = 1 := by
  simp [mode, argument, series_zero, coeff]

private theorem zero_mode (r : ℝ) : mode 0 r = 1 := by
  simp [mode, argument, series_zero, coeff]

private theorem exists_positive_neumann : ∃ a : ℝ, 0 < a ∧ slope a 1 = 0 := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (a := (-4 : ℝ)) (b := -1) (by norm_num)
    (continuous_series 1).continuousOn (show (0 : ℝ) ∈
      Icc (series 1 (-4)) (series 1 (-1)) from
        ⟨series_one_neg_four_neg.le, series_one_neg_one_pos.le⟩)
  have hp : 0 < -t := by linarith [ht.2]
  refine ⟨2 * Real.sqrt (-t), mul_pos (by norm_num) (Real.sqrt_pos.2 hp), ?_⟩
  have he : argument (2 * Real.sqrt (-t)) 1 = t := by
    simp only [argument, mul_pow, one_pow, mul_one, Real.sq_sqrt hp.le]
    ring
  simp [slope, he, hz]

private noncomputable def wronskian (a b r : ℝ) : ℝ :=
  flux a r * mode b r - mode a r * flux b r

private theorem hasDerivAt_wronskian (a b r : ℝ) :
    HasDerivAt (wronskian a b) ((b ^ 2 - a ^ 2) * r * mode a r * mode b r) r := by
  convert ((hasDerivAt_flux a r).mul (hasDerivAt_mode b r)).sub
    ((hasDerivAt_mode a r).mul (hasDerivAt_flux b r)) using 1 <;> try rfl
  simp only [flux_eq]
  ring

private theorem wronskian_zero (a b : ℝ) : wronskian a b 0 = 0 := by
  simp [wronskian, flux_eq]

private theorem wronskian_one (a b : ℝ) (ha : slope a 1 = 0) (hb : slope b 1 = 0) :
    wronskian a b 1 = 0 := by
  simp [wronskian, flux_eq, ha, hb]

private noncomputable def radialWeight (a r : ℝ) : ℝ :=
  r * mode a r ^ 2 + 2 * r ^ 2 * mode a r * slope a r

private theorem continuous_radialWeight (a : ℝ) : Continuous (radialWeight a) :=
  (continuous_id.mul ((continuous_mode a).pow 2)).add
    (((continuous_const.mul (continuous_id.pow 2)).mul (continuous_mode a)).mul
      (continuous_slope a))

private theorem zero_radialWeight (r : ℝ) : radialWeight 0 r = r := by
  simp [radialWeight, zero_mode, slope]

/-- A primitive of the squared mode times the radial weight. -/
private noncomputable def weightPrimitive (a b r : ℝ) : ℝ :=
  r ^ 2 * mode a r ^ 2 * mode b r ^ 2 / 2 +
    wronskian a b r ^ 2 / (2 * (b ^ 2 - a ^ 2))

private theorem hasDerivAt_weightPrimitive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℝ) :
    HasDerivAt (weightPrimitive a b) (radialWeight a r * mode b r ^ 2) r := by
  have hproduct := ((((hasDerivAt_pow 2 r).mul ((hasDerivAt_mode a r).pow 2)).mul
    ((hasDerivAt_mode b r).pow 2)).div_const 2)
  have hsquare :=
    ((hasDerivAt_wronskian a b r).pow 2).div_const (2 * (b ^ 2 - a ^ 2))
  have hcancel :
      (2 : ℝ) * wronskian a b r ^ (2 - 1 : ℕ) *
        ((b ^ 2 - a ^ 2) * r * mode a r * mode b r) / (2 * (b ^ 2 - a ^ 2)) =
      r * mode a r * mode b r * wronskian a b r := by
    by_cases h : b ^ 2 - a ^ 2 = 0
    · have hab : a = b := by
        have hs : a ^ 2 = b ^ 2 := by linarith
        exact (sq_eq_sq₀ ha hb).mp hs
      subst b
      simp [wronskian, mul_comm]
    · norm_num
      field_simp [h]
  convert hproduct.add hsquare using 1 <;> try rfl
  simp only [Nat.cast_ofNat]
  rw [hcancel]
  simp only [radialWeight, wronskian, flux_eq, Pi.pow_apply, Pi.mul_apply]
  norm_num
  ring

private theorem integral_radialWeight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : slope a 1 = 0) (hb' : slope b 1 = 0) :
    (∫ r in (0 : ℝ)..1, radialWeight a r * mode b r ^ 2) =
      mode a 1 ^ 2 * mode b 1 ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_weightPrimitive ha hb r)
    (((continuous_radialWeight a).mul ((continuous_mode b).pow 2)).intervalIntegrable _ _)]
  simp [weightPrimitive, wronskian_zero, wronskian_one a b ha' hb']

private noncomputable def witness (a r : ℝ) : ℝ := radialWeight a r - r * mode a 1 ^ 2

private theorem continuous_witness (a : ℝ) : Continuous (witness a) :=
  (continuous_radialWeight a).sub (continuous_id.mul continuous_const)

private theorem integral_witness {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : slope a 1 = 0) (hb' : slope b 1 = 0) :
    (∫ r in (0 : ℝ)..1, mode b r ^ 2 * witness a r) = 0 := by
  have h₀ := integral_radialWeight (a := 0) (b := b) le_rfl hb (by simp [slope]) hb'
  simp only [zero_radialWeight, zero_mode, one_pow, one_mul] at h₀
  have integrand (r : ℝ) :
      mode b r ^ 2 * witness a r =
        radialWeight a r * mode b r ^ 2 - mode a 1 ^ 2 * (r * mode b r ^ 2) := by
    unfold witness
    ring
  simp_rw [integrand]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    integral_radialWeight ha hb ha' hb', h₀]
  · ring
  · exact ((continuous_radialWeight a).mul ((continuous_mode b).pow 2)).intervalIntegrable _ _
  · exact (continuous_const.mul
      (continuous_id.mul ((continuous_mode b).pow 2))).intervalIntegrable _ _

private theorem witness_nonzero {a : ℝ} (ha : 0 < a) :
    ∃ r ∈ Icc (0 : ℝ) 1, witness a r ≠ 0 := by
  by_contra! hv
  let Q (r : ℝ) := r * (mode a r ^ 2 - mode a 1 ^ 2)
  have hQ (r : ℝ) : HasDerivAt Q
      (mode a r ^ 2 - mode a 1 ^ 2 + r * (2 * mode a r * slope a r)) r := by
    convert (hasDerivAt_id r).mul (((hasDerivAt_mode a r).pow 2).sub_const (mode a 1 ^ 2))
      using 1 <;> try rfl
    simp [id]
  have hQcont : Continuous Q :=
    continuous_iff_continuousAt.mpr fun r => (hQ r).continuousAt
  have hderiv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : deriv Q r = 0 := by
    rw [(hQ r).deriv]
    have hv' := hv r ⟨hr.1.le, hr.2.le⟩
    unfold witness radialWeight at hv'
    apply (mul_eq_zero.mp ?_).resolve_left hr.1.ne'
    linear_combination hv'
  have hsq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : mode a r ^ 2 = mode a 1 ^ 2 := by
    obtain ⟨c, hc, hsecant⟩ := exists_deriv_eq_slope Q hr.1 hQcont.continuousOn
      (fun x _ => (hQ x).differentiableAt.differentiableWithinAt)
    have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, hc.2.trans hr.2⟩
    rw [hderiv c hc', show Q 0 = 0 by simp [Q], sub_zero, sub_zero] at hsecant
    have hQr : Q r = 0 := (div_eq_zero_iff.mp hsecant.symm).resolve_right hr.1.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hQr).resolve_left hr.1.ne')
  -- Continuity extends the squared value to zero, where the mode is one.
  have hclosed : IsClosed {r : ℝ | mode a r ^ 2 = mode a 1 ^ 2} :=
    isClosed_eq ((continuous_mode a).pow 2) continuous_const
  have hsubset : Ioo (0 : ℝ) 1 ⊆ {r : ℝ | mode a r ^ 2 = mode a 1 ^ 2} := fun r => hsq r
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    norm_num
  have hone : mode a 1 ^ 2 = 1 := by
    have h := closure_minimal hsubset hclosed hzero
    simpa [mode_zero] using h.symm
  have hmode_ne (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : mode a r ≠ 0 := by
    intro h
    have hvalue := (hsq r hr).trans hone
    simp [h] at hvalue
  -- The squared mode is locally constant, so its slope and flux vanish in the interior.
  have hflux (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : flux a r = 0 := by
    have heq : (fun x => mode a x ^ 2) =ᶠ[𝓝 r] (fun _ => mode a 1 ^ 2) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun x hx => hsq x hx)
    have hconst : HasDerivAt (fun x => mode a x ^ 2) 0 r :=
      (hasDerivAt_const r (mode a 1 ^ 2)).congr_of_eventuallyEq heq
    have hprod : 2 * mode a r * slope a r = 0 := by
      simpa using ((hasDerivAt_mode a r).pow 2).unique hconst
    have hnr := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hmode_ne r hr)
    rw [flux_eq, (mul_eq_zero.mp hprod).resolve_left hnr, mul_zero]
  let r : ℝ := 1 / 2
  have hr : r ∈ Ioo (0 : ℝ) 1 := by norm_num [r, mem_Ioo]
  have hevent : flux a =ᶠ[𝓝 r] (fun _ => 0) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun x hx => hflux x hx)
  have hconst := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hevent
  have hderiv_ne : -(a ^ 2) * r * mode a r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha.ne')) hr.1.ne') (hmode_ne r hr)
  exact hderiv_ne ((hasDerivAt_flux a r).unique hconst)

theorem main_proof :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧
      (∃ r ∈ Icc (0 : ℝ) 1, g r ≠ 0) ∧
      ∀ b : ℝ, 0 ≤ b → deriv (fun r : ℝ => besselJ0 (b * r)) 1 = 0 →
        (∫ r in (0 : ℝ)..1, (besselJ0 (b * r)) ^ 2 * g r) = 0 := by
  obtain ⟨a, ha, ha'⟩ := exists_positive_neumann
  refine ⟨witness a, (continuous_witness a).continuousOn, witness_nonzero ha, ?_⟩
  intro b hb hneumann
  have hb' : slope b 1 = 0 := by
    rwa [← (hasDerivAt_mode b 1).deriv, show mode b = _ from funext (mode_eq b)]
  simpa only [mode_eq] using integral_witness ha.le hb ha' hb'

end OMA.S_mo_299256

theorem OMA.solution : type_of% @OMA.S_mo_299256.main := OMA.S_mo_299256.main_proof
