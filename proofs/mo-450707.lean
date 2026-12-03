import OMAStatements.S_mo_450707

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology
open OMA.S_mo_450707

namespace Grad450707

private noncomputable abbrev γ := gaussianReal 0 2
private noncomputable def lap (μ : Measure ℝ) (f : ℝ → ℝ) (z : ℂ) :=
  ∫ x, exp (-z * (f x : ℂ)) ∂μ

private lemma gauss_swap (μ : ProbabilityMeasure ℝ) {α : ℝ}
    (hμ : ∀ t : ℝ, charFun (μ : Measure ℝ) t = (Real.exp (-|t|^α) : ℂ))
    {s : ℝ} (hs : 0<s) :
    lap μ (fun x => x^2) s = lap γ (fun z => |z|^α) (s^(α/2):ℝ) := by
  let H := fun (x z : ℝ) => exp (((Real.sqrt s*x*z:ℝ):ℂ)*I)
  have hi : Integrable H.uncurry ((μ:Measure ℝ).prod γ) := by
    apply (integrable_const (1:ℝ)).mono' (by dsimp [H,Function.uncurry]; fun_prop)
    filter_upwards with p
    simp [H,Function.uncurry,Complex.norm_exp]
  have hx (x : ℝ) : ∫ z, H x z ∂γ = exp (-(s:ℂ)*(x^2:ℝ)) := by
    have q := charFun_gaussianReal (μ := 0) (v := 2) (Real.sqrt s*x)
    rw [charFun_apply_real] at q
    dsimp [H]
    simp only [ofReal_mul,ofReal_pow,NNReal.coe_ofNat,ofReal_ofNat,ofReal_zero,mul_zero,zero_mul,
      zero_sub] at q ⊢
    rw [q]
    congr 1
    have hh : (Real.sqrt s:ℂ)^2 = s := by exact_mod_cast Real.sq_sqrt hs.le
    linear_combination -(x:ℂ)^2*hh
  have hz (z : ℝ) : ∫ x, H x z ∂(μ : Measure ℝ) = exp (-(s^(α/2):ℝ)*(|z|^α:ℝ) : ℂ) := by
    have q := hμ (Real.sqrt s*z)
    rw [charFun_apply_real] at q
    have eq (x : ℝ) : H x z = exp ((Real.sqrt s*z:ℝ)*(x:ℂ)*I) := by
      dsimp [H]; push_cast; congr 1; ring
    simp_rw [eq]
    rw [q,Complex.ofReal_exp]
    congr 1
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _),
      Real.sqrt_eq_rpow,← Real.rpow_mul hs.le]
    push_cast
    ring_nf
  calc lap μ (fun x => x^2) s = ∫ x, ∫ z, H x z ∂γ ∂(μ : Measure ℝ) := by simp [lap,hx]
       _ = ∫ z, ∫ x, H x z ∂(μ : Measure ℝ) ∂γ := integral_integral_swap hi
       _ = lap γ (fun z => |z|^α) (s^(α/2):ℝ) := by simp [lap,hz]

private lemma lap_analytic (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0≤f x) {z : ℂ} (hz : 0<z.re) :
    AnalyticAt ℂ (lap μ f) z := by
  have sub : Iio (0:ℝ) ⊆ integrableExpSet f μ := by
    intro t ht
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with x
    simp only [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht.le (hp _)
  have hm := analyticAt_complexMGF (X := f) (μ := μ) (z := -z)
    (interior_maximal sub isOpen_Iio (by simpa using hz))
  exact hm.comp (analyticAt_id.neg)

private lemma re_pow {z : ℂ} {b : ℝ} (hz : 0≤z.re) (hn : z≠0) (hb : 0<b) (hb' : b<1) :
    0 < (z^(b:ℂ)).re := by
  rw [cpow_def_of_ne_zero hn,exp_re]
  apply mul_pos (Real.exp_pos _)
  simp only [mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,log_im]
  apply Real.cos_pos_of_mem_Ioo
  have hl := neg_pi_div_two_le_arg_iff.mpr (Or.inl hz)
  have hu := arg_le_pi_div_two_iff.mpr (Or.inl hz)
  constructor <;> nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_right hl hb.le,
    mul_le_mul_of_nonneg_right hu hb.le,mul_pos Real.pi_pos (sub_pos.mpr hb')]

private lemma lap_identity (μ : ProbabilityMeasure ℝ) {α : ℝ} (ha : 1<α) (hb : α<2)
    (hμ : ∀ t : ℝ, charFun (μ : Measure ℝ) t = (Real.exp (-|t|^α) : ℂ))
    {z : ℂ} (hz : 0<z.re) :
    lap μ (fun x => x^2) z = lap γ (fun y => |y|^α) (z^((α/2:ℝ):ℂ)) := by
  let U := {w : ℂ | 0<w.re}
  have hL : AnalyticOnNhd ℂ (lap μ (fun x => x^2)) U :=
    fun _ hw => lap_analytic _ (by fun_prop) (fun _ => sq_nonneg _) hw
  have hR : AnalyticOnNhd ℂ (fun w : ℂ => lap γ (fun y => |y|^α) (w^((α/2:ℝ):ℂ))) U := by
    intro w (hw : 0<w.re)
    have hw' : w≠0 := fun h => by simp [h] at hw
    apply (lap_analytic γ (f := fun y => |y|^α) (by fun_prop)
      (fun y => Real.rpow_nonneg (abs_nonneg _) _)
      (re_pow hw.le hw' (by linarith : 0<α/2) (by linarith))).comp (f := fun v : ℂ => v^((α/2:ℝ):ℂ))
    exact (show DifferentiableOn ℂ (fun v : ℂ => v^((α/2:ℝ):ℂ)) U from fun v hv =>
      (Complex.hasStrictDerivAt_cpow_const (Or.inl hv)).hasDerivAt.differentiableAt.differentiableWithinAt).analyticOnNhd
        (isOpen_lt continuous_const continuous_re) w hw
  have freq : ∃ᶠ w in 𝓝[≠] (1:ℂ), lap μ (fun x => x^2) w =
      lap γ (fun y => |y|^α) (w^((α/2:ℝ):ℂ)) := by
    have hlim : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · exact_mod_cast continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 1<y)
        simpa using hy.ne'
    apply hlim.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1<y)
    rw [← Complex.ofReal_cpow (zero_lt_one.trans hy).le]
    exact gauss_swap μ hμ (zero_lt_one.trans hy)
  exact hL.eqOn_of_preconnected_of_frequently_eq hR (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ)∈U by simp [U]) freq hz


private lemma lap_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0≤f x) {v : ℕ → ℂ} {z : ℂ}
    (hv : Tendsto v atTop (𝓝 z)) (hr : ∀ n, 0≤(v n).re) :
    Tendsto (fun n => lap μ f (v n)) atTop (𝓝 (lap μ f z)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun _ => by fun_prop) (integrable_const _)
  · intro n; filter_upwards with x
    simp only [Complex.norm_exp,mul_re,neg_re,neg_im,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr n)) (hp x)
  · filter_upwards with x
    exact Complex.continuous_exp.continuousAt.tendsto.comp (hv.neg.mul_const _)

private lemma lap_boundary (μ : ProbabilityMeasure ℝ) {α : ℝ} (ha : 1<α) (hb : α<2)
    (hμ : ∀ t : ℝ, charFun (μ : Measure ℝ) t = (Real.exp (-|t|^α) : ℂ))
    (z : ℂ) (hz : 0≤z.re) :
    lap μ (fun x => x^2) z = lap γ (fun y => |y|^α) (z^((α/2:ℝ):ℂ)) := by
  let v := fun n : ℕ => ((1 / ((n:ℝ)+1):ℝ):ℂ) + z
  have hv : Tendsto v atTop (𝓝 z) := by
    simpa [v] using (continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat).add_const z
  have hr (n : ℕ) : 0<(v n).re := by
    change 0<1/((n:ℝ)+1)+z.re
    exact add_pos_of_pos_of_nonneg (by positivity) hz
  have hL := lap_tendsto (μ : Measure ℝ) (f := fun x => x^2) (by fun_prop) (fun x => sq_nonneg _) hv
    (fun n => (hr n).le)
  have hc := continuousAt_cpow_const_of_re_pos (z := z) (w := ((α/2:ℝ):ℂ)) (Or.inl hz) (by simp; linarith)
  have hR := lap_tendsto γ (f := fun y => |y|^α) (by fun_prop) (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (hc.tendsto.comp hv) (fun n => (re_pow (hr n).le (fun h => by have := hr n; simp [h] at this)
      (by linarith : 0<α/2) (by linarith)).le)
  exact tendsto_nhds_unique (hL.congr (fun n => lap_identity μ ha hb hμ (hr n))) hR

private lemma exp_bound {z : ℂ} (hz : z.re≤0) : ‖exp z-1‖≤2*‖z‖ := by
  by_cases h : ‖z‖≤1
  · exact norm_exp_sub_one_le h
  · have := norm_sub_le (exp z) 1
    rw [Complex.norm_exp,norm_one] at this
    linarith [Real.exp_le_one_iff.mpr hz]

private lemma scaled_exp (w : ℂ) :
    Tendsto (fun n : ℕ => (n:ℂ)*(exp ((n:ℂ)⁻¹*w)-1)) atTop (𝓝 w) := by
  have hd : HasDerivAt (fun z : ℂ => exp (z*w)) w 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).mul_const w).cexp)
  have hn : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have H : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp H
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp [Nat.ne_of_gt hn]
  simpa [Function.comp_def,smul_eq_mul] using hd.tendsto_slope_zero.comp hn

private lemma lap_linear (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0≤f x) (hi : Integrable f μ) {a : ℂ} (ha : 0≤a.re) :
    Tendsto (fun n : ℕ => (n:ℂ)*(lap μ f ((n:ℂ)⁻¹*a)-1)) atTop
      (𝓝 (-a * ((∫ x, f x ∂μ):ℝ))) := by
  let F := fun (n : ℕ) (x : ℝ) => (n:ℂ)*(exp ((n:ℂ)⁻¹*(-a*(f x:ℂ)))-1)
  have hr (n : ℕ) (x : ℝ) : (((n:ℂ)⁻¹*(-a*(f x:ℂ)))).re≤0 := by
    rw [← ofReal_natCast,← ofReal_inv]
    simp only [mul_re,ofReal_re,ofReal_im,neg_re,neg_im,mul_zero,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp x))
  have B (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ (2*‖a‖)*f x := by
    dsimp [F]
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (exp_bound (hr n x)) (norm_nonneg _)).trans
    by_cases hn : n=0
    · subst n; simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (norm_nonneg a)) (hp x)
    · have hh : (n:ℝ)≠0 := by exact_mod_cast hn
      simp only [norm_mul,norm_neg,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp x)]
      apply le_of_eq
      field_simp [hh] <;> ring
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun x => -a*(f x:ℂ))
    (fun x => (2*‖a‖)*f x) (fun n => by dsimp [F]; fun_prop) (hi.const_mul _)
    (fun n => .of_forall (B n)) (.of_forall (fun x => scaled_exp _))
  have eq (n : ℕ) : ∫ x, F n x ∂μ = (n:ℂ)*(lap μ f ((n:ℂ)⁻¹*a)-1) := by
    rw [show F n = fun x => (n:ℂ)*(exp (-((n:ℂ)⁻¹*a)*(f x:ℂ))-1) by
      funext x; dsimp [F]; congr 3; ring,integral_const_mul,integral_sub _ (integrable_const _)]
    · simp [lap]
    · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
      filter_upwards with x
      rw [Complex.norm_exp,Real.exp_le_one_iff]
      convert hr n x using 2 <;> ring
  simpa only [eq,integral_const_mul,integral_complex_ofReal] using ht


private lemma moment_int {α : ℝ} (ha : 0<α) : Integrable (fun x : ℝ => |x|^α) γ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 2) (ENNReal.ofReal α) (by simp)).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr ha) (by simp)
  simpa [ENNReal.toReal_ofReal ha.le,Real.norm_eq_abs] using h

private lemma moment_pos {α : ℝ} (ha : 0<α) : 0 < OMA.S_mo_450707.moment α := by
  letI : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num)
  rw [OMA.S_mo_450707.moment,integral_pos_iff_support_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _) (moment_int ha)]
  have eq : Function.support (fun z : ℝ => |z|^α) = {0}ᶜ := by
    ext y
    by_cases hy : y=0
    · simp [hy,Real.zero_rpow ha.ne']
    · simpa [Function.mem_support,hy] using (Real.rpow_pos_of_pos (abs_pos.mpr hy) α).ne'
  simp [eq,measure_compl]

private noncomputable def wave (u : ℝ) := exp ((u:ℂ)*I)

private lemma wave_norm (u : ℝ) : ‖wave u‖=1 := by simp [wave,Complex.norm_exp]

private lemma wave_int {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : Measurable f) : Integrable (fun x => wave (f x)) μ := by
  apply (integrable_const (1:ℝ)).mono' (by dsimp [wave]; fun_prop)
  simp [wave_norm]

private lemma perturb (μ ρ : ProbabilityMeasure ℝ) (D u : ℝ)
    (hm : Integrable id (μ : Measure ℝ)) (hn : Integrable id (ρ : Measure ℝ)) :
    ‖charFun (gradientLaw μ ρ D : Measure ℝ) u - lap μ (fun x => x^2) (-I*(D*u:ℝ))‖ ≤
      2*|u| * ∫ p : ℝ × ℝ, |p.1*p.2| ∂(μ:Measure ℝ).prod ρ := by
  let P := (μ:Measure ℝ).prod (ρ:Measure ℝ)
  let A := fun p : ℝ × ℝ => u*(D*p.1^2)
  let B := fun p : ℝ × ℝ => u*(p.1*p.2)
  have hG : charFun (gradientLaw μ ρ D : Measure ℝ) u = ∫ p, wave (A p+B p) ∂P := by
    rw [charFun_apply_real]
    change (∫ x, exp ((u:ℂ)*x*I) ∂(P.map (fun p : ℝ × ℝ => D*p.1^2+p.1*p.2))) = _
    rw [integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with p
    dsimp [A,B,wave]; push_cast; congr 1; ring
  have hQ : lap μ (fun x => x^2) (-I*(D*u:ℝ)) = ∫ p, wave (A p) ∂P := by
    dsimp only [P,A]
    rw [integral_fun_fst (f := fun x : ℝ => wave (u*(D*x^2)))]
    simp [Measure.real,lap]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [wave]; push_cast; congr 1; ring
  have hprod : Integrable (fun p : ℝ × ℝ => |p.1*p.2|) P := (hm.mul_prod hn).abs
  rw [hG,hQ,← integral_sub (wave_int P (by dsimp [A,B]; fun_prop)) (wave_int P (by dsimp [A]; fun_prop)),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hprod.const_mul _)
  filter_upwards with p
  have hsplit : wave (A p+B p)-wave (A p) = wave (A p)*(wave (B p)-1) := by
    simp only [wave,ofReal_add,add_mul,exp_add]; ring
  rw [hsplit,norm_mul,wave_norm,one_mul]
  have h := exp_bound (z := (B p:ℂ)*I) (by simp)
  simpa [wave,B,norm_mul,abs_mul,mul_assoc] using h

private lemma pow_scale {r b : ℝ} (hr : 0<r) (hb : 0<b) (z : ℂ) :
    ((r:ℂ)*z)^(b:ℂ) = (r^b:ℝ)*z^(b:ℂ) := by
  by_cases hz : z=0
  · simp [hz,zero_cpow (ofReal_ne_zero.mpr hb.ne')]
  rw [ofReal_cpow hr.le,cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hz),
    log_ofReal_mul hr hz,ofReal_log hr.le,add_mul,exp_add,
    ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),← cpow_def_of_ne_zero hz]

private lemma scaled_char (μ ρ : ProbabilityMeasure ℝ) {α : ℝ} (ha : 1<α) (hb : α<2)
    (hμ : ∀ t : ℝ, charFun (μ : Measure ℝ) t = (Real.exp (-|t|^α) : ℂ))
    (hm : Integrable id (μ : Measure ℝ)) (hn : Integrable id (ρ : Measure ℝ)) (D t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ)*(charFun (gradientLaw μ ρ D : Measure ℝ) ((n:ℝ)^(-(2/α))*t)-1))
      atTop (𝓝 (-(OMA.S_mo_450707.moment α:ℂ)*(-I*(D*t:ℝ))^((α/2:ℝ):ℂ))) := by
  let r := fun n : ℕ => (n:ℝ)^(-(2/α))
  let z := -I*(D*t:ℝ)
  let a := z^((α/2:ℝ):ℂ)
  let q := fun n : ℕ => lap μ (fun x => x^2) ((r n:ℂ)*z)
  have hz : 0≤z.re := by simp [z]
  have hb₀ : 0<α/2 := by linarith
  have ha' : 0≤a.re := by
    by_cases h : z=0
    · rw [show a = (0:ℂ)^((α/2:ℝ):ℂ) by dsimp only [a]; rw [h],zero_cpow (ofReal_ne_zero.mpr hb₀.ne')]; simp
    · exact (re_pow hz h hb₀ (by linarith)).le
  have hc := lap_linear γ (f := fun y => |y|^α) (by fun_prop) (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (moment_int (by linarith : 0<α)) ha'
  have hq : Tendsto (fun n : ℕ => (n:ℂ)*(q n-1)) atTop (𝓝 (-a*(OMA.S_mo_450707.moment α:ℂ))) := by
    apply hc.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hr : 0<r n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have he : r n^(α/2)=(n:ℝ)⁻¹ := by
      dsimp [r]; rw [← Real.rpow_mul (by positivity),show -(2/α)*(α/2)=-1 by field_simp <;> ring,Real.rpow_neg_one]
    dsimp only [q]
    rw [lap_boundary μ ha hb hμ _ (by simp [mul_re]; positivity),pow_scale hr hb₀,he,ofReal_inv,ofReal_natCast]
  let K := ∫ p : ℝ × ℝ, |p.1*p.2| ∂(μ:Measure ℝ).prod ρ
  have hr0 : Tendsto (fun n : ℕ => (n:ℝ)*r n) atTop (𝓝 0) := by
    have hp : 0<2/α-1 := by have := (lt_div_iff₀ (by linarith : 0<α)).2 (by linarith : 1*α<2); linarith
    apply ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (n:ℝ)^(-(2/α-1)) = (n:ℝ)*r n
    rw [show -(2/α-1)=1+(-(2/α)) by ring,Real.rpow_add (by exact_mod_cast hn : 0<(n:ℝ)),Real.rpow_one]
  have hpert : Tendsto (fun n : ℕ => (n:ℂ)*(charFun (gradientLaw μ ρ D : Measure ℝ) (r n*t)-q n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (g := fun n : ℕ => (n:ℝ)*r n*(2*|t| * K))
    · intro n
      have h := perturb μ ρ D (r n*t) hm hn
      have he : -I*(D*(r n*t):ℝ)=(r n:ℂ)*z := by dsimp [z]; push_cast; ring
      rw [he,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _ : 0≤r n)] at h
      rw [norm_mul,Complex.norm_natCast]
      calc (n:ℝ)*‖charFun (gradientLaw μ ρ D : Measure ℝ) (r n*t)-q n‖
          ≤ (n:ℝ)*(2*(r n*|t|)*K) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
        _ = _ := by ring
    · simpa using hr0.mul_const (2*|t| * K)
  convert hpert.add hq using 2 with n
  · dsimp only [r]; ring
  · ring

private lemma char_sum (ν : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    charFun (sumLaw ν n : Measure ℝ) t = charFun (ν:Measure ℝ) t ^ n := by
  induction n with
  | zero => simp [sumLaw,charFun_dirac]
  | succ n ih =>
    change charFun (Measure.conv (sumLaw ν n : Measure ℝ) (ν:Measure ℝ)) t = _
    rw [charFun_conv,ih,pow_succ]

private lemma levy (v : ℕ → ProbabilityMeasure ℝ) (f : ℝ → ℂ) (hc : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (v n : Measure ℝ) t) atTop (𝓝 (f t))) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto v atTop (𝓝 ν) ∧ ∀ t, charFun (ν:Measure ℝ) t = f t := by
  have ht := isTightMeasureSet_of_tendsto_charFun hc h
  have hK : IsCompact (closure (Set.range v)) := isCompact_closure_of_isTightMeasureSet (by simpa [Set.range,Set.image] using ht)
  obtain ⟨ν,-,φ,hφ,hs⟩ := hK.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  have he (t : ℝ) : charFun (ν:Measure ℝ) t = f t :=
    tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hs) t) ((h t).comp hφ.tendsto_atTop)
  exact ⟨ν,ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr (by simpa only [he] using h),he⟩

end Grad450707

theorem OMA.solution : type_of% @OMA.S_mo_450707.main := by
  intro α D μ ρ ha hb _ hμ hm hn _
  have hp : 0<α/2 := by linarith
  refine ⟨Grad450707.moment_pos (by linarith),Grad450707.levy _ _ ?_ ?_⟩
  · apply Complex.continuous_exp.continuousAt.comp
    apply ContinuousAt.const_mul
    apply (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (show 0<((α/2:ℝ):ℂ).re from hp)).comp
    fun_prop
  · intro t
    have H := Complex.tendsto_one_add_pow_exp_of_tendsto (Grad450707.scaled_char μ ρ ha hb hμ hm hn D t)
    apply H.congr
    intro n
    change _ = charFun ((sumLaw (gradientLaw μ ρ D) n : Measure ℝ).map ((n:ℝ)^(-(2/α)) * ·)) t
    rw [charFun_map_mul,Grad450707.char_sum]
    simp

