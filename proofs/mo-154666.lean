import OMAStatements.S_mo_154666
namespace OMA.TriRate
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology MeasureTheory NNReal
open OMA.S_mo_154666

private noncomputable abbrev psi := Real.smoothTransition
private noncomputable def ave (μ : Measure ℝ) (a b : ℝ) := ∫ y, psi (a+b*y) ∂μ
private noncomputable def rho (μ : Measure ℝ) := ∫ y, |y|^3 ∂μ
private noncomputable abbrev gauss := gaussianReal 0 1

private theorem probRow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (row μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  | succ n ih => unfold row; infer_instance

private theorem gaussRow (n : ℕ) : row gauss n = gaussianReal 0 n := by
  induction n with
  | zero => simp [row,gaussianReal_zero_var]
  | succ n ih => rw [row,ih,gaussianReal_conv_gaussianReal]; simp [Nat.cast_succ,add_comm]

private theorem taylor_control : ∃ K : ℝ, 0≤K ∧ ∀ a : ℝ, ∃ A B : ℝ, ∀ z : ℝ,
    |psi (a+z) - (psi a + A*z + B*z^2)| ≤ K*|z|^3 := by
  have smooth (k : ℕ) : ContDiff ℝ k psi := Real.smoothTransition.contDiff
  have cont : Continuous (iteratedDeriv 3 psi) := (smooth 3).continuous_iteratedDeriv 3 le_rfl
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn cont.continuousOn
  let K := max C 0
  have hK : 0≤K := le_max_right _ _
  have bound (x : ℝ) : |iteratedDeriv 3 psi x| ≤ K := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact (hC x hx).trans (le_max_left _ _)
    have outside : x<0 ∨ 1<x := by by_contra! hn; exact hx ⟨hn.1,hn.2⟩
    rcases outside with hx | hx
    · have e : psi =ᶠ[𝓝 x] (fun _ : ℝ => (0:ℝ)) := (gt_mem_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
      rw [e.iteratedDeriv_eq 3]; simpa [iteratedDeriv_const] using hK
    · have e : psi =ᶠ[𝓝 x] (fun _ : ℝ => (1:ℝ)) := (lt_mem_nhds hx).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
      rw [e.iteratedDeriv_eq 3]; simpa [iteratedDeriv_const] using hK
  refine ⟨K,hK,fun a => ⟨iteratedDeriv 1 psi a,iteratedDeriv 2 psi a / 2,?_⟩⟩
  intro z
  by_cases hz : z=0
  · simp [hz]
  have hne : a ≠ a+z := fun eq => hz (by linarith)
  obtain ⟨s,_,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne (smooth 3).contDiffOn
  have hd (j : ℕ) : iteratedDerivWithin j psi (uIcc a (a+z)) a = iteratedDeriv j psi a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) (smooth j).contDiffAt left_mem_uIcc
  rw [taylor_within_apply] at e
  simp only [hd] at e
  norm_num [Finset.sum_range_succ,Nat.factorial,smul_eq_mul,iteratedDeriv_zero] at e
  have eq : psi (a+z) - (psi a+iteratedDeriv 1 psi a*z+(iteratedDeriv 2 psi a/2)*z^2)
      = iteratedDeriv 3 psi s*z^3/6 := by rw [iteratedDeriv_one]; convert e using 1 <;> ring
  rw [eq,abs_div,abs_mul,abs_pow]
  have := mul_le_mul_of_nonneg_right (bound s) (pow_nonneg (abs_nonneg z) 3)
  have := mul_nonneg hK (pow_nonneg (abs_nonneg z) 3)
  norm_num
  linarith

private theorem boundedInt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) : Integrable (fun x => psi (g x)) μ :=
  Integrable.of_bound (Real.smoothTransition.continuous.measurable.comp hg).aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)] using Real.smoothTransition.le_one (g x))

private theorem approx (μ : Measure ℝ) [IsProbabilityMeasure μ] (hL : MemLp (id : ℝ → ℝ) 3 μ)
    (hm : (∫ y, y ∂μ)=0) (hs : (∫ y, y^2 ∂μ)=1) {a A B K : ℝ}
    (ht : ∀ z, |psi (a+z) - (psi a+A*z+B*z^2)| ≤ K*|z|^3) (b : ℝ) :
    |ave μ a b - (psi a + B*b^2)| ≤ K*|b|^3*rho μ := by
  have h1 : Integrable (fun y : ℝ => y) μ := hL.integrable (by norm_num)
  have h2 : Integrable (fun y : ℝ => y^2) μ := by
    have hv : MemLp (id : ℝ → ℝ) (2:ℕ) μ := hL.mono_exponent (by norm_num)
    simpa [Real.norm_eq_abs,sq_abs] using hv.integrable_norm_pow' (p := 2)
  have h3 : Integrable (fun y : ℝ => |y|^3) μ := by
    simpa [Real.norm_eq_abs] using hL.integrable_norm_pow' (p := 3)
  let poly (y : ℝ) := psi a + (A*b)*y + (B*b^2)*y^2
  have hi : Integrable poly μ := ((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)
  have ep : (∫ y, poly y ∂μ)=psi a+B*b^2 := by
    dsimp only [poly]
    rw [integral_add (f := fun y : ℝ => psi a + (A*b)*y) (g := fun y : ℝ => (B*b^2)*y^2) ((integrable_const _).add (h1.const_mul _)) (h2.const_mul _),
      integral_add (f := fun _ : ℝ => psi a) (g := fun y : ℝ => (A*b)*y) (integrable_const _) (h1.const_mul _),integral_const_mul,integral_const_mul,hm,hs]
    simp
  rw [ave,← ep,← integral_sub (boundedInt _ (by fun_prop)) hi]
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  change _ ≤ (K*|b|^3)*(∫ y, |y|^3 ∂μ)
  rw [← integral_const_mul]
  apply integral_mono ((boundedInt _ (by fun_prop)).sub hi).norm (h3.const_mul _)
  intro y
  have hh := ht (b*y)
  rw [abs_mul,mul_pow] at hh
  change ‖psi (a+b*y)-poly y‖ ≤ K*|b|^3*|y|^3
  rw [Real.norm_eq_abs]
  dsimp [poly]
  convert hh using 1 <;> ring_nf

end OMA.TriRate
namespace OMA.TriRate
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology MeasureTheory NNReal
open OMA.S_mo_154666

private theorem conv_ave (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : ℝ) :
    ave (μ ∗ ν) a b = ∫ x, ave ν (a+b*x) b ∂μ := by
  unfold ave
  rw [integral_conv (boundedInt _ (by fun_prop))]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  congr 1
  ring

private theorem lift_ave (τ μ ν : Measure ℝ) [IsProbabilityMeasure τ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (b E : ℝ) (hb : ∀ t, |ave μ t b - ave ν t b|≤E) (a : ℝ) :
    |ave (τ ∗ μ) a b - ave (τ ∗ ν) a b| ≤ E := by
  have hint (P : Measure ℝ) [IsProbabilityMeasure P] : Integrable (fun x => ave P (a+b*x) b) τ :=
    (boundedInt (τ.prod P) (g := fun xy : ℝ × ℝ => a+b*xy.1+b*xy.2) (by fun_prop)).integral_prod_left
  rw [conv_ave,conv_ave,← integral_sub (hint μ) (hint ν),← Real.norm_eq_abs]
  simpa [Measure.real] using
    (norm_integral_le_of_norm_le_const (μ := τ)
      (f := fun x => ave μ (a+b*x) b - ave ν (a+b*x) b)
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb (a+b*x)))

private theorem replace (μ : Measure ℝ) [IsProbabilityMeasure μ] (b E : ℝ)
    (he : ∀ a, |ave μ a b - ave gauss a b|≤E) (n : ℕ) (a : ℝ) :
    |ave (row μ n) a b - ave (row gauss n) a b| ≤ n*E := by
  induction n generalizing a with
  | zero => simp [row]
  | succ n ih =>
    haveI := probRow μ n
    haveI := probRow gauss n
    rw [row,row]
    have e1 := lift_ave μ (row μ n) (row gauss n) b (n*E) ih a
    have e2 := lift_ave (row gauss n) μ gauss b E he a
    rw [Measure.conv_comm (row gauss n) μ,Measure.conv_comm (row gauss n) gauss] at e2
    have t := abs_sub_le (ave (μ ∗ row μ n) a b) (ave (μ ∗ row gauss n) a b) (ave (gauss ∗ row gauss n) a b)
    push_cast
    linarith

private theorem gauss_sq : (∫ y, y^2 ∂gauss)=1 := by
  have hh := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hh
  simpa using hh

private theorem smooth_error (μ : Measure ℝ) [IsProbabilityMeasure μ] (hL : MemLp (id : ℝ → ℝ) 3 μ)
    (hm : (∫ y, y ∂μ)=0) (hs : (∫ y, y^2 ∂μ)=1) {K : ℝ}
    (ht : ∀ a : ℝ, ∃ A B : ℝ, ∀ z : ℝ, |psi (a+z) - (psi a + A*z + B*z^2)| ≤ K*|z|^3)
    (a b : ℝ) (n : ℕ) :
    |ave (row μ n) a b - ave (gaussianReal 0 n) a b| ≤ n*(K*|b|^3*(rho μ+rho gauss)) := by
  rw [← gaussRow]
  apply replace
  intro t
  obtain ⟨A,B,h⟩ := ht t
  have e1 := approx μ hL hm hs h b
  have e2 := approx gauss (memLp_id_gaussianReal' 3 (by norm_num)) integral_id_gaussianReal gauss_sq h b
  have e := abs_sub_le (ave μ t b) (psi t+B*b^2) (ave gauss t b)
  rw [abs_sub_comm (psi t+B*b^2)] at e
  linarith

end OMA.TriRate
namespace OMA.TriRate
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology MeasureTheory NNReal
open OMA.S_mo_154666

private theorem sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] (u r : ℝ) (hr : 0<r) :
    cdf μ (u-r) ≤ ave μ (u/r) (-1/r) ∧ ave μ (u/r) (-1/r) ≤ cdf μ u := by
  have hi (t : ℝ) : Integrable ((Iic t).indicator (1 : ℝ → ℝ)) μ := (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have e (y : ℝ) : u/r + -1/r*y = (u-y)/r := by ring
  simp only [cdf_eq_real,← integral_indicator_one measurableSet_Iic,ave]
  constructor
  · apply integral_mono (hi _) (boundedInt _ (by fun_prop))
    intro y
    change (Iic (u-r)).indicator 1 y ≤ psi (u/r + -1/r*y)
    rw [e]
    by_cases hy : y≤u-r
    · rw [Set.indicator_of_mem (show y ∈ Iic (u-r) from hy)]
      exact (Real.smoothTransition.one_of_one_le (x := (u-y)/r) ((le_div_iff₀ hr).mpr (by linarith))).ge
    · rw [Set.indicator_of_notMem (show y ∉ Iic (u-r) from hy)]
      exact Real.smoothTransition.nonneg _
  · apply integral_mono (boundedInt _ (by fun_prop)) (hi _)
    intro y
    change psi (u/r + -1/r*y) ≤ (Iic u).indicator 1 y
    rw [e]
    by_cases hy : y≤u
    · rw [Set.indicator_of_mem (show y ∈ Iic u from hy)]
      exact Real.smoothTransition.le_one _
    · rw [Set.indicator_of_notMem (show y ∉ Iic u from hy)]
      exact (Real.smoothTransition.zero_of_nonpos (x := (u-y)/r) (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)).le

private theorem normal_lip {s t : ℝ} (hle : s≤t) : cdf gauss t - cdf gauss s ≤ t-s := by
  have bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    rw [gaussianPDFReal]
    have hp : 1 ≤ √(2*π*(1:ℝ≥0)) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      norm_num
      linarith [Real.pi_gt_three]
    apply mul_le_one₀ _ (by positivity)
    · apply Real.exp_le_one_iff.mpr
      simp <;> nlinarith [sq_nonneg x]
    · exact inv_le_one_of_one_le₀ hp
  rw [cdf_eq_real,cdf_eq_real,← measureReal_sdiff (Iic_subset_Iic.mpr hle) measurableSet_Iic,Iic_sdiff_Iic,
    Measure.real,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg ..)]
  calc
    _ ≤ ∫ _ in Ioc s t, (1:ℝ) := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal ..).integrableOn (by simp [integrableOn_const,Real.volume_Ioc]) measurableSet_Ioc
      exact fun x _ => bound x
    _ = t-s := by simp [Real.volume_real_Ioc_of_le hle]

private theorem normal_scale (n : ℕ) (hn : 0<n) (x : ℝ) :
    cdf (gaussianReal 0 n) (√n*x) = cdf gauss x := by
  have hs : 0<√(n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hn)
  have eq : gauss.map (fun y => √(n:ℝ)*y) = gaussianReal 0 n := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt (by positivity)
  rw [cdf_eq_real,cdf_eq_real,← eq,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  have ep : (fun y : ℝ => √(n:ℝ)*y) ⁻¹' Iic (√n*x) = Iic x := by
    ext y
    exact mul_le_mul_iff_right₀ hs
  rw [ep]

private theorem unsmooth (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0<n) (x δ E : ℝ) (hδ : 0<δ)
    (he : ∀ a, |ave μ a (-1/(√n*δ)) - ave (gaussianReal 0 n) a (-1/(√n*δ))|≤E) :
    |cdf μ (√n*x) - cdf gauss x| ≤ δ+E := by
  let t := √(n:ℝ)*x
  let r := √(n:ℝ)*δ
  have hr : 0<r := by dsimp [r]; positivity
  have h1 := sandwich μ (t+r) r hr
  have h2 := sandwich (gaussianReal 0 n) (t+r) r hr
  have h3 := sandwich μ t r hr
  have h4 := sandwich (gaussianReal 0 n) t r hr
  rw [add_sub_cancel_right] at h1
  have et : t+r=√n*(x+δ) := by dsimp [t,r]; ring
  have es : t-r=√n*(x-δ) := by dsimp [t,r]; ring
  have upper := (abs_le.mp (he ((t+r)/r))).2
  have lower := (abs_le.mp (he (t/r))).1
  have hh1 := normal_lip (s := x) (t := x+δ) (by linarith)
  have hh2 := normal_lip (s := x-δ) (t := x) (by linarith)
  have eu : cdf (gaussianReal 0 n) (t+r) = cdf gauss (x+δ) := by rw [et,normal_scale n hn]
  have el : cdf (gaussianReal 0 n) (t-r) = cdf gauss (x-δ) := by rw [es,normal_scale n hn]
  rw [eu] at h2
  rw [el] at h4
  change |cdf μ t - cdf gauss x|≤_
  change _ - ave (gaussianReal 0 n) ((t+r)/r) (-1/r) ≤ E at upper
  change -E ≤ _ - ave (gaussianReal 0 n) (t/r) (-1/r) at lower
  exact abs_le.mpr ⟨by linarith [h3.2,h4.1],by linarith [h1.1,h2.2]⟩

end OMA.TriRate
open OMA.TriRate OMA.S_mo_154666 MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_154666.main := by
  obtain ⟨K,hK,ht⟩ := taylor_control
  have hρ (P : Measure ℝ) : 0≤rho P := integral_nonneg fun y => pow_nonneg (abs_nonneg y) 3
  have hg := hρ gauss
  refine ⟨1+K*(1+rho gauss),by positivity,?_⟩
  intro n hn μ _ hL hm hs x
  haveI := probRow μ n
  let N : ℝ := n
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn
  let δ := N^(-(1/8:ℝ))
  have hδ : 0<δ := Real.rpow_pos_of_pos hN _
  let b := -1/(√N*δ)
  have eb : |b| = N^(-(3/8:ℝ)) := by
    have er : √N*δ = N^(3/8 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      dsimp only [δ]
      rw [← Real.rpow_add hN]
      norm_num
    dsimp only [b]
    rw [er,abs_div,abs_of_pos (Real.rpow_pos_of_pos hN _),Real.rpow_neg hN.le]
    norm_num
  have scale : N*|b|^3=δ := by
    rw [eb,← Real.rpow_natCast,← Real.rpow_mul hN.le]
    calc
      N * N^(-(3/8:ℝ)*(3:ℕ)) = N ^ (1:ℝ) * N^(-(3/8:ℝ)*(3:ℕ)) := by rw [Real.rpow_one]
      _ = δ := by rw [← Real.rpow_add hN]; norm_num [δ]
  let E := N*(K*|b|^3*(rho μ + rho gauss))
  have smooth (a : ℝ) : |ave (row μ n) a b - ave (gaussianReal 0 n) a b| ≤ E := smooth_error μ hL hm hs ht a b n
  have bd := unsmooth (row μ n) n hn x δ E hδ smooth
  apply bd.trans
  change δ+E ≤ (1+K*(1+rho gauss))*(1+rho μ)*δ
  have eE : E=K*(rho μ+rho gauss)*δ := by dsimp only [E]; rw [← scale]; ring
  rw [eE]
  have hh := mul_nonneg (mul_nonneg (mul_nonneg hK (hρ gauss)) (hρ μ)) hδ.le
  nlinarith [mul_nonneg (hρ μ) hδ.le,mul_nonneg hK hδ.le]
