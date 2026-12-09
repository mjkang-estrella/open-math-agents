import OMAStatements.S_mo_374483

open Complex Set Filter Metric Topology
open scoped NNReal

noncomputable section

open OMA.S_mo_374483

private def disk : Set ℂ := ball 0 1
private def closedDisk : Set ℂ := closedBall 0 1
private def angle (z : ℂ) : ℂ := Complex.exp (z * I)

private lemma norm_angle (z : ℂ) : ‖angle z‖ = Real.exp (-z.im) := by
  simp [angle, Complex.norm_exp, mul_re]

private lemma angle_closed {z : ℂ} (hz : z ∈ closedStrip) : angle z ∈ closedDisk := by
  rw [closedDisk, mem_closedBall_zero_iff, norm_angle]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.1)

private lemma angle_open {z : ℂ} (hz : z ∈ openStrip) : angle z ∈ disk := by
  rw [disk, mem_ball_zero_iff, norm_angle]
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz.1)

private lemma angle_periodic : Function.Periodic angle ((2 * Real.pi : ℝ) : ℂ) := by
  intro z
  unfold angle
  rw [add_mul, Complex.exp_add]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

private lemma hasDeriv_angle (z : ℂ) : HasDerivAt angle (angle z * I) z := by
  unfold angle
  exact ((hasDerivAt_id z).mul_const I).cexp.congr_deriv (by simp)

private lemma closedStrip_convex : Convex ℝ closedStrip :=
  (convex_Icc (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap

private lemma openStrip_open : IsOpen openStrip :=
  isOpen_Ioo.preimage Complex.continuous_im

private lemma openStrip_subset : openStrip ⊆ closedStrip :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

private lemma closedStrip_closed : IsClosed closedStrip :=
  isClosed_Icc.preimage Complex.continuous_im

private lemma closedStrip_uniqueDiff : UniqueDiffOn ℝ closedStrip := by
  apply uniqueDiffOn_convex closedStrip_convex
  refine ⟨⟨0, 1 / 2⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset (openStrip_open.mem_nhds ?_) openStrip_subset
  change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
  norm_num

private lemma angle_lip : LipschitzOnWith 1 angle closedStrip := by
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z _ => (hasDeriv_angle z).differentiableAt) ?_ closedStrip_convex
  intro z hz
  change ‖fderiv ℂ angle z‖ ≤ (1 : ℝ)
  rw [← norm_deriv_eq_norm_fderiv, (hasDeriv_angle z).deriv, norm_mul, norm_I, mul_one]
  exact mem_closedBall_zero_iff.mp (angle_closed hz)

private lemma primitive_step {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F disk)
    {B : ℝ} (hB : ∀ t ∈ disk, ‖F t‖ ≤ B) :
    ∃ P : ℂ → ℂ, (∃ K : NNReal, LipschitzWith K P) ∧
      ∀ t ∈ disk, HasDerivAt P (-I * dslope F 0 t) t := by
  have h0 : (0 : ℂ) ∈ disk := by simp [disk]
  have B_nonneg : 0 ≤ B := (norm_nonneg (F 0)).trans (hB 0 h0)
  have dh : DifferentiableOn ℂ (dslope F 0) disk :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hF
  have hd : DifferentiableOn ℂ (fun t => -I * dslope F 0 t) disk :=
    (differentiableOn_const (c := -I)).mul dh
  obtain ⟨P, hp⟩ := hd.isExactOn_ball
  have bound_map : MapsTo F disk (closedBall (F 0) (2 * B + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    calc
      ‖F t - F 0‖ ≤ ‖F t‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 2 * B + 1 := by linarith [hB t ht, hB 0 h0]
  have hpLip : LipschitzOnWith ⟨2 * B + 1, by positivity⟩ P disk := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun t ht => (hp t ht).differentiableAt) ?_ (convex_ball _ _)
    intro t ht
    change ‖fderiv ℂ P t‖ ≤ 2 * B + 1
    rw [← norm_deriv_eq_norm_fderiv, (hp t ht).deriv, norm_mul, norm_neg, norm_I, one_mul]
    have aux := Complex.norm_dslope_le_div_of_mapsTo_ball hF bound_map ht
    simpa using aux
  obtain ⟨P', hLip, heq⟩ := hpLip.extend_finite_dimension
  refine ⟨P', ⟨_, hLip⟩, fun t ht => ?_⟩
  exact (hp t ht).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht)).symm

private lemma analytic_of_step {F P : ℂ → ℂ}
    (hP : ∀ t ∈ disk, HasDerivAt P (-I * dslope F 0 t) t) :
    DifferentiableOn ℂ P disk :=
  fun t ht => (hP t ht).differentiableAt.differentiableWithinAt

private def liftValue (F : ℂ → ℂ) (z : ℂ) : ℝ := (F (angle z)).im

private lemma lift_periodic (F : ℂ → ℂ) :
    Function.Periodic (liftValue F) ((2 * Real.pi : ℝ) : ℂ) :=
  fun z => congrArg (fun t => (F t).im) (angle_periodic z)

private lemma complex_deriv_lift {F P : ℂ → ℂ}
    (hP : ∀ t ∈ disk, HasDerivAt P (-I * dslope F 0 t) t)
    {z : ℂ} (hz : z ∈ openStrip) :
    HasDerivAt (P ∘ angle) (F (angle z) - F 0) z := by
  have hd := (hP (angle z) (angle_open hz)).comp z (hasDeriv_angle z)
  have hmul : angle z * dslope F 0 (angle z) = F (angle z) - F 0 := by
    simpa [smul_eq_mul] using sub_smul_dslope F 0 (angle z)
  refine hd.congr_deriv ?_
  calc
    (-I * dslope F 0 (angle z)) * (angle z * I) = angle z * dslope F 0 (angle z) := by
      linear_combination -(angle z * dslope F 0 (angle z)) * Complex.I_sq
    _ = F (angle z) - F 0 := hmul

private def line (y x : ℝ) : ℂ := ⟨x, y⟩

private lemma hasDeriv_line (y x : ℝ) : HasDerivAt (line y) (1 : ℂ) x := by
  have h := Complex.ofRealCLM.hasFDerivAt (x := x)
  have h' := h.hasDerivAt.add_const (y * I)
  have hshape : line y = fun t : ℝ => (t : ℂ) + (y : ℂ) * I := by
    funext t
    apply Complex.ext <;> simp [line, mul_re, mul_im]
  rw [hshape]
  simpa using h'

private lemma line_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    line y x ∈ closedStrip := hy

private lemma line_mem_open {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    line y x ∈ openStrip := hy

private lemma line_dist (x y t : ℝ) : dist (line y x) (line t x) = dist y t := by
  rw [Complex.dist_eq_re_im, Real.dist_eq]
  simp [line, Real.sqrt_sq_eq_abs]

private lemma trace_uniform {v : ℂ → ℝ} (hv : ContinuousOn v closedDisk)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    TendstoUniformly (fun t x => v (angle (line t x))) (fun x => v (angle (line y x)))
      (𝓝[Ioo 0 1] y) := by
  have hunif := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hv
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  have hevent : ∀ᶠ t in 𝓝[Ioo 0 1] y, dist t y < δ :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)
  filter_upwards [hevent, self_mem_nhdsWithin] with t ht ht'
  intro x
  apply hclose _ (angle_closed (line_mem hy x)) _ (angle_closed (line_mem (Ioo_subset_Icc_self ht') x))
  calc
    dist (angle (line y x)) (angle (line t x)) ≤ dist (line y x) (line t x) := by
      simpa using angle_lip.dist_le_mul _ (line_mem hy x) _ (line_mem (Ioo_subset_Icc_self ht') x)
    _ = dist y t := line_dist x y t
    _ < δ := by simpa [dist_comm] using ht

private lemma trace_deriv {F P : ℂ → ℂ}
    (hF : ContinuousOn (Complex.im ∘ F) closedDisk)
    (hPc : ContinuousOn P closedDisk)
    (hP : ∀ t ∈ disk, HasDerivAt P (-I * dslope F 0 t) t)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun x => liftValue P (line y x)) (liftValue F (line y x) - (F 0).im) x := by
  have hmem : y ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] y) := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hval := trace_uniform (Complex.continuous_im.comp_continuousOn hPc) hy
  have hcF : ContinuousOn (fun t => (F t).im - (F 0).im) closedDisk :=
    hF.sub continuousOn_const
  have hdiff := trace_uniform hcF hy
  refine hasDerivAt_of_tendstoUniformly hdiff ?_ (fun a => hval.tendsto_at a) x
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro a
  have hd := (complex_deriv_lift hP (line_mem_open ht a)).hasFDerivAt.restrictScalars ℝ
  have hc := hd.comp_hasDerivAt a (hasDeriv_line t a)
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hc
  simpa [liftValue, Function.comp_def, smul_eq_mul] using him

private lemma lift_cont {F : ℂ → ℂ} (hF : ContinuousOn (Complex.im ∘ F) closedDisk) :
    ContinuousOn (liftValue F) closedStrip :=
  hF.comp (by unfold angle; fun_prop) (fun _ => angle_closed)

private lemma lift_bounded {F : ℂ → ℂ} (hF : ContinuousOn F closedDisk) :
    ∃ B : ℝ, ∀ t ∈ disk, ‖F t‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hF.norm
  exact ⟨B, fun t ht => hB (mem_image_of_mem _ (ball_subset_closedBall ht))⟩

private lemma lift_lip {P : ℂ → ℂ} {K : NNReal} (hP : LipschitzWith K P) :
    LipschitzOnWith (‖Complex.imCLM‖₊ * (K * 1)) (liftValue P) closedStrip :=
  Complex.imCLM.lipschitz.comp_lipschitzOnWith (hP.comp_lipschitzOnWith angle_lip)

private lemma shear_eq (u : ℂ → ℝ) :
    angularShear u = fun z => z + (u z : ℂ) := by
  funext z
  apply Complex.ext <;> simp [angularShear]

private lemma shear_lip {P : ℂ → ℂ} {K : NNReal} (hP : LipschitzWith K P) :
    ∃ K' : NNReal, LipschitzOnWith K' (angularShear (liftValue P)) closedStrip := by
  rw [shear_eq]
  exact ⟨_, (LipschitzWith.id.lipschitzOnWith).add
    (Complex.ofRealCLM.lipschitz.comp_lipschitzOnWith (lift_lip hP))⟩

private lemma shear_harmonic {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P disk) :
    InnerProductSpace.HarmonicOnNhd (angularShear (liftValue P)) openStrip := by
  intro z hz
  have anal : AnalyticAt ℂ P (angle z) := hP.analyticAt (isOpen_ball.mem_nhds (angle_open hz))
  have ha : AnalyticAt ℂ angle z := by unfold angle; fun_prop
  have hum := (anal.comp ha).harmonicAt_im
  have hid : InnerProductSpace.HarmonicAt (id : ℂ → ℂ) z :=
    (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) z).harmonicAt
  rw [shear_eq]
  exact hid.add (hum.comp_CLM Complex.ofRealCLM)

private lemma openStrip_closure : closure openStrip = closedStrip := by
  change closure (Complex.im ⁻¹' Ioo (0 : ℝ) 1) = Complex.im ⁻¹' Icc (0 : ℝ) 1
  rw [Complex.closure_preimage_im, closure_Ioo zero_ne_one]

private def logParameter (t : ℂ) : ℂ := 3 - Complex.log (1 - t)

private def oscillator (t : ℂ) : ℂ := Complex.sin (Complex.log (logParameter t))

private lemma logParameter_pos {t : ℂ} (ht : t ∈ closedDisk) :
    0 < (logParameter t).re := by
  have h : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.mp ht
  have hb : ‖(1 : ℂ) - t‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - t‖ ≤ ‖(1 : ℂ)‖ + ‖t‖ := norm_sub_le _ _
      _ ≤ 2 := by simp; linarith
  by_cases h0 : ‖(1 : ℂ) - t‖ = 0
  · simp [logParameter, Complex.log_re, h0]
  · have hp : 0 < ‖(1 : ℂ) - t‖ := (norm_nonneg _).lt_of_ne' h0
    have hle := Real.log_le_sub_one_of_pos hp
    simp only [logParameter, Complex.sub_re, Complex.log_re]
    norm_num at *
    linarith

private lemma sub_re_pos {t : ℂ} (ht : t ∈ closedDisk) (hne : t ≠ 1) :
    0 < (1 - t).re := by
  have h : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.mp ht
  have hre := (Complex.re_le_norm t).trans h
  rw [Complex.sub_re, Complex.one_re]
  apply sub_pos.mpr
  by_contra! hcontra
  have heq : t.re = 1 := le_antisymm hre hcontra
  have hs : t.re ^ 2 + t.im ^ 2 ≤ 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg t]
  have him : t.im = 0 := by rw [heq] at hs; nlinarith
  exact hne (Complex.ext (by simpa using heq) (by simpa using him))

private lemma logParameter_diff {t : ℂ} (ht : t ∈ closedDisk) (hne : t ≠ 1) :
    DifferentiableAt ℂ logParameter t := by
  unfold logParameter
  have hc : DifferentiableAt ℂ (fun _ : ℂ => (3 : ℂ)) t := differentiableAt_const _
  have h1 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) t := differentiableAt_const _
  exact hc.sub ((h1.sub differentiableAt_id).clog (Or.inl (sub_re_pos ht hne)))

private lemma oscillator_diffAt {t : ℂ} (ht : t ∈ closedDisk) (hne : t ≠ 1) :
    DifferentiableAt ℂ oscillator t := by
  unfold oscillator
  exact ((logParameter_diff ht hne).clog (Or.inl (logParameter_pos ht))).csin

private lemma oscillator_diff : DifferentiableOn ℂ oscillator disk := by
  intro t ht
  have hne : t ≠ 1 := by
    intro ht1
    subst t
    simp [disk] at ht
  exact (oscillator_diffAt (ball_subset_closedBall ht) hne).differentiableWithinAt

private lemma oscillator_bound (t : ℂ) : ‖oscillator t‖ ≤ Real.exp Real.pi := by
  set w := Complex.log (logParameter t)
  have hb : |w.im| ≤ Real.pi := by
    simpa only [w, Complex.log_im] using Complex.abs_arg_le_pi (logParameter t)
  have h₁ : ‖Complex.exp (-w * I)‖ ≤ Real.exp Real.pi := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [mul_re] using (abs_le.mp hb).2
  have h₂ : ‖Complex.exp (w * I)‖ ≤ Real.exp Real.pi := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [mul_re] using (neg_le.mp (abs_le.mp hb).1)
  have hn : ‖(2 : ℂ) * Complex.sin w‖ ≤ 2 * Real.exp Real.pi := by
    rw [Complex.two_sin, norm_mul, norm_I, mul_one]
    exact (norm_sub_le _ _).trans (by linarith)
  simp only [norm_mul, Complex.norm_ofNat] at hn
  change ‖Complex.sin w‖ ≤ Real.exp Real.pi
  linarith

private lemma oscillator_im_eq (t : ℂ) :
    (oscillator t).im =
      Real.cos (Complex.log (logParameter t)).re * Real.sinh (logParameter t).arg := by
  rw [oscillator, Complex.sin_eq, Complex.log_im]
  simp [Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.add_im, Complex.mul_im,
    Complex.mul_re]

private lemma logParameter_re_limit :
    Tendsto (fun t => (logParameter t).re) (𝓝[≠] (1 : ℂ)) atTop := by
  have hn : Tendsto (fun t : ℂ => ‖1 - t‖) (𝓝[≠] (1 : ℂ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun t : ℂ => ‖1 - t‖) := by fun_prop
      simpa using (h.continuousAt (x := (1 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℂ) ≤ 𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ht))
  have h : Tendsto (fun t : ℂ => Real.log ‖1 - t‖) (𝓝[≠] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hn
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atBot.1 h (3 - b)] with t ht
  simp only [logParameter, Complex.sub_re, Complex.log_re]
  norm_num
  linarith

private lemma logParameter_arg_limit :
    Tendsto (fun t => (logParameter t).arg) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  let a := fun t => (logParameter t).re
  let b := fun t => (logParameter t).im
  have hB : ∀ t, |b t| ≤ Real.pi := by
    intro t
    simpa [b, logParameter, Complex.sub_im, Complex.log_im] using
      (Complex.abs_arg_le_pi (1 - t))
  have ha : Tendsto (fun t => (a t)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp logParameter_re_limit
  have hb : Tendsto (fun t => b t / a t) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (by simpa using ha.abs.const_mul Real.pi)
    filter_upwards with t
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_inv]
    exact mul_le_mul_of_nonneg_right (hB t) (inv_nonneg.mpr (abs_nonneg (a t)))
  have hnorm : Tendsto (fun t => (1 : ℂ) + (b t / a t : ℝ) * I)
      (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    have hi := (Complex.continuous_ofReal.tendsto 0).comp hb
    simpa using (hi.mul_const I).const_add (1 : ℂ)
  have harg := (Complex.continuousAt_arg (x := 1) (Or.inl (by simp))).tendsto.comp hnorm
  rw [Complex.arg_one] at harg
  apply harg.congr'
  filter_upwards [logParameter_re_limit.eventually_gt_atTop (0 : ℝ)] with t ht
  have heq : (a t : ℂ) * (1 + (b t / a t : ℝ) * I) = logParameter t := by
    apply Complex.ext
    · simp [a, Complex.mul_re, Complex.add_re]
    · simp [a, b, Complex.mul_im, Complex.mul_re]
      field_simp [ne_of_gt ht]
  change (1 + (b t / a t : ℝ) * I).arg = (logParameter t).arg
  rw [← heq, Complex.arg_real_mul _ ht]

private lemma oscillator_cont : ContinuousOn (Complex.im ∘ oscillator) closedDisk := by
  intro t ht
  by_cases hne : t ≠ 1
  · exact (Complex.continuous_im.continuousAt.comp
      (oscillator_diffAt ht hne).continuousAt).continuousWithinAt
  have ht1 : t = 1 := not_ne_iff.mp hne
  subst t
  have hone : (oscillator 1).im = 0 := by
    rw [oscillator_im_eq]
    simp [logParameter, Complex.log_zero]
  have hlim : Tendsto (Complex.im ∘ oscillator) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hs : Tendsto (fun t => |Real.sinh (logParameter t).arg|) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      simpa using ((Real.continuous_sinh.tendsto 0).comp logParameter_arg_limit).abs
    apply squeeze_zero_norm' ?_ hs
    filter_upwards with t
    rw [Function.comp_apply, oscillator_im_eq, Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg (Real.sinh _))
  have hc : ContinuousAt (Complex.im ∘ oscillator) 1 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [Function.comp_apply, hone] using hlim
  exact hc.continuousWithinAt

private def vertical (y : ℝ) : ℂ := ⟨0, y⟩

private lemma angle_vertical (y : ℝ) : angle (vertical y) = (Real.exp (-y) : ℂ) := by
  unfold angle
  rw [Complex.ofReal_exp]
  congr 1
  apply Complex.ext <;> simp [vertical, Complex.mul_re, Complex.mul_im]

private lemma oscillator_real (r : ℝ) (hr : r < 1) (h₃ : 0 < 3 - Real.log (1 - r)) :
    (oscillator (r : ℂ)).re = Real.sin (Real.log (3 - Real.log (1 - r))) := by
  have hw : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by simp
  have hL : logParameter (r : ℂ) = ((3 - Real.log (1 - r) : ℝ) : ℂ) := by
    rw [logParameter, hw, ← Complex.ofReal_log (sub_nonneg.mpr hr.le)]
    push_cast
    rfl
  rw [oscillator, hL, ← Complex.ofReal_log h₃.le, Complex.sin_ofReal_re]

private lemma oscillator_sequence (phase : ℝ) :
    ∃ seq : ℕ → ℝ, Tendsto seq atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, seq n ∈ Ioo (0 : ℝ) 1 ∧
        (oscillator (angle (vertical (seq n)))).re = Real.sin phase := by
  let theta (n : ℕ) : ℝ := phase + 2 * Real.pi * n
  let r (n : ℕ) : ℝ := 1 - Real.exp (3 - Real.exp (theta n))
  let seq (n : ℕ) : ℝ := -Real.log (r n)
  have htheta : Tendsto theta atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    have hh : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hpos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    filter_upwards [tendsto_atTop.1 hh ((a - phase) / (2 * Real.pi))] with n hn
    have h := (div_le_iff₀ hpos).1 hn
    unfold theta
    nlinarith
  have hexp : Tendsto (fun n => Real.exp (theta n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp htheta
  have hsub : Tendsto (fun n => (3 : ℝ) - Real.exp (theta n)) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 hexp (3 - b)] with n hn
    linarith
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (Real.tendsto_exp_atBot.comp hsub).const_sub 1
  have hseq : Tendsto seq atTop (𝓝 0) := by
    have h := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hr
    simpa [seq, Function.comp_def] using h.neg
  refine ⟨seq, hseq, ?_⟩
  have htop : ∀ᶠ n in atTop, seq n < 1 := hseq.eventually_lt_const (by norm_num)
  filter_upwards [htop, tendsto_atTop.1 hexp 4] with n hlt hn
  have hlarge : (3 : ℝ) < Real.exp (theta n) := by linarith
  have hr_lt : r n < 1 := sub_lt_self _ (Real.exp_pos _)
  have hr_pos : 0 < r n := by
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (sub_neg.mpr hlarge)
  have sy_pos : 0 < seq n := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  refine ⟨⟨sy_pos, hlt⟩, ?_⟩
  have harg : 3 - Real.log (1 - r n) = Real.exp (theta n) := by
    dsimp [r]
    rw [sub_sub_cancel, Real.log_exp]
    ring
  rw [angle_vertical, show -seq n = Real.log (r n) by simp [seq], Real.exp_log hr_pos]
  rw [oscillator_real (r n) hr_lt (by rw [harg]; positivity), harg, Real.log_exp]
  unfold theta
  rw [mul_comm (2 * Real.pi)]
  exact Real.sin_add_nat_mul_two_pi phase n

private lemma hasDeriv_vertical (y : ℝ) : HasDerivAt vertical I y := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt.mul_const I
  have heq : vertical = fun x : ℝ => (x : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [vertical, mul_re, mul_im]
  rw [heq]
  simpa using h

private lemma vertical_contDiff' (k : ℕ) : ContDiff ℝ k vertical := by
  have h : vertical = fun x : ℝ => (x : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [vertical, mul_re, mul_im]
  rw [h]
  exact Complex.ofRealCLM.contDiff.mul contDiff_const

private lemma bad_first {P : ℂ → ℂ}
    (hP : ∀ t ∈ disk, HasDerivAt P (-I * dslope oscillator 0 t) t) :
    ¬ ContDiffOn ℝ 1 (liftValue P) closedStrip := by
  intro hc
  let f : ℝ → ℝ := liftValue P ∘ vertical
  let f' : ℝ → ℝ := derivWithin f (Icc 0 1)
  have hcomp : ContDiffOn ℝ 1 f (Icc 0 1) :=
    hc.comp (vertical_contDiff' 1).contDiffOn (fun _ hy => hy)
  have hcon : ContinuousOn f' (Icc 0 1) :=
    hcomp.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have heq (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      f' y = (oscillator (angle (vertical y))).re - (oscillator 0).re := by
    have h₁ := (complex_deriv_lift hP (show vertical y ∈ openStrip from hy)).hasFDerivAt.restrictScalars ℝ
    have h₂ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (h₁.comp_hasDerivAt y (hasDeriv_vertical y))
    have h₃ : HasDerivAt f
        (Complex.imCLM ((ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ
            (oscillator (angle (vertical y)) - oscillator 0))) I)) y := h₂
    have h' := h₃.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one y (Ioo_subset_Icc_self hy))
    simpa [f', f, liftValue, Function.comp_def, smul_eq_mul, mul_im, sub_re, mul_comm] using h'
  have hlim (phase : ℝ) : f' 0 = Real.sin phase - (oscillator 0).re := by
    obtain ⟨s, hs, hsy⟩ := oscillator_sequence phase
    have hmem : ∀ᶠ n in atTop, s n ∈ Icc (0 : ℝ) 1 := hsy.mono fun _ hn =>
      Ioo_subset_Icc_self hn.1
    have hint : Tendsto s atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs, hmem⟩
    have hl : Tendsto (fun n => f' (s n)) atTop (𝓝 (f' 0)) :=
      (hcon 0 (by simp)).tendsto.comp hint
    have he : (fun n => f' (s n)) =ᶠ[atTop] fun _ => Real.sin phase - (oscillator 0).re := by
      filter_upwards [hsy] with n hn
      rw [heq _ hn.1, hn.2]
    exact tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds he
  have h₀ := hlim 0
  have h₁ := hlim (Real.pi / 2)
  rw [Real.sin_zero] at h₀
  rw [Real.sin_pi_div_two] at h₁
  linarith

private lemma trace_succ {F P : ℂ → ℂ}
    (hF : ContinuousOn (Complex.im ∘ F) closedDisk)
    (hPc : ContinuousOn P closedDisk)
    (hP : ∀ t ∈ disk, HasDerivAt P (-I * dslope F 0 t) t)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {k : ℕ}
    (htrace : ContDiff ℝ k (fun x => liftValue F (line y x))) :
    ContDiff ℝ (k + 1 : ℕ) (fun x => liftValue P (line y x)) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun x => (trace_deriv hF hPc hP hy x).differentiableAt, by simp, ?_⟩
  have he : deriv (fun x => liftValue P (line y x)) =
      (fun x => liftValue F (line y x) - (F 0).im) :=
    funext fun x => (trace_deriv hF hPc hP hy x).deriv
  rw [he]
  exact htrace.sub contDiff_const

private lemma bad_succ {F P : ℂ → ℂ} {k : ℕ}
    (hF : ContinuousOn (Complex.im ∘ F) closedDisk)
    (hP : ∀ t ∈ disk, HasDerivAt P (-I * dslope F 0 t) t)
    (hbad : ¬ ContDiffOn ℝ k (liftValue F) closedStrip) :
    ¬ ContDiffOn ℝ (k + 1 : ℕ) (liftValue P) closedStrip := by
  intro hc
  let g : ℂ → ℝ := fun z => fderivWithin ℝ (liftValue P) closedStrip z 1
  have hdiff : ContDiffOn ℝ k (fderivWithin ℝ (liftValue P) closedStrip) closedStrip :=
    hc.fderivWithin closedStrip_uniqueDiff (by simp)
  have hg : ContDiffOn ℝ k g closedStrip :=
    hdiff.clm_apply contDiffOn_const
  have he : EqOn g (fun z => liftValue F z - (F 0).im) openStrip := by
    intro z hz
    have hnhds : closedStrip ∈ 𝓝 z :=
      mem_of_superset (openStrip_open.mem_nhds hz) openStrip_subset
    have hd := (complex_deriv_lift hP hz).hasFDerivAt.restrictScalars ℝ
    have h := Complex.imCLM.hasFDerivAt.comp z hd
    unfold g
    rw [fderivWithin_of_mem_nhds hnhds]
    change fderiv ℝ (fun x => (P (angle x)).im) z 1 = _
    simpa [liftValue, Function.comp_def, smul_eq_mul] using DFunLike.congr_fun h.fderiv (1 : ℂ)
  have eqclosed := he.of_subset_closure hg.continuousOn
    ((lift_cont hF).sub continuousOn_const) openStrip_subset (by rw [openStrip_closure])
  have hc' := hg.congr (fun z hz => (eqclosed hz).symm)
  apply hbad
  convert hc'.add (contDiffOn_const (c := (F 0).im)) using 1
  ext z
  simp

private def Counterexample (k : ℕ) (P : ℂ → ℂ) : Prop :=
  (∃ K : NNReal, LipschitzWith K P) ∧
  DifferentiableOn ℂ P disk ∧
  (∀ y ∈ Icc (0 : ℝ) 1, ContDiff ℝ k (fun x => liftValue P (line y x))) ∧
  ¬ ContDiffOn ℝ k (liftValue P) closedStrip

private lemma all_orders (n : ℕ) : ∃ P, Counterexample (n + 1) P := by
  induction n with
  | zero =>
    obtain ⟨P, ⟨K, hP⟩, hd⟩ := primitive_step oscillator_diff
      (fun t _ => oscillator_bound t)
    refine ⟨P, ⟨K, hP⟩, analytic_of_step hd, ?_, bad_first hd⟩
    intro y hy
    have hc : Continuous (fun x => liftValue oscillator (line y x)) := by
      have hline : Continuous (line y) := continuous_iff_continuousAt.mpr
        fun x => (hasDeriv_line y x).continuousAt
      exact continuousOn_univ.mp ((lift_cont oscillator_cont).comp hline.continuousOn
        (fun x _ => line_mem hy x))
    exact trace_succ oscillator_cont hP.continuous.continuousOn hd hy (contDiff_zero.mpr hc)
  | succ n ih =>
    obtain ⟨F, ⟨K, hF⟩, ha, htrace, hbad⟩ := ih
    obtain ⟨B, hb⟩ := lift_bounded hF.continuous.continuousOn
    obtain ⟨P, ⟨K', hp⟩, hd⟩ := primitive_step ha hb
    have hFc : ContinuousOn (Complex.im ∘ F) closedDisk :=
      Complex.continuous_im.comp_continuousOn hF.continuous.continuousOn
    refine ⟨P, ⟨K', hp⟩, analytic_of_step hd, ?_, bad_succ hFc hd hbad⟩
    intro y hy
    exact trace_succ hFc hp.continuous.continuousOn hd hy (htrace y hy)

private lemma shear_trace {P : ℂ → ℂ} {k : ℕ} {y : ℝ}
    (h : ContDiff ℝ k (fun x => liftValue P (line y x))) :
    ContDiff ℝ k (fun x : ℝ => angularShear (liftValue P) ⟨x, y⟩) := by
  have hl : ContDiff ℝ k (line y) := by
    have hh : line y = fun x : ℝ => (x : ℂ) + (y : ℂ) * I := by
      funext x
      apply Complex.ext <;> simp [line, mul_re, mul_im]
    rw [hh]
    exact Complex.ofRealCLM.contDiff.add contDiff_const
  rw [shear_eq]
  exact hl.add (Complex.ofRealCLM.contDiff.comp h)

private lemma shear_bad {P : ℂ → ℂ} {k : ℕ}
    (hbad : ¬ ContDiffOn ℝ k (liftValue P) closedStrip) :
    ¬ ContDiffOn ℝ k (angularShear (liftValue P)) closedStrip := by
  intro h
  apply hbad
  have he : liftValue P = fun z => (angularShear (liftValue P) z).re - z.re := by
    funext z
    simp [angularShear]
  rw [he]
  exact (Complex.reCLM.contDiff.comp_contDiffOn h).sub Complex.reCLM.contDiff.contDiffOn

theorem OMA.solution : type_of% @OMA.S_mo_374483.main := by
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨P, ⟨L, hP⟩, ha, htrace, hbad⟩ := all_orders n
    obtain ⟨K, hlip⟩ := shear_lip hP
    exact ⟨liftValue P, K, lift_periodic P, hlip, shear_harmonic ha,
      shear_trace (htrace 0 (by norm_num)), shear_trace (htrace 1 (by norm_num)),
      shear_bad hbad⟩

end
