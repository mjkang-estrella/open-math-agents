import OMAStatements.S_mo_433182

namespace OMA.LorentzDisk
open Set MeasureTheory Filter OMA.S_mo_433182
open scoped Topology

private abbrev J : Set ℝ := Icc (-1) 1
private noncomputable def scale (x : ℝ) := Real.sqrt (1 - x^2/4)
private noncomputable def root (x : ℝ) := Real.sqrt (1-x^2)
private noncomputable def width (x : ℝ) := root x / scale x
private noncomputable def chart (v : Plane) : Plane := (v.1, v.2 / scale v.1)
private noncomputable def liftZ (v : Plane) := (chart v).1 * (chart v).2 / 2
private noncomputable def quad (x y : ℝ) := x^2 + y^2 - x^2*y^2/4
private def domain : Set Plane := {v | v.1^2 ≤ 1 ∧ v.2^2 ≤ 1 ∧ quad v.1 v.2 ≤ 1}

private theorem inJ {x : ℝ} : x ∈ J ↔ x^2 ≤ 1 := by
  change -1 ≤ x ∧ x ≤ 1 ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ x+1 by linarith)]
  · intro h
    constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]

private theorem scale_pos {x : ℝ} (hx : x^2 ≤ 1) : 0 < scale x :=
  Real.sqrt_pos.2 (by linarith)

private theorem scale_sq {x : ℝ} (hx : x^2 ≤ 1) : (scale x)^2 = 1-x^2/4 :=
  Real.sq_sqrt (by linarith)

private theorem width_nonneg (x : ℝ) : 0 ≤ width x :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem domain_iff (x y : ℝ) :
    (x,y) ∈ domain ↔ x^2 ≤ 1 ∧ (y * scale x)^2 ≤ 1-x^2 := by
  change (x^2 ≤ 1 ∧ y^2 ≤ 1 ∧ quad x y ≤ 1) ↔ _
  constructor
  · rintro ⟨hx,_,h⟩
    refine ⟨hx, ?_⟩
    rw [mul_pow, scale_sq hx]
    unfold quad at h
    linarith
  · rintro ⟨hx,h⟩
    have hs := scale_pos hx
    rw [mul_pow] at h
    have hy : y^2 ≤ 1 := by
      apply le_of_mul_le_mul_right (a := (scale x)^2)
      · rw [one_mul]
        exact h.trans (by rw [scale_sq hx]; nlinarith [sq_nonneg x])
      · positivity
    refine ⟨hx,hy,?_⟩
    rw [scale_sq hx] at h
    unfold quad
    linarith

private theorem image_disk : chart '' disk = domain := by
  ext ⟨x,y⟩
  rw [domain_iff]
  constructor
  · rintro ⟨⟨u,v⟩, huv, he⟩
    change u^2+v^2 ≤ 1 at huv
    change (u,v/scale u) = (x,y) at he
    cases he
    have hu : x^2 ≤ 1 := by nlinarith [sq_nonneg v]
    simpa [(scale_pos hu).ne', hu] using (show x^2 ≤ 1 ∧ v^2 ≤ 1-x^2 from ⟨hu,by linarith⟩)
  · rintro ⟨hx,h⟩
    refine ⟨(x,y*scale x), ?_, ?_⟩
    · change x^2 + (y*scale x)^2 ≤ 1
      linarith
    · simp [chart, (scale_pos hx).ne']

private theorem slice_iff (x y : ℝ) :
    (x,y) ∈ domain ↔ x ∈ J ∧ y ∈ Icc (-width x) (width x) := by
  rw [domain_iff, inJ]
  apply and_congr_right
  intro hx
  have hs := scale_pos hx
  have hr : (root x)^2 = 1-x^2 := Real.sq_sqrt (by linarith)
  change _ ↔ -(root x / scale x) ≤ y ∧ y ≤ root x / scale x
  rw [← neg_div, div_le_iff₀ hs, le_div_iff₀ hs, ← hr]
  have hroot : 0 ≤ root x := Real.sqrt_nonneg _
  rw [← sq_abs (y*scale x), sq_le_sq₀ (abs_nonneg _) hroot, abs_le]

private theorem domain_swap (v : Plane) : v.swap ∈ domain ↔ v ∈ domain := by
  rcases v with ⟨x,y⟩
  change (y^2 ≤ 1 ∧ x^2 ≤ 1 ∧ quad y x ≤ 1) ↔ _
  have he : quad y x = quad x y := by unfold quad; ring
  rw [he]
  change _ ↔ x^2 ≤ 1 ∧ y^2 ≤ 1 ∧ quad x y ≤ 1
  tauto

private theorem scale_cont : Continuous scale := by unfold scale; fun_prop
private theorem root_cont : Continuous root := by unfold root; fun_prop

private theorem chart_boundary : Boundary chart liftZ := by
  have hs (v : Plane) (hv : v ∈ disk) : 0 < scale v.1 := by
    change v.1^2 + v.2^2 ≤ 1 at hv
    exact scale_pos (by nlinarith [sq_nonneg v.2])
  have sc (t : ℝ) : (Real.cos t)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  have sm : ContDiff ℝ 1 (fun t => scale (Real.cos t)) := by
    unfold scale
    apply ContDiff.sqrt <;> first | fun_prop | intro t; have := sc t; linarith
  have cy : ContDiff ℝ 1 (fun t => Real.sin t / scale (Real.cos t)) :=
    Real.contDiff_sin.div sm fun t => (scale_pos (sc t)).ne'
  refine ⟨continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.div
    (scale_cont.comp continuous_fst).continuousOn (fun v hv => (hs v hv).ne')), ?_, ?_, ?_,
    Real.contDiff_cos.prodMk cy, (Real.contDiff_cos.mul cy).div_const 2, ?_⟩
  · intro a ha b hb he
    have hx := congrArg Prod.fst he
    change a.1 = b.1 at hx
    have hy : a.2 / scale a.1 = b.2 / scale b.1 := congrArg Prod.snd he
    rw [← hx] at hy
    exact Prod.ext hx ((div_left_inj' (hs a ha).ne').mp hy)
  · exact ⟨(0,0), by norm_num [normSq], by simp [chart]⟩
  · rintro ⟨x,y⟩ h
    change x^2+y^2 = 1 at h
    have hx : x^2 ≤ 1 := by nlinarith [sq_nonneg y]
    change x^2+(y/scale x)^2 = 1+(x*(y/scale x)/2)^2
    field_simp [(scale_pos hx).ne']
    nlinarith [scale_sq hx, congrArg (fun v : ℝ => x^2*v) (scale_sq hx),
      congrArg (fun v : ℝ => x^2*v) h]
  · intro t
    let X := Real.cos
    let Y := fun t => Real.sin t / scale (Real.cos t)
    have dx := Real.hasDerivAt_cos t
    have dy := (cy.differentiable (by decide)).differentiableAt (x := t)
    have dz : deriv (liftZ ∘ circle) t = ((-Real.sin t)*Y t + X t*deriv Y t)/2 := by
      exact ((dx.mul dy.hasDerivAt).div_const 2).deriv
    rw [dz]
    change _ < (deriv Real.cos t)^2 + (deriv Y t)^2
    rw [dx.deriv]
    have hdisk : circle t ∈ disk := by
      change (Real.cos t)^2 + (Real.sin t)^2 ≤ 1
      nlinarith [Real.sin_sq_add_cos_sq t]
    have hd : chart (circle t) ∈ domain := image_disk ▸ mem_image_of_mem _ hdisk
    have hY : (Y t)^2 ≤ 1 := hd.2.1
    have hx : (X t)^2 ≤ 1 := sc t
    have vel : 0 < (-Real.sin t)^2 + (deriv Y t)^2 := by
      by_cases hsin : Real.sin t = 0
      · have dg := (sm.differentiable (by decide)).differentiableAt (x := t)
        have eq : deriv Y t = Real.cos t / scale (Real.cos t) := by
          have e := ((Real.hasDerivAt_sin t).div dg.hasDerivAt (scale_pos (sc t)).ne').deriv
          change deriv Y t = _ at e
          rw [e, hsin]
          field_simp [(scale_pos (sc t)).ne']
          ring
        have hc : Real.cos t ≠ 0 := by intro hz; simpa [hsin,hz] using Real.sin_sq_add_cos_sq t
        rw [eq]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero hc (scale_pos (sc t)).ne'))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (neg_ne_zero.mpr hsin)) (sq_nonneg _)
    have C := sq_nonneg ((-Real.sin t)*X t - (deriv Y t)*Y t)
    nlinarith [mul_nonneg (show 0 ≤ 2-((X t)^2+(Y t)^2) by linarith) vel.le]

private theorem domain_meas : MeasurableSet domain := by
  unfold domain quad
  measurability

private theorem domain_finite : volume domain ≠ ⊤ := by
  have hs : domain ⊆ J ×ˢ J := fun v hv => ⟨inJ.mpr hv.1, inJ.mpr hv.2.1⟩
  exact ((measure_mono hs).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

private theorem bint {f : Plane → ℝ} (hm : Measurable f) (h : ∀ z, |f z| ≤ 1) :
    IntegrableOn f domain :=
  Measure.integrableOn_of_bounded domain_finite hm.aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using h z)

private abbrev strip (x : ℝ) := Icc (-width x) (width x)

private theorem sliced {f : Plane → ℝ} (hf : IntegrableOn f domain) :
    (∫ z in domain, f z) = ∫ x in J, ∫ y in strip x, f (x,y) := by
  classical
  rw [← integral_indicator domain_meas, Measure.volume_eq_prod]
  have hi := hf.integrable_indicator domain_meas
  rw [Measure.volume_eq_prod] at hi
  rw [integral_prod _ hi, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ strip x
    · rw [indicator_of_mem hy, indicator_of_mem ((slice_iff x y).2 ⟨hx,hy⟩)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((slice_iff x y).1 h).2)]
  · rw [indicator_of_notMem hx]
    have hn (y : ℝ) : (x,y) ∉ domain := fun h => hx ((slice_iff x y).1 h).1
    simp [Set.indicator, hn]

private theorem swapped (f : Plane → ℝ) :
    (∫ z in domain, f z.swap) = ∫ z in domain, f z := by
  classical
  rw [← integral_indicator domain_meas, ← integral_indicator domain_meas, Measure.volume_eq_prod]
  convert! integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (domain.indicator f) using 2 with z
  simp only [Set.indicator, domain_swap]

private theorem boundary_value (S : Graph chart liftZ) (x y : ℝ) (hx : x^2 ≤ 1)
    (hxy : quad x y = 1) : S.height (x,y) = x*y/2 := by
  have hm : normSq (x,y*scale x) = 1 := by
    change x^2+(y*scale x)^2 = 1
    rw [mul_pow,scale_sq hx]
    unfold quad at hxy
    linarith
  simpa [chart, liftZ, (scale_pos hx).ne'] using S.boundary_height _ hm

private theorem edge_quad {x : ℝ} (hx : x ∈ J) {y : ℝ} (hy : y^2 = (width x)^2) :
    quad x y = 1 := by
  have hs := scale_pos (inJ.mp hx)
  have h : y^2*(scale x)^2 = 1-x^2 := by
    rw [hy, width, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    exact Real.sq_sqrt (by linarith [inJ.mp hx])
  rw [scale_sq (inJ.mp hx)] at h
  unfold quad
  linarith

private theorem edges_height (S : Graph chart liftZ) {x : ℝ} (hx : x ∈ J)
    {y : ℝ} (hy : y^2 = (width x)^2) :
    S.height (x,y) = x*y/2 ∧ S.height (y,x) = x*y/2 := by
  have hq := edge_quad hx hy
  have hw : (x,width x) ∈ domain := (slice_iff _ _).mpr ⟨hx, neg_le_self (width_nonneg _), le_rfl⟩
  have hswap : quad y x = quad x y := by unfold quad; ring
  exact ⟨boundary_value S _ _ (inJ.mp hx) hq, by
    rw [boundary_value S _ _ (hy.le.trans hw.2.1) (hswap.trans hq), mul_comm]⟩

private theorem semicircle : (∫ x in J, 2 * root x) = Real.pi := by
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change 2 * (∫ x in (-1 : ℝ)..1, Real.sqrt (1-x^2)) = _
  rw [integral_sqrt_one_sub_sq]
  ring

private theorem wide : Real.pi < ∫ _ in domain, (1 : ℝ) := by
  have hc : IntegrableOn (fun _ : Plane => (1 : ℝ)) domain :=
    bint measurable_const (by simp)
  rw [sliced hc, ← semicircle]
  have eval (x : ℝ) : (∫ _ in strip x, (1 : ℝ)) = 2*width x := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (neg_le_self (width_nonneg x))]
    simp; ring
  simp_rw [eval]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have cw : ContinuousOn width J := root_cont.continuousOn.div scale_cont.continuousOn
    (fun _ hx => (scale_pos (inJ.mp hx)).ne')
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (continuousOn_const.mul root_cont.continuousOn) (continuousOn_const.mul cw)
  · intro x hx
    have hx' := inJ.mp (Ioc_subset_Icc_self hx)
    have hs := scale_pos hx'
    have hle : scale x ≤ 1 := by nlinarith [scale_sq hx', sq_nonneg x]
    have hroot : 0 ≤ root x := Real.sqrt_nonneg _
    have : root x ≤ width x := (le_div_iff₀ hs).mpr (by nlinarith [mul_nonneg hroot (sub_nonneg.mpr hle)])
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  · refine ⟨1/2, by norm_num, ?_⟩
    have hs := scale_pos (x := 1/2) (by norm_num)
    have hlt : scale (1/2) < 1 := by nlinarith [scale_sq (x := 1/2) (by norm_num)]
    have hr : 0 < root (1/2) := Real.sqrt_pos.2 (by norm_num)
    have htt : root (1/2) < width (1/2) :=
      (lt_div_iff₀ hs).mpr (by nlinarith [mul_pos hr (sub_pos.mpr hlt)])
    exact mul_lt_mul_of_pos_left htt (by norm_num)

private noncomputable def lengthDensity (v : ℝ) := Real.sqrt (1-v^2)

private theorem density_bounds (v : ℝ) : 0 ≤ lengthDensity v ∧ lengthDensity v ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg v])⟩

private theorem line_bound (v : Plane → ℝ) (hv : Measurable v) (hv1 : ∀ z, (v z)^2 ≤ 1)
    (hline : ∀ᵐ x : ℝ ∂volume, x ∈ J →
      (∫ y in strip x, v (x,y)) = x * width x) :
    (∫ z in domain, lengthDensity (v z)) ≤ Real.pi := by
  have hm : Measurable (fun z => lengthDensity (v z)) := by unfold lengthDensity; fun_prop
  have hi := bint hm fun z => by
    rw [abs_of_nonneg (density_bounds _).1]
    exact (density_bounds _).2
  rw [sliced hi, ← semicircle]
  apply integral_mono_of_nonneg
  · exact .of_forall fun x => integral_nonneg fun y => (density_bounds _).1
  · exact (continuous_const.mul root_cont).continuousOn.integrableOn_compact isCompact_Icc
  filter_upwards [ae_restrict_of_ae hline, ae_restrict_mem measurableSet_Icc] with x h hx
  have hx' := inJ.mp hx
  have hs := scale_pos hx'
  have hlen : volume.real (strip x) = 2*width x := by
    rw [Real.volume_real_Icc_of_le (neg_le_self (width_nonneg _))]
    ring
  have vi : IntegrableOn (fun y => v (x,y)) (strip x) :=
    Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne
      (hv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun y => (sq_le_one_iff_abs_le_one _).mp (hv1 _))
  have hcomp : (∫ y in strip x, scale x * lengthDensity (v (x,y))) ≤
      ∫ y in strip x, (1 - (x/2)*v (x,y)) := by
    apply integral_mono_of_nonneg
    · exact .of_forall fun _ => mul_nonneg hs.le (density_bounds _).1
    · exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).sub (vi.const_mul _)
    · apply Filter.Eventually.of_forall
      intro y
      have hd : (lengthDensity (v (x,y)))^2 = 1-(v (x,y))^2 := Real.sq_sqrt (by linarith [hv1 (x,y)])
      nlinarith [scale_sq hx', sq_nonneg (scale x - lengthDensity (v (x,y))), sq_nonneg (x/2-v (x,y))]
  have oneInt : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (strip x) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [integral_const_mul, integral_sub oneInt (vi.const_mul (x/2)), setIntegral_const, integral_const_mul, h hx, hlen] at hcomp
  simp only [smul_eq_mul, mul_one] at hcomp
  have hw : width x * scale x = root x := by simp [width, hs.ne']
  have halg : 2*width x - x/2*(x*width x) = scale x * (2*root x) := by
    rw [← hw]
    nlinarith [congrArg (fun c : ℝ => width x*c) (scale_sq hx')]
  rw [halg] at hcomp
  exact le_of_mul_le_mul_left hcomp hs

private theorem area_density (p q : ℝ) (h : p^2+q^2 ≤ 1) :
    Real.sqrt (1-p^2-q^2) + 1 ≤ lengthDensity p + lengthDensity q := by
  let a := lengthDensity p
  let b := lengthDensity q
  let c := Real.sqrt (1-p^2-q^2)
  have ha : a^2 = 1-p^2 := Real.sq_sqrt (by nlinarith [sq_nonneg q])
  have hb : b^2 = 1-q^2 := Real.sq_sqrt (by nlinarith [sq_nonneg p])
  have hc : c^2 = 1-p^2-q^2 := Real.sq_sqrt (by linarith)
  obtain ⟨ha0,ha1⟩ : 0 ≤ a ∧ a ≤ 1 := density_bounds _
  obtain ⟨hb0,hb1⟩ : 0 ≤ b ∧ b ≤ 1 := density_bounds _
  have nonneg : 0 ≤ a+b-1 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1), mul_nonneg hb0 (sub_nonneg.mpr hb1)]
  have sqle : c^2 ≤ (a+b-1)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  have le := (sq_le_sq₀ (show 0 ≤ c from Real.sqrt_nonneg _) nonneg).mp sqle
  change c+1 ≤ a+b
  linarith

private theorem area_bound (S : Graph chart liftZ) :
    area S ≤ 2*Real.pi - ∫ _ in domain, (1 : ℝ) := by
  have ver := S.vertical
  have hor := S.horizontal
  rw [image_disk] at ver hor
  have swapD : Prod.swap ⁻¹' domain = domain := Set.ext domain_swap
  rw [swapD] at hor
  have slice_vals (u v : Plane → ℝ) (hv : Slice domain u v)
      (ends : ∀ x ∈ J, ∀ y : ℝ, y^2 = (width x)^2 → u (x,y) = x*y/2) :
      ∀ᵐ x : ℝ ∂volume, x ∈ J → (∫ y in strip x, v (x,y)) = x*width x := by
    filter_upwards [hv] with x h hx
    have hs := h _ _ (neg_le_self (width_nonneg x)) (fun y hy => (slice_iff _ _).mpr ⟨hx,hy⟩)
    rw [ends x hx _ rfl, ends x hx _ (by ring)] at hs
    rw [hs]
    ring
  have qbound := line_bound S.q S.measurable_q (fun z => by nlinarith [S.slopes z, sq_nonneg (S.p z)])
    (slice_vals _ _ ver (fun _ hx _ hy => (edges_height S hx hy).1))
  have pbound := line_bound (S.p ∘ Prod.swap) (S.measurable_p.comp measurable_swap)
    (fun z => by change (S.p z.swap)^2 ≤ 1; nlinarith [S.slopes z.swap, sq_nonneg (S.q z.swap)])
    (slice_vals _ _ hor (fun _ hx _ hy => (edges_height S hx hy).2))
  change (∫ z in domain, (fun w => lengthDensity (S.p w)) z.swap) ≤ Real.pi at pbound
  rw [swapped (fun w => lengthDensity (S.p w))] at pbound
  have hi (v : Plane → ℝ) (hm : Measurable v) : IntegrableOn (fun z => lengthDensity (v z)) domain :=
    bint (by unfold lengthDensity; fun_prop) fun z => by
      rw [abs_of_nonneg (density_bounds _).1]; exact (density_bounds _).2
  have ia : IntegrableOn (fun z => Real.sqrt (1-(S.p z)^2-(S.q z)^2)) domain :=
    bint (by have := S.measurable_p; have := S.measurable_q; fun_prop) fun z => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (S.p z), sq_nonneg (S.q z)])
  have ic : IntegrableOn (fun _ : Plane => (1 : ℝ)) domain := bint measurable_const (by simp)
  have hsum := integral_mono (ia.add ic) ((hi _ S.measurable_p).add (hi _ S.measurable_q))
    (fun z => area_density _ _ (S.slopes z))
  simp only [Pi.add_apply] at hsum
  rw [integral_add ia ic, integral_add (hi _ S.measurable_p) (hi _ S.measurable_q)] at hsum
  unfold area
  rw [image_disk]
  linarith

private theorem witness_graph : Nonempty (Graph chart liftZ) := by
  classical
  let h (v : Plane) := v.1*v.2/2
  let slopeX := domain.indicator (fun v : Plane => v.2/2)
  let slopeY := domain.indicator (fun v : Plane => v.1/2)
  refine ⟨⟨h, slopeX, slopeY, by unfold h; fun_prop, fun _ _ => rfl,
    (measurable_snd.div_const _).indicator domain_meas,
    (measurable_fst.div_const _).indicator domain_meas, ?_, ?_, ?_⟩⟩
  · intro v
    by_cases hv : v ∈ domain
    · simp only [slopeX,slopeY,indicator_of_mem hv]
      nlinarith [hv.1,hv.2.1]
    · simp [slopeX,slopeY,hv]
  · apply Filter.Eventually.of_forall
    intro x l r hlr hd
    rw [image_disk] at hd
    have he : (∫ y in Icc l r, slopeY (x,y)) = ∫ _ in Icc l r, x/2 :=
      setIntegral_congr_fun measurableSet_Icc (fun y hy => indicator_of_mem (hd y hy) _)
    rw [he,setIntegral_const,Real.volume_real_Icc_of_le hlr]
    simp [h]; ring
  · apply Filter.Eventually.of_forall
    intro x l r hlr hd
    rw [image_disk] at hd
    have he : (∫ y in Icc l r, (slopeX ∘ Prod.swap) (x,y)) = ∫ _ in Icc l r, x/2 :=
      setIntegral_congr_fun measurableSet_Icc (fun y hy => indicator_of_mem (show (y,x) ∈ domain from hd y hy) (fun w : Plane => w.2/2))
    rw [he,setIntegral_const,Real.volume_real_Icc_of_le hlr]
    simp [h]; ring

private theorem counterexample :
    ∃ (G : Plane → Plane) (z : Plane → ℝ), Boundary G z ∧ Nonempty (Graph G z) ∧
      ∃ B < Real.pi, ∀ S : Graph G z, area S ≤ B :=
  ⟨chart,liftZ,chart_boundary,witness_graph,_,by linarith [wide],area_bound⟩

end OMA.LorentzDisk

open OMA.LorentzDisk in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433182.main) := by
  intro claim
  obtain ⟨G,z,hG,_,B,strict,upper⟩ := counterexample
  exact strict.not_ge (claim G z hG B upper)

