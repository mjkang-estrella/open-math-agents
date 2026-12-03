import OMAStatements.S_mo_119318

namespace OMA.P_mo_119318

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_119318
open scoped Topology NNReal ENNReal

private theorem density_positive {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (s x : Fin d → ℝ) : 0 < density v s x :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ hv

private theorem density_integrable {d : ℕ} (v : ℝ≥0) (s : Fin d → ℝ) :
    Integrable (density v s) :=
  Integrable.fintype_prod (fun k => integrable_gaussianPDFReal (s k) v)

private theorem density_integral {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (s : Fin d → ℝ) :
    (∫ x, density v s x) = 1 := by
  unfold density
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one _ hv]

private theorem mixture_positive {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin (m + 1) → Fin d → ℝ) (x : Fin d → ℝ) : 0 < mixture v s x := by
  unfold mixture
  refine div_pos (Finset.sum_pos (fun j _ => density_positive hv (s j) x) ?_) (by positivity)
  exact ⟨0, Finset.mem_univ _⟩

private theorem mixture_integrable {m d : ℕ} (v : ℝ≥0) (s : Fin m → Fin d → ℝ) :
    Integrable (mixture v s) := by
  change Integrable (fun x => (∑ j, density v (s j) x) / (m : ℝ))
  simp only [div_eq_mul_inv]
  exact (integrable_finsetSum Finset.univ fun j _ => density_integrable v (s j)).mul_const ((m : ℝ)⁻¹)

private theorem mixture_integral {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin (m + 1) → Fin d → ℝ) : (∫ x, mixture v s x) = 1 := by
  unfold mixture
  simp only [div_eq_mul_inv, integral_mul_const]
  rw [integral_finsetSum _ (fun j _ => density_integrable v (s j))]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  simp [density_integral hv, hm]

private theorem density_ratio {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (target s x : Fin d → ℝ) :
    density v s x = density v target x * Real.exp (affineScore v target s x) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  unfold density affineScore
  rw [Finset.sum_div, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  simp only [gaussianPDFReal_def]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem mixture_ratio {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (target : Fin d → ℝ) (s : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    mixture v s x = density v target x * score v target s x / m := by
  unfold mixture score
  simp_rw [density_ratio hv target (s _) x]
  rw [Finset.mul_sum]

private theorem score_continuous {m d : ℕ} (v : ℝ≥0) (target : Fin d → ℝ)
    (s : Fin m → Fin d → ℝ) : Continuous (score v target s) := by
  unfold score affineScore
  fun_prop

private theorem region_measurable {m d : ℕ} (v : ℝ≥0) (target : Fin d → ℝ)
    (s : Fin m → Fin d → ℝ) (c : ℝ) : MeasurableSet (region v target s c) :=
  (score_continuous v target s).measurable measurableSet_Iic

private theorem score_positive {m d : ℕ} (v : ℝ≥0) (target : Fin d → ℝ)
    (s : Fin (m + 1) → Fin d → ℝ) (x : Fin d → ℝ) :
    0 < score v target s x := by
  unfold score
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩

private theorem NP_inequality {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (target : Fin d → ℝ) (s : Fin (m + 1) → Fin d → ℝ)
    {c : ℝ} (hc : 0 < c) {D : Set (Fin d → ℝ)} (hD : MeasurableSet D) :
    power v target D - power v target (region v target s c) ≤
      ((m + 1 : ℕ) : ℝ) / c *
        (errorMass v s D - errorMass v s (region v target s c)) := by
  let C : ℝ := ((m + 1 : ℕ) : ℝ) / c
  let E := region v target s c
  let f (x : Fin d → ℝ) := density v target x - C * mixture v s x
  have hf : Integrable f :=
    (density_integrable v target).sub ((mixture_integrable v s).const_mul C)
  have hE : MeasurableSet E := region_measurable v target s c
  have hsign (x : Fin d → ℝ) :
      f x = density v target x * ((c - score v target s x) / c) := by
    dsimp [f, C]
    rw [mixture_ratio hv target s x]
    have hm : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  have hineq : (∫ x in D, f x) ≤ ∫ x in E, f x := by
    rw [← integral_indicator hD, ← integral_indicator hE]
    apply integral_mono (hf.indicator hD) (hf.indicator hE)
    intro x
    by_cases hxD : x ∈ D <;> by_cases hxE : x ∈ E
    · simp only [indicator_of_mem hxD, indicator_of_mem hxE, le_rfl]
    · simp only [indicator_of_mem hxD, indicator_of_notMem hxE]
      rw [hsign]
      apply mul_nonpos_of_nonneg_of_nonpos (density_positive hv target x).le
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hxE)) hc.le
    · simp only [indicator_of_notMem hxD, indicator_of_mem hxE]
      rw [hsign]
      exact mul_nonneg (density_positive hv target x).le
        (div_nonneg (sub_nonneg.mpr hxE) hc.le)
    · simp only [indicator_of_notMem hxD, indicator_of_notMem hxE, le_rfl]
  have splitIntegral (F : Set (Fin d → ℝ)) :
      (∫ x in F, f x) = power v target F - C * errorMass v s F := by
    unfold f power errorMass
    rw [integral_sub (density_integrable v target).integrableOn
      ((mixture_integrable v s).const_mul C).integrableOn, integral_const_mul]
  rw [splitIntegral D, splitIntegral E] at hineq
  change power v target D - power v target E ≤ C * (errorMass v s D - errorMass v s E)
  nlinarith

private noncomputable def errorMeasure {m d : ℕ} (v : ℝ≥0) (s : Fin m → Fin d → ℝ) :
    Measure (Fin d → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (mixture v s x))

private theorem errorMeasure_real {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin (m + 1) → Fin d → ℝ) {D : Set (Fin d → ℝ)} (hD : MeasurableSet D) :
    (errorMeasure v s).real D = errorMass v s D := by
  rw [errorMeasure, measureReal_def, withDensity_apply _ hD,
    ← ofReal_integral_eq_lintegral_ofReal (mixture_integrable v s).integrableOn
      (ae_of_all _ fun x => (mixture_positive hv s x).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (mixture_positive hv s x).le)]
  rfl

private theorem errorMeasure_prob {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin (m + 1) → Fin d → ℝ) : IsProbabilityMeasure (errorMeasure v s) := by
  constructor
  rw [errorMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (mixture_integrable v s)
      (ae_of_all _ fun x => (mixture_positive hv s x).le),
    mixture_integral hv, ENNReal.ofReal_one]

end OMA.P_mo_119318
namespace OMA.P_mo_119318

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_119318
open scoped Topology NNReal ENNReal

private theorem convex_exp_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∃ i, a i ≠ 0) :
    StrictConvexOn ℝ univ (fun t : ℝ => ∑ i, Real.exp (a i * t + b i)) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy q r hq hr hqr
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have blend (i : ι) :
      a i * (q * x + r * y) + b i = q * (a i * x + b i) + r * (a i * y + b i) := by
    calc
      _ = q * (a i * x) + r * (a i * y) + (q + r) * b i := by rw [hqr]; ring
      _ = _ := by ring
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · rw [blend]
    exact strictConvexOn_exp.convexOn.2 (mem_univ _) (mem_univ _) hq.le hr.le hqr
  · rw [blend]
    apply strictConvexOn_exp.2 (mem_univ _) (mem_univ _) _ hq hr hqr
    intro he
    exact hxy ((mul_left_cancel₀ hj) (add_right_cancel he))

private theorem strict_level_finite {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f) (c : ℝ) :
    {x | f x = c}.Finite := by
  let E := {x | f x = c}
  have hthree {x y z : ℝ} (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
      (hxy : x < y) (hyz : y < z) : False := by
    let q := (z - y) / (z - x)
    let r := (y - x) / (z - x)
    have hzx : 0 < z - x := by linarith
    have hq : 0 < q := div_pos (sub_pos.mpr hyz) hzx
    have hr : 0 < r := div_pos (sub_pos.mpr hxy) hzx
    have hqr : q + r = 1 := by dsimp [q, r]; field_simp; ring
    have hzy : q * x + r * z = y := by dsimp [q, r]; field_simp; ring
    have h := hf.2 (mem_univ x) (mem_univ z) (ne_of_lt (hxy.trans hyz)) hq hr hqr
    change f (q * x + r * z) < q * f x + r * f z at h
    change f x = c at hx
    change f y = c at hy
    change f z = c at hz
    rw [hzy, hx, hy, hz, ← add_mul, hqr, one_mul] at h
    exact (lt_irrefl c h)
  by_cases hE : E.Subsingleton
  · exact hE.finite
  · obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hE
    have hpair : ∃ a ∈ E, ∃ b ∈ E, a < b := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, hx, y, hy, hlt⟩
      · exact ⟨y, hy, x, hx, hgt⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hpair
    refine ((finite_singleton b).insert a).subset ?_
    intro x hx
    by_contra hn
    have hxa : x ≠ a := fun h => hn (by simp [h])
    have hxb : x ≠ b := fun h => hn (by simp [h])
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · exact hthree hx ha hb hlt hab
    · rcases lt_or_gt_of_ne hxb with hlt' | hgt'
      · exact hthree ha hx hb hgt hlt'
      · exact hthree ha hb hx hab hgt'

private theorem fiber_score {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (target : Fin (d + 1) → ℝ) (s : Fin (m + 1) → Fin (d + 1) → ℝ)
    (k : Fin (d + 1)) (hk : s 0 k ≠ target k) (z : Fin d → ℝ) :
    StrictConvexOn ℝ univ (fun u : ℝ => score v target s (k.insertNth u z)) := by
  let a (j : Fin (m + 1)) := (s j k - target k) / (v : ℝ)
  let b (j : Fin (m + 1)) := affineScore v target (s j) (k.insertNth 0 z)
  have eqn (j : Fin (m + 1)) (u : ℝ) :
      affineScore v target (s j) (k.insertNth u z) = a j * u + b j := by
    dsimp [a, b, affineScore]
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]
    ring
  have ha : a 0 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hk) (by exact_mod_cast hv)
  convert convex_exp_sum a b ⟨0, ha⟩ using 1
  ext u
  unfold score
  simp_rw [eqn]

private theorem score_null_level {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (target : Fin (d + 1) → ℝ) (s : Fin (m + 1) → Fin (d + 1) → ℝ)
    (hsep : s 0 ≠ target) (c : ℝ) :
    volume {x | score v target s x = c} = 0 := by
  classical
  have hcoord : ∃ k, s 0 k ≠ target k := by
    by_contra! h
    exact hsep (funext h)
  obtain ⟨k, hk⟩ := hcoord
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k
  let E := {x | score v target s x = c}
  have hE : MeasurableSet E := (score_continuous v target s).measurable (measurableSet_singleton c)
  have hpres : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k
  have hp := hpres.symm.map_eq
  rw [← hp, Measure.map_apply e.symm.measurable hE, Measure.prod_apply_symm (e.symm.measurable hE)]
  have hs (z : Fin d → ℝ) :
      volume ((fun (u : ℝ) => (u, z)) ⁻¹' (e.symm ⁻¹' E)) = 0 := by
    change volume {u | score v target s (e.symm (u, z)) = c} = 0
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact (strict_level_finite (fiber_score hv target s k hk z) c).countable.measure_zero _
  simp_rw [hs]
  simp

private theorem continuous_cdf_no_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ c : ℝ, μ {c} = 0) : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_, (cdf μ).right_continuous x⟩
  apply continuousWithinAt_Iio_iff_Iic.mp
  apply ((monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq).mpr
  have hz := (cdf μ).measure_singleton x
  rw [measure_cdf μ, hμ, eq_comm, ENNReal.ofReal_eq_zero] at hz
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) (by linarith)

private theorem threshold_exists {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (target : Fin (d + 1) → ℝ) (s : Fin (m + 1) → Fin (d + 1) → ℝ)
    (hsep : s 0 ≠ target) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ errorMass v s (region v target s c) = ε := by
  let μ := errorMeasure v s
  have hμ : IsProbabilityMeasure μ := errorMeasure_prob hv s
  let ν := μ.map (score v target s)
  have hfun := (score_continuous v target s).measurable
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hfun.aemeasurable
  have h0 (c : ℝ) : ν {c} = 0 := by
    change μ.map (score v target s) {c} = 0
    rw [Measure.map_apply hfun (measurableSet_singleton c)]
    exact withDensity_absolutelyContinuous _ _ (score_null_level hv target s hsep c)
  have hc := continuous_cdf_no_atoms ν h0
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hε)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hε₁)).exists
  have hab : a ≤ b := by
    by_contra! h
    have hle := monotone_cdf ν h.le
    linarith
  obtain ⟨c, _, hc'⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le, hb.le⟩
  change cdf ν c = ε at hc'
  rw [cdf_eq_real, measureReal_def] at hc'
  change (μ.map (score v target s) (Iic c)).toReal = ε at hc'
  rw [Measure.map_apply hfun measurableSet_Iic] at hc'
  change (errorMeasure v s).real (region v target s c) = ε at hc'
  rw [errorMeasure_real hv s (region_measurable v target s c)] at hc'
  refine ⟨c, ?_, hc'⟩
  by_contra! hpos
  have hE : region v target s c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_ge (le_trans hx hpos)) (score_positive v target s x)
  rw [hE, errorMass, setIntegral_empty] at hc'
  linarith

private theorem all_budgets {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (target : Fin (d + 1) → ℝ) (s : Fin (m + 1) → Fin (d + 1) → ℝ)
    (hsep : s 0 ≠ target) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (∃ c : ℝ, 0 < c ∧
      MeasurableSet (region v target s c) ∧
      errorMass v s (region v target s c) = ε ∧
      ∀ D : Set (Fin (d + 1) → ℝ), MeasurableSet D →
        power v target D - power v target (region v target s c) ≤
          ((m + 1 : ℕ) : ℝ) / c * (errorMass v s D - ε)) ∧
    (∀ D : Set (Fin (d + 1) → ℝ), MeasurableSet D → errorMass v s D < ε →
      ∃ c : ℝ, MeasurableSet (region v target s c) ∧
        errorMass v s (region v target s c) < ε ∧
        power v target D < power v target (region v target s c)) := by
  constructor
  · obtain ⟨c, hc, he⟩ := threshold_exists hv target s hsep hε hε₁
    refine ⟨c, hc, region_measurable v target s c, he, ?_⟩
    intro D hD
    simpa only [he] using NP_inequality hv target s hc hD
  · intro D hD hlt
    let η := (errorMass v s D + ε) / 2
    have hDnonneg : 0 ≤ errorMass v s D :=
      integral_nonneg fun x => (mixture_positive hv s x).le
    have hη₀ : 0 < η := by dsimp [η]; linarith
    have hη : η < ε := by dsimp [η]; linarith
    have hDη : errorMass v s D < η := by dsimp [η]; linarith
    obtain ⟨c, hc, he⟩ := threshold_exists hv target s hsep hη₀ (hη.trans hε₁)
    refine ⟨c, region_measurable v target s c, he ▸ hη, ?_⟩
    have h := NP_inequality hv target s hc hD
    rw [he] at h
    have hneg := mul_neg_of_pos_of_neg
      (show 0 < (((m + 1 : ℕ) : ℝ) / c) by positivity) (sub_neg.mpr hDη)
    linarith

end OMA.P_mo_119318
namespace OMA.P_mo_119318

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_119318
open scoped Topology NNReal ENNReal

private noncomputable def planarScore (x : Fin 2 → ℝ) : ℝ :=
  Real.exp (x 0) + Real.exp (x 1)

private def planarRegion : Set (Fin 2 → ℝ) :=
  {x | planarScore x ≤ 2}

private theorem planarScore_continuous : Continuous planarScore := by
  unfold planarScore
  fun_prop

private theorem exit_ray {X : Type*} [TopologicalSpace X] {U : Set X} {x : X}
    (f : ℝ → X) (hf : Continuous f) (hfx : f 0 = x) (hout : ∀ t : ℝ, 0 < t → f t ∉ U) :
    x ∉ interior U := by
  intro hx
  have hpre : f ⁻¹' interior U ∈ 𝓝 (0 : ℝ) :=
    (hf.isOpen_preimage _ isOpen_interior).mem_nhds (show f 0 ∈ interior U by rwa [hfx])
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hpre
  have ht : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  exact hout (r / 2) (by positivity) (interior_subset (hR ht))

private theorem boundary_not_interior {x : Fin 2 → ℝ} (hx : planarScore x = 2) :
    x ∉ interior planarRegion := by
  refine exit_ray (fun t k => x k + t) (by fun_prop) (by funext k; simp) ?_
  intro t ht h
  change Real.exp (x 0 + t) + Real.exp (x 1 + t) ≤ 2 at h
  rw [Real.exp_add, Real.exp_add, ← add_mul] at h
  change planarScore x * Real.exp t ≤ 2 at h
  rw [hx] at h
  linarith [Real.one_lt_exp_iff.mpr ht]

private theorem midpoint_interior {x y : Fin 2 → ℝ}
    (hx : planarScore x = 2) (hy : planarScore y = 2) (hxy : x ≠ y) :
    (fun k => (x k + y k) / 2) ∈ interior planarRegion := by
  have hk : ∃ k, x k ≠ y k := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨k, hk⟩ := hk
  have scale (a b : ℝ) : (a + b) / 2 = ((1 : ℝ) / 2) • a + ((1 : ℝ) / 2) • b := by
    simp only [smul_eq_mul]
    ring
  have hle (i : Fin 2) : Real.exp ((x i + y i) / 2) ≤ (Real.exp (x i) + Real.exp (y i)) / 2 := by
    rw [scale (x i) (y i), scale (Real.exp (x i)) (Real.exp (y i))]
    exact strictConvexOn_exp.convexOn.2 (mem_univ _) (mem_univ _) (by norm_num)
      (by norm_num) (by norm_num)
  have hlt : Real.exp ((x k + y k) / 2) < (Real.exp (x k) + Real.exp (y k)) / 2 := by
    rw [scale (x k) (y k), scale (Real.exp (x k)) (Real.exp (y k))]
    exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hk (by norm_num) (by norm_num) (by norm_num)
  apply interior_maximal (s := planarRegion) (t := {z | planarScore z < 2})
    (fun z hz => show planarScore z ≤ 2 from le_of_lt (show planarScore z < 2 from hz))
    (isOpen_lt planarScore_continuous continuous_const)
  change Real.exp ((x 0 + y 0) / 2) + Real.exp ((x 1 + y 1) / 2) < 2
  unfold planarScore at hx hy
  have hcases : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  rcases hcases with rfl | rfl <;> linarith [hle 0, hle 1]

private theorem infinite_boundary : {x | planarScore x = 2}.Infinite := by
  let f (n : ℕ) : Fin 2 → ℝ := ![-(n : ℝ), Real.log (2 - Real.exp (-(n : ℝ)))]
  have hi : Function.Injective f := by
    intro m n h
    have hn := congrFun h 0
    change -(m : ℝ) = -(n : ℝ) at hn
    exact_mod_cast (neg_injective hn)
  apply (infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  have hn : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
  change Real.exp (-(n : ℝ)) + Real.exp (Real.log (2 - Real.exp (-(n : ℝ)))) = 2
  rw [Real.exp_log (by linarith)]
  ring

private theorem dot_continuous (a : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ => ∑ k, a k * x k) := by fun_prop

private theorem nonpolyhedral : ¬ Polyhedral planarRegion := by
  classical
  rintro ⟨F, hF⟩
  let B := {x | planarScore x = 2}
  let C (p : (Fin 2 → ℝ) × ℝ) :=
    {x ∈ B | p.1 ≠ 0 ∧ (∑ k, p.1 k * x k) = p.2}
  have bound (p : (Fin 2 → ℝ) × ℝ) (hp : p ∈ F) {x : Fin 2 → ℝ}
      (hx : x ∈ planarRegion) : (∑ k, p.1 k * x k) ≤ p.2 := by
    rw [hF] at hx
    exact hx p hp
  have hcover : B ⊆ ⋃ p ∈ (↑F : Set ((Fin 2 → ℝ) × ℝ)), C p := by
    intro x hx
    apply mem_iUnion₂.mpr
    by_contra! hc
    let U (p : (Fin 2 → ℝ) × ℝ) : Set (Fin 2 → ℝ) :=
      if p.1 = 0 then univ else {y | (∑ k, p.1 k * y k) < p.2}
    have hU (p : (Fin 2 → ℝ) × ℝ) : IsOpen (U p) := by
      unfold U
      split
      · exact isOpen_univ
      · exact isOpen_lt (dot_continuous p.1) continuous_const
    have hxD : x ∈ planarRegion := le_of_eq hx
    have hxU : x ∈ ⋂ p ∈ F, U p := by
      refine mem_iInter₂.mpr fun p hp => ?_
      unfold U
      split
      · exact mem_univ _
      · rename_i hp0
        have hne : (∑ k, p.1 k * x k) ≠ p.2 := fun h => hc p hp ⟨hx, hp0, h⟩
        exact (bound p hp hxD).lt_of_ne hne
    have hUD : (⋂ p ∈ F, U p) ⊆ planarRegion := by
      intro y hy
      rw [hF]
      intro p hp
      have hym := mem_iInter₂.mp hy p hp
      by_cases hp0 : p.1 = 0
      · have hb := bound p hp hxD
        simpa [hp0] using hb
      · simp only [U, if_neg hp0] at hym
        exact le_of_lt (show (∑ k, p.1 k * y k) < p.2 from hym)
    exact boundary_not_interior hx (interior_maximal hUD (isOpen_biInter_finset fun p _ => hU p) hxU)
  have hsmall (p : (Fin 2 → ℝ) × ℝ) (hp : p ∈ F) : (C p).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    let z (k : Fin 2) := (x k + y k) / 2
    have hz : z ∈ interior planarRegion := midpoint_interior hx.1 hy.1 hxy
    have hzp : (∑ k, p.1 k * z k) = p.2 := by
      have he (k : Fin 2) : p.1 k * z k = (p.1 k * x k + p.1 k * y k) / 2 := by dsimp [z]; ring
      simp_rw [he]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2.2, hy.2.2]
      ring
    have hpos : 0 < ∑ k, (p.1 k)^2 := by
      have hk : ∃ k, p.1 k ≠ 0 := by
        by_contra! h
        exact hx.2.1 (funext h)
      obtain ⟨k, hk⟩ := hk
      exact Finset.sum_pos' (fun i _ => sq_nonneg (p.1 i)) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
    refine (exit_ray (U := planarRegion) (x := z) (fun t k => z k + t * p.1 k)
      (by fun_prop) (by funext k; simp) ?_) hz
    intro t ht hzt
    have hlo := bound p hp hzt
    have calcSum : (∑ k, p.1 k * (z k + t * p.1 k)) =
        (∑ k, p.1 k * z k) + t * (∑ k, (p.1 k)^2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    change (∑ k, p.1 k * (z k + t * p.1 k)) ≤ p.2 at hlo
    rw [calcSum, hzp] at hlo
    linarith [mul_pos ht hpos]
  exact infinite_boundary ((F.finite_toSet.biUnion fun p hp => (hsmall p hp).finite).subset hcover)

private theorem positive_mass_of_open_subset {d m : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin (m + 1) → Fin d → ℝ)
    {U D : Set (Fin d → ℝ)} (hU : IsOpen U) (hn : U.Nonempty) (hsub : U ⊆ D) :
    0 < errorMass v s D := by
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all (volume.restrict D) fun x => (mixture_positive hv s x).le)
    (mixture_integrable v s).integrableOn).2
  apply hpos
  have hs : Function.support (mixture v s) = univ := by
    ext x
    simp [Function.mem_support, (mixture_positive hv s x).ne']
  rw [hs, univ_inter]
  exact (hU.measure_pos volume hn).trans_le (measure_mono hsub)

private theorem planar_example :
    ∃ (target : Fin 2 → ℝ) (s : Fin 2 → Fin 2 → ℝ) (c : ℝ),
      Function.Injective s ∧ (∀ j, s j ≠ target) ∧ 0 < c ∧
      0 < errorMass 1 s (region 1 target s c) ∧
      errorMass 1 s (region 1 target s c) < 1 ∧
      ¬ Polyhedral (region 1 target s c) ∧
      ∀ D : Set (Fin 2 → ℝ), MeasurableSet D →
        errorMass 1 s D ≤ errorMass 1 s (region 1 target s c) →
          power 1 target D ≤ power 1 target (region 1 target s c) := by
  let target : Fin 2 → ℝ := 0
  let s : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let c : ℝ := 2 * Real.exp (-(1 / 2))
  have hid : region 1 target s c = planarRegion := by
    ext x
    have h₀ : affineScore 1 target (s 0) x = x 0 + -(1 / 2) := by
      norm_num [affineScore, Fin.sum_univ_two, target, s]
    have h₁ : affineScore 1 target (s 1) x = x 1 + -(1 / 2) := by
      norm_num [affineScore, Fin.sum_univ_two, target, s]
    change score 1 target s x ≤ c ↔ planarScore x ≤ 2
    rw [score, Fin.sum_univ_two, h₀, h₁, Real.exp_add, Real.exp_add, ← add_mul]
    exact mul_le_mul_iff_of_pos_right (Real.exp_pos _)
  have hsep : ∀ j, s j ≠ target := by
    intro j h
    have he := congrFun h j
    fin_cases j <;> norm_num [s, target] at he
  have hinj : Function.Injective s := by
    intro j k h
    have he := congrFun h j
    fin_cases j <;> fin_cases k <;> first | rfl | norm_num [s] at he
  refine ⟨target, s, c, hinj, hsep, by dsimp [c]; positivity, ?_, ?_, ?_, ?_⟩
  · rw [hid]
    refine positive_mass_of_open_subset (by norm_num) s
      (U := {x | planarScore x < 2}) (isOpen_lt planarScore_continuous continuous_const) ?_
      (fun x hx => show planarScore x ≤ 2 from le_of_lt (show planarScore x < 2 from hx))
    refine ⟨fun _ => -1, ?_⟩
    change Real.exp (-1) + Real.exp (-1) < 2
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  · let E := region (1 : ℝ≥0) target s c
    have hcpos : 0 < errorMass 1 s Eᶜ := by
      refine positive_mass_of_open_subset (by norm_num) s
        (U := {x | 2 < planarScore x}) (isOpen_lt continuous_const planarScore_continuous) ?_ ?_
      · refine ⟨fun _ => 1, ?_⟩
        change 2 < Real.exp 1 + Real.exp 1
        linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)]
      · intro x hx
        change x ∉ region 1 target s c
        rw [hid]
        exact not_le_of_gt (show 2 < planarScore x from hx)
    have hsplit :
        errorMass 1 s E + errorMass 1 s Eᶜ = 1 := by
      unfold errorMass
      rw [integral_add_compl (region_measurable 1 target s c) (mixture_integrable 1 s),
        mixture_integral (by norm_num)]
    change errorMass 1 s E < 1
    linarith
  · rw [hid]
    exact nonpolyhedral
  · intro D hD herr
    have hc : 0 < c := by dsimp [c]; positivity
    have h := NP_inequality (m := 1) (v := 1) (by norm_num) target s hc hD
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (((1 + 1 : ℕ) : ℝ) / c) by positivity) (sub_nonpos.mpr herr)
    linarith

end OMA.P_mo_119318

open OMA.S_mo_119318 OMA.P_mo_119318

theorem OMA.solution : type_of% @OMA.S_mo_119318.main := by
  exact ⟨fun _ _ _ target s hv hsep _ he he' => all_budgets hv target s (hsep 0) he he',
    planar_example⟩
