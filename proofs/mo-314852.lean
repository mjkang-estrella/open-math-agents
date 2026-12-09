import OMAStatements.S_mo_314852

namespace OMA.S_mo_314852

open Set MeasureTheory Filter
open scoped Topology

private lemma diff_first {f : ℝ → ℝ} (hf : Dirichlet f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (deriv f x) x :=
  ((hf.2.1.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt

private lemma diff_second {f : ℝ → ℝ} (hf : Dirichlet f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (((hf.2.1.contDiffAt (isOpen_Ioo.mem_nhds hx)).derivWithin
    (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt

private lemma weight_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < weight x :=
  mul_pos hx.1 (sub_pos.mpr hx.2)

private lemma sqrt_second {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv Real.sqrt) (-1 / (4 * x * Real.sqrt x)) x := by
  have h1 := Real.hasDerivAt_sqrt hx.ne'
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have h := (hasDerivAt_const x (1 : ℝ)).div (h1.const_mul 2) (mul_ne_zero (by norm_num) hs)
  have hd : (0 * (2 * Real.sqrt x) - 1 * (2 * (1 / (2 * Real.sqrt x)))) /
      (2 * Real.sqrt x)^2 = -1 / (4*x*Real.sqrt x) := by
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (Real.hasDerivAt_sqrt (show y ≠ 0 from ne_of_gt hy)).deriv

private lemma sqrt_bound {f : ℝ → ℝ} (hf : Dirichlet f)
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) {a b : ℝ} (ha : 0 ≤ a)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv f) x = (a - b/weight x) * f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioo (0 : ℝ) (1/2), f x ≤ C * Real.sqrt x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hf.1).bddAbove
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ max M 1 := fun x hx => (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  let B := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  let C := 8* |b| *B + 2*B + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  let g := fun x => f x - C * Real.sqrt x
  have hgc : ContinuousOn g (Icc 0 (1/2 : ℝ)) :=
    (hf.1.mono (Icc_subset_Icc le_rfl (by norm_num))).sub (continuous_const.mul Real.continuous_sqrt).continuousOn
  have hg (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
      HasDerivAt g (deriv f x - C * deriv Real.sqrt x) x :=
    (diff_first hf ⟨hx.1, hx.2.trans (by norm_num)⟩).sub
      ((Real.hasDerivAt_sqrt hx.1.ne').differentiableAt.hasDerivAt.const_mul C)
  have hgd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
      HasDerivAt (deriv g) (deriv (deriv f) x - C * (-1 / (4*x*Real.sqrt x))) x := by
    apply ((diff_second hf ⟨hx.1, hx.2.trans (by norm_num)⟩).sub ((sqrt_second hx.1).const_mul C)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hg y hy).deriv
  have hconv : ConvexOn ℝ (Icc 0 (1/2 : ℝ)) g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hgc
    · rw [interior_Icc]
      exact fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have hx0 := hx.1
      have hx1 : x < 1 := hx.2.trans (by norm_num)
      have hw := weight_pos ⟨hx0,hx1⟩
      have hw' : x ≤ 2*weight x := by
        unfold weight
        nlinarith [mul_nonneg hx0.le (show 0 ≤ 1-2*x by linarith [hx.2])]
      have hfx := hpos x ⟨hx0,hx1⟩
      have hfB : f x ≤ B := hbound x ⟨hx0.le,hx1.le⟩
      have habsB : 0 ≤ |b| * B := mul_nonneg (abs_nonneg _) (by linarith)
      have h1 : b / weight x * f x ≤ |b| * B / weight x := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self b) hfx.le).trans
          (mul_le_mul_of_nonneg_left hfB (abs_nonneg _))) hw.le
      have h2 : |b| * B / weight x ≤ 2* |b| *B/x := by
        apply (div_le_div_iff₀ hw hx0).2
        nlinarith [mul_le_mul_of_nonneg_left hw' habsB]
      have h3 : 2* |b| *B/x ≤ C/(4*x) := by
        apply (div_le_div_iff₀ hx0 (by positivity)).2
        dsimp [C]
        nlinarith [mul_nonneg hx0.le (by linarith : 0 ≤ 2*B+1)]
      have hs := Real.sqrt_pos.2 hx0
      have hs1 : Real.sqrt x ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hx1.le
      have h4 : C/(4*x) ≤ C/(4*x*Real.sqrt x) :=
        div_le_div_of_nonneg_left hC.le (by positivity)
          (by nlinarith [mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 4*x by positivity)])
      change 0 ≤ deriv (deriv g) x
      rw [(hgd x hx).deriv, hode x ⟨hx0,hx1⟩]
      calc
        0 ≤ a*f x + (C/(4*x*Real.sqrt x) - b/weight x*f x) := by
          exact add_nonneg (mul_nonneg ha hfx.le) (sub_nonneg.mpr (h1.trans (h2.trans (h3.trans h4))))
        _ = _ := by ring
  have h0 : g 0 = 0 := by simp [g, hf.2.2.1]
  have hh : g (1/2) ≤ 0 := by
    have hsr : (1/2 : ℝ) ≤ Real.sqrt (1/2) := by
      have hs := Real.sqrt_nonneg (1/2 : ℝ)
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ))]
    have hcB : B ≤ C*(1/2) := by dsimp [C]; nlinarith [mul_nonneg (abs_nonneg b) (show 0 ≤ B by linarith)]
    have hb := hbound (1/2) (by norm_num)
    exact sub_nonpos.mpr (hb.trans (hcB.trans (mul_le_mul_of_nonneg_left hsr hC.le)))
  intro x hx
  have ht₀ : (0 : ℝ) ∈ Icc 0 (1/2) := by norm_num
  have ht₁ : (1/2 : ℝ) ∈ Icc 0 (1/2) := by norm_num
  have h := hconv.2 ht₀ ht₁ (show (0 : ℝ) ≤ 1-2*x by linarith [hx.2])
    (show (0 : ℝ) ≤ 2*x by linarith [hx.1]) (by ring)
  have he : (1-2*x) • (0 : ℝ) + (2*x) • (1/2 : ℝ) = x := by rw [smul_eq_mul, smul_eq_mul]; ring
  rw [he,h0,smul_zero,zero_add,smul_eq_mul] at h
  exact sub_nonpos.mp (h.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) hh))

private noncomputable def wronskian (f g : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x * g x - f x * deriv g x

private lemma wronskian_constant {f g : ℝ → ℝ} (hf : Dirichlet f) (hg : Dirichlet g)
    {a b : ℝ} (hodef : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv f) x = (a-b/weight x)*f x)
    (hodeg : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv g) x = (a-b/weight x)*g x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, wronskian f g x = wronskian f g (1/2) := by
  have h (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (wronskian f g) 0 x := by
    have h₁ := (diff_second hf hx).mul (diff_first hg hx)
    have h₂ := (diff_first hf hx).mul (diff_second hg hx)
    have he : (deriv (deriv f) x * g x + deriv f x * deriv g x) -
        (deriv f x * deriv g x + f x * deriv (deriv g) x) = 0 := by
      rw [hodef x hx, hodeg x hx]; ring
    have hh := h₁.sub h₂
    rw [he] at hh
    exact hh
  exact fun x hx => isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).deriv)
    hx (by norm_num)

private lemma no_positive_wronskian {f g : ℝ → ℝ} (hf : Dirichlet f) (hg : Dirichlet g)
    (hposf : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) (hposg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hW : ∀ x ∈ Ioo (0 : ℝ) 1, wronskian f g x = D)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) (1/2), g x ≤ C * Real.sqrt x) : False := by
  let R := fun x => f x / g x
  let m := D/C^2
  have hm : 0 < m := div_pos hD (pow_pos hC _)
  let L := fun x => R x - m * Real.log x
  have hL (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
      HasDerivAt L (D / (g x)^2 - m/x) x := by
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    have h := ((diff_first hf hx').div (diff_first hg hx') (hposg _ hx').ne').sub
      ((Real.hasDerivAt_log hx.1.ne').const_mul m)
    have hnum : deriv f x * g x - f x * deriv g x = D := hW x hx'
    rw [hnum] at h
    change HasDerivAt L (D / (g x)^2 - m/x) x at h
    exact h
  have hmono : MonotoneOn L (Ioo (0 : ℝ) (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun x hx => (hL x hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx => (hL x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro x hx
      rw [(hL x hx).deriv, sub_nonneg]
      have hp : 0 < g x := hposg x ⟨hx.1,hx.2.trans (by norm_num)⟩
      have hle : (g x)^2 ≤ C^2*x := by
        calc
          (g x)^2 ≤ (C*Real.sqrt x)^2 := pow_le_pow_left₀ hp.le (hbound x hx) 2
          _ = C^2*x := by rw [mul_pow, Real.sq_sqrt hx.1.le]
      dsimp [m]
      rw [div_div]
      exact div_le_div_of_nonneg_left hD.le (pow_pos hp 2) hle
  let x₀ : ℝ := 1/4
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) (1/2) := by norm_num [x₀]
  have hR₀ : 0 < R x₀ := div_pos (hposf _ ⟨hx₀.1,hx₀.2.trans (by norm_num)⟩)
    (hposg _ ⟨hx₀.1,hx₀.2.trans (by norm_num)⟩)
  let y := Real.exp (Real.log x₀ - R x₀/m - 1)
  have hy0 : 0 < y := Real.exp_pos _
  have hyx : y < x₀ := by
    have h : Real.exp (Real.log x₀ - R x₀/m - 1) < Real.exp (Real.log x₀) := by
      apply Real.exp_lt_exp.mpr
      linarith [div_pos hR₀ hm]
    rwa [Real.exp_log hx₀.1] at h
  have hy : y ∈ Ioo (0 : ℝ) (1/2) := ⟨hy0,hyx.trans hx₀.2⟩
  have h := hmono hy hx₀ hyx.le
  have hR : 0 < R y := div_pos (hposf _ ⟨hy.1, hy.2.trans (by norm_num)⟩)
    (hposg _ ⟨hy.1, hy.2.trans (by norm_num)⟩)
  have hlog : Real.log y = Real.log x₀ - R x₀ / m - 1 := Real.log_exp _
  change R y - m * Real.log y ≤ R x₀ - m * Real.log x₀ at h
  rw [hlog] at h
  have hm' : m * (R x₀ / m) = R x₀ := by field_simp
  nlinarith

private lemma same_ratio {f g : ℝ → ℝ} (hf : Dirichlet f) (hg : Dirichlet g)
    (hposf : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) (hposg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x)
    {a b : ℝ} (ha : 0 ≤ a)
    (hodef : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv f) x = (a-b/weight x)*f x)
    (hodeg : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv g) x = (a-b/weight x)*g x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, f x/g x = f (1/2)/g (1/2) := by
  let D := wronskian f g (1/2)
  have hW := wronskian_constant hf hg hodef hodeg
  have hD : D = 0 := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨C,hC,hB⟩ := sqrt_bound hf hposf ha hodef
      apply no_positive_wronskian hg hf hposg hposf (neg_pos.mpr hneg) hC _ hB
      intro x hx
      rw [show wronskian g f x = -wronskian f g x by unfold wronskian; ring, hW x hx]
    · obtain ⟨C,hC,hB⟩ := sqrt_bound hg hposg ha hodeg
      exact no_positive_wronskian hf hg hposf hposg hpos hC hW hB
  have h (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun y => f y/g y) 0 x := by
    have hh := (diff_first hf hx).div (diff_first hg hx) (hposg x hx).ne'
    have he : deriv f x * g x - f x * deriv g x = 0 := (hW x hx).trans hD
    rwa [he, zero_div] at hh
  exact fun x hx => isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).deriv)
    hx (by norm_num)

private lemma reflection_preserves_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1-x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma reflection_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  rw [zero_sub] at h
  exact h

private lemma reflection_second {f : ℝ → ℝ} (hf : Dirichlet f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (fun y => f (1-y))) x = deriv (deriv f) (1-x) := by
  have hg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      deriv (fun z => f (1-z)) y = - deriv f (1-y) := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (((diff_first hf (reflection_preserves_Ioo hy)).comp y (reflection_deriv y)).deriv)
  have h := ((diff_second hf (reflection_preserves_Ioo hx)).comp x (reflection_deriv x)).neg
  have hh : HasDerivAt (deriv (fun z => f (1-z))) (deriv (deriv f) (1-x)) x := by
    have h' := h.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hg y hy)
    simpa only [mul_neg, mul_one, neg_neg] using h'
  exact hh.deriv

private lemma reflection_weight (x : ℝ) : weight (1-x) = weight x := by unfold weight; ring

private lemma symmetric_solution {f : ℝ → ℝ} (hf : Dirichlet f)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) {a b : ℝ} (ha : 0 ≤ a)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv f) x = (a-b/weight x)*f x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, f (1-x) = f x := by
  let g := fun x => f (1-x)
  have hc : ContDiff ℝ 2 (fun x : ℝ => 1-x) := by fun_prop
  have hg : Dirichlet g := by
    refine ⟨hf.1.comp hc.continuous.continuousOn ?_, hf.2.1.comp hc.contDiffOn ?_,?_,?_⟩
    · intro x hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · exact fun x hx => reflection_preserves_Ioo hx
    · simpa [g] using hf.2.2.2
    · simpa [g] using hf.2.2.1
  have hpg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x := fun x hx => hp _ (reflection_preserves_Ioo hx)
  have hodeg : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv g) x = (a-b/weight x)*g x := by
    intro x hx
    rw [reflection_second hf hx, hode _ (reflection_preserves_Ioo hx), reflection_weight]
  intro x hx
  have hr := same_ratio hg hf hpg hp ha hodeg hode x hx
  have he : g (1/2) = f (1/2) := congrArg f (by norm_num)
  rw [he, div_self (hp _ (by norm_num)).ne'] at hr
  exact (div_eq_one_iff_eq (hp x hx).ne').1 hr

private noncomputable def gauged (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (c*x) * f x

private lemma gauged_Dirichlet (c : ℝ) {f : ℝ → ℝ} (hf : Dirichlet f) : Dirichlet (gauged c f) := by
  have he : ContDiff ℝ 2 (fun x : ℝ => Real.exp (c*x)) := by fun_prop
  exact ⟨he.continuous.continuousOn.mul hf.1, he.contDiffOn.mul hf.2.1,
    by simp [gauged, hf.2.2.1], by simp [gauged, hf.2.2.2]⟩

private lemma gauged_deriv (c : ℝ) {f : ℝ → ℝ} (hf : Dirichlet f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (gauged c f) (Real.exp (c*x) * (deriv f x + c*f x)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (c*y)) (Real.exp (c*x)*c) x := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul c).exp
  have h := he.mul (diff_first hf hx)
  rw [show Real.exp (c*x)*c*f x + Real.exp (c*x)*deriv f x =
      Real.exp (c*x) * (deriv f x + c*f x) by ring] at h
  exact h

private lemma gauged_second (c : ℝ) {f : ℝ → ℝ} (hf : Dirichlet f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (gauged c f)) x = Real.exp (c*x) * (c^2*f x + (deriv (deriv f) x + 2*c*deriv f x)) := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (c*y)) (Real.exp (c*x)*c) x := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul c).exp
  have h := he.mul ((diff_second hf hx).add ((diff_first hf hx).const_mul c))
  have hh : HasDerivAt (deriv (gauged c f))
      (Real.exp (c*x) * (c^2*f x + (deriv (deriv f) x + 2*c*deriv f x))) x := by
    have h' := h.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (gauged_deriv c hf hy).deriv)
    have herr : Real.exp (c*x)*c * (deriv f x + c*f x) +
        Real.exp (c*x) * (deriv (deriv f) x + c*deriv f x) =
          Real.exp (c*x) * (c^2*f x + (deriv (deriv f) x + 2*c*deriv f x)) := by ring
    simp only [Pi.add_apply] at h'
    rwa [herr] at h'
  exact hh.deriv

private lemma gauged_symmetric (c : ℝ) {f : ℝ → ℝ} (hf : Dirichlet f)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) {b : ℝ}
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv f) x + 2*c*deriv f x = -(b/weight x)*f x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, gauged c f (1-x) = gauged c f x := by
  apply symmetric_solution (gauged_Dirichlet c hf) (fun x hx => mul_pos (Real.exp_pos _) (hp x hx))
    (a := c^2) (b := b) (sq_nonneg c)
  intro x hx
  rw [gauged_second c hf hx, hode x hx, gauged]
  ring

private lemma density_symmetric {κ lam : ℝ} {u v : ℝ → ℝ} (hκ : 0 < κ)
    (h : eigenpair κ lam u v) : ∀ x ∈ Ioo (0 : ℝ) 1, u (1-x) * v (1-x) = u x * v x := by
  let f := fun x => weight x*u x
  obtain ⟨hf,hv,hpos,hode,_,_,_,_⟩ := h
  let c := 1/(2*κ)
  have hfp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x := fun x hx => mul_pos (weight_pos hx) (hpos x hx).1
  have hfode : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (deriv f) x + 2*c*deriv f x = -((lam/κ)/weight x)*f x := by
    intro x hx
    have hE := (hode x hx).1
    change -κ * deriv (deriv f) x - deriv f x = lam * u x at hE
    have hw := (weight_pos hx).ne'
    dsimp [c]
    rw [show f x = weight x*u x from rfl]
    field_simp
    linear_combination -hE
  have hvode : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (deriv v) x + 2*(-c)*deriv v x = -((lam/κ)/weight x)*v x := by
    intro x hx
    have hE := (hode x hx).2
    have hw := (weight_pos hx).ne'
    dsimp [c]
    field_simp
    linear_combination -hE
  intro x hx
  have hprod (y : ℝ) : gauged c f y * gauged (-c) v y = weight y * (u y * v y) := by
    unfold gauged
    have hExp : Real.exp (c*y) * Real.exp ((-c)*y) = 1 := by
      rw [← Real.exp_add, show c*y+(-c)*y=0 by ring, Real.exp_zero]
    rw [mul_mul_mul_comm, hExp, one_mul]
    exact mul_assoc _ _ _
  have h := congrArg₂ (· * ·) (gauged_symmetric c hf hfp hfode x hx)
    (gauged_symmetric (-c) hv (fun y hy => (hpos y hy).2) hvode x hx)
  rw [hprod, hprod, reflection_weight] at h
  exact mul_left_cancel₀ (weight_pos hx).ne' h

private def leftInterval : Set ℝ := Ioo (1/8) (1/4)
private def rightInterval : Set ℝ := Icc (3/4) (7/8)
private def reflectedInterval : Set ℝ := Ioo (3/4) (7/8)

private lemma left_subset : leftInterval ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  change 1/8 < x ∧ x < 1/4 at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma right_subset : rightInterval ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  change 3/4 ≤ x ∧ x ≤ 7/8 at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma reflected_subset : reflectedInterval ⊆ rightInterval :=
  Ioo_subset_Icc_self

private lemma reflected_preimage : (fun x : ℝ => 1-x) ⁻¹' reflectedInterval = leftInterval := by
  ext x
  change (3/4 < 1-x ∧ 1-x < 7/8) ↔ (1/8 < x ∧ x < 1/4)
  constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma log_order {κ a b : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ a) (h : a ≤ b) :
    (if a = 0 then (⊥ : EReal) else ((κ*Real.log a : ℝ) : EReal)) ≤
      (if b = 0 then (⊥ : EReal) else ((κ*Real.log b : ℝ) : EReal)) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hap := lt_of_le_of_ne h0 (Ne.symm ha)
    rw [if_neg ha, if_neg (hap.trans_le h).ne']
    exact EReal.coe_le_coe (mul_le_mul_of_nonneg_left (Real.log_le_log hap h) hκ.le)

private lemma mass_order {κ lam : ℝ} {u v : ℝ → ℝ} (hκ : 0 < κ) (h : eigenpair κ lam u v) :
    logMass κ u v leftInterval ≤ logMass κ u v rightInterval := by
  let f := fun x => u x * v x
  have hfpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x := by
    intro x hx
    have hx' := h.2.2.1 x hx
    exact mul_nonneg hx'.1.le hx'.2.le
  have hi : IntegrableOn f (Ioo (0 : ℝ) 1) := h.2.2.2.2.2.1
  unfold logMass
  rw [inter_eq_left.mpr left_subset, inter_eq_left.mpr right_subset]
  apply log_order hκ
  · exact setIntegral_nonneg isOpen_Ioo.measurableSet (fun x hx => hfpos x (left_subset hx))
  have hm := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (isOpen_Ioo.measurableSet : MeasurableSet reflectedInterval)
  change MeasurePreserving (fun x : ℝ => 1 - x)
    (volume.restrict ((fun x : ℝ => 1 - x) ⁻¹' reflectedInterval))
    (volume.restrict reflectedInterval) at hm
  rw [reflected_preimage] at hm
  have hE : MeasurableEmbedding (fun x : ℝ => 1-x) :=
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
  have heq : (∫ x in leftInterval, f x) = ∫ x in reflectedInterval, f x := by
    rw [← hm.integral_comp hE f]
    apply setIntegral_congr_fun isOpen_Ioo.measurableSet
    intro x hx
    exact (density_symmetric hκ h x (left_subset hx)).symm
  rw [heq]
  exact setIntegral_mono_set (hi.mono_set right_subset)
    ((ae_restrict_iff' isClosed_Icc.measurableSet).2 (Filter.Eventually.of_forall
      (fun x hx => hfpos x (right_subset hx)))) (Filter.Eventually.of_forall reflected_subset)

private lemma rate_left : rateInf leftInterval ≤ ((1/5 : ℝ) : EReal) := by
  unfold rateInf
  let x : {x : ℝ // x ∈ leftInterval ∩ Ioo 0 1} :=
    ⟨1/5, by constructor <;> norm_num [leftInterval]⟩
  exact iInf_le (fun x : {x : ℝ // x ∈ leftInterval ∩ Ioo 0 1} => (x.val : EReal)) x

private lemma rate_right : ((3/4 : ℝ) : EReal) ≤ rateInf rightInterval := by
  apply le_iInf
  intro x
  exact EReal.coe_le_coe x.2.1.1

end OMA.S_mo_314852

open OMA.S_mo_314852 Set MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_314852.main := by
  intro lam u v hu hLDP
  have he : ∀ᶠ κ in 𝓝[>] (0 : ℝ), logMass κ (u κ) (v κ) leftInterval ≤
      logMass κ (u κ) (v κ) rightInterval := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with κ hκ
    exact mass_order hκ (hu κ hκ)
  have h := calc
    -((1/5 : ℝ) : EReal) ≤ -rateInf leftInterval := EReal.neg_le_neg_iff.2 rate_left
    _ ≤ Filter.liminf (fun κ => logMass κ (u κ) (v κ) leftInterval) (𝓝[>] (0 : ℝ)) :=
      hLDP.1 _ isOpen_Ioo
    _ ≤ Filter.limsup (fun κ => logMass κ (u κ) (v κ) rightInterval) (𝓝[>] (0 : ℝ)) :=
      Filter.liminf_le_limsup_of_frequently_le he.frequently
    _ ≤ -rateInf rightInterval := hLDP.2 _ isClosed_Icc
    _ ≤ -((3/4 : ℝ) : EReal) := EReal.neg_le_neg_iff.2 rate_right
  have hbad : (3/4 : ℝ) ≤ 1/5 := by exact_mod_cast (EReal.neg_le_neg_iff.1 h)
  norm_num at hbad
