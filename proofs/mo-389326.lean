import OMAStatements.S_mo_389326

/-! ## The convex domains and the additive distortion of the shear -/

namespace OMA.S_mo_389326

open Set Metric

private noncomputable def shear (t : ℝ) (z : ℂ) : ℂ :=
  z + ((t * Real.sqrt z.re : ℝ) : ℂ) * Complex.I

@[simp] private theorem shear_re (t : ℝ) (z : ℂ) : (shear t z).re = z.re := by
  simp [shear, Complex.mul_re]

@[simp] private theorem shear_im (t : ℝ) (z : ℂ) :
    (shear t z).im = z.im + t * Real.sqrt z.re := by
  simp [shear, Complex.mul_im]

private theorem continuous_shear (t : ℝ) : Continuous (shear t) := by
  unfold shear
  fun_prop

private theorem mem_shear {t : ℝ} {z : ℂ} (hz : z ∈ domain 0) : shear t z ∈ domain t := by
  rcases hz with ⟨h₀, h₁, h₂⟩
  change (0 - 1) * Real.sqrt z.re ≤ z.im at h₁
  change z.im ≤ (0 + 1) * Real.sqrt z.re at h₂
  refine ⟨by simpa, ?_, ?_⟩
  all_goals simp only [shear_re, shear_im] <;> linarith

private theorem mem_unshear {t : ℝ} {z : ℂ} (hz : z ∈ domain t) : shear (-t) z ∈ domain 0 := by
  rcases hz with ⟨h₀, h₁, h₂⟩
  change (t - 1) * Real.sqrt z.re ≤ z.im at h₁
  change z.im ≤ (t + 1) * Real.sqrt z.re at h₂
  refine ⟨by simpa, ?_, ?_⟩
  all_goals simp only [shear_re, shear_im] <;> linarith

private noncomputable def shearHomeomorph (t : ℝ) : (domain 0 : Type) ≃ₜ (domain t : Type) where
  toFun z := ⟨shear t z.val, mem_shear z.property⟩
  invFun z := ⟨shear (-t) z.val, mem_unshear z.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  continuous_toFun := ((continuous_shear t).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_shear (-t)).comp continuous_subtype_val).subtype_mk _

private theorem closed_domain (t : ℝ) : IsClosed (domain t) := by
  change IsClosed ({z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | (t - 1) * Real.sqrt z.re ≤ z.im} ∩
    {z : ℂ | z.im ≤ (t + 1) * Real.sqrt z.re}))
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le (by fun_prop) Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im (by fun_prop)))

private theorem domain_convex {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : Convex ℝ (domain t) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₁, hx₂⟩ := hx
  obtain ⟨hy₀, hy₁, hy₂⟩ := hy
  change (t - 1) * Real.sqrt x.re ≤ x.im at hx₁
  change x.im ≤ (t + 1) * Real.sqrt x.re at hx₂
  change (t - 1) * Real.sqrt y.re ≤ y.im at hy₁
  change y.im ≤ (t + 1) * Real.sqrt y.re at hy₂
  have hc := Real.strictConcaveOn_sqrt.concaveOn.2 hx₀ hy₀ ha hb hab
  change a * Real.sqrt x.re + b * Real.sqrt y.re ≤ Real.sqrt (a * x.re + b * y.re) at hc
  have hl := mul_le_mul_of_nonpos_left hc (show t - 1 ≤ 0 by linarith)
  have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ t + 1 by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  · exact add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀)
  · linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb]
  · linarith [mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb]

private theorem axis_convex : Convex ℝ axis := by
  intro x hx y hy a b ha hb _
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  exact ⟨by
    simpa [Complex.real_smul, Complex.mul_re] using
      add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀),
    by simp [Complex.real_smul, Complex.mul_im, hx₁, hy₁]⟩

private theorem axis_subset : axis ⊆ domain 0 := by
  intro z hz
  obtain ⟨hz₀, hz₁⟩ := hz
  exact ⟨hz₀, by simp [hz₁, Real.sqrt_nonneg], by simp [hz₁, Real.sqrt_nonneg]⟩

private theorem re_bound (x y : ℂ) : |x.re - y.re| ≤ dist x y := by
  simpa only [Complex.sub_re, dist_eq_norm] using Complex.abs_re_le_norm (x - y)

private theorem im_bound (x y : ℂ) : |x.im - y.im| ≤ dist x y := by
  simpa only [Complex.sub_im, dist_eq_norm] using Complex.abs_im_le_norm (x - y)

private theorem shear_distortion {t : ℝ} (ht : 0 ≤ t) (x y : (domain 0 : Type)) :
    |dist (shearHomeomorph t x) (shearHomeomorph t y) - dist x y| ≤ t * (2 + t) := by
  let z := x.val
  let w := y.val
  let u := Real.sqrt z.re
  let v := Real.sqrt w.re
  let D := dist (shear t z) (shear t w)
  let E := dist z w
  change |D - E| ≤ t * (2 + t)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have uz : u ^ 2 = z.re := Real.sq_sqrt x.property.1
  have vw : v ^ 2 = w.re := Real.sq_sqrt y.property.1
  have hd : 0 ≤ D := dist_nonneg
  have he : 0 ≤ E := dist_nonneg
  have h₁ : |z.im - w.im| ≤ u + v := by
    have hz₁ : -u ≤ z.im := by simpa [z,u] using x.property.2.1
    have hz₂ : z.im ≤ u := by simpa [z,u] using x.property.2.2
    have hw₁ : -v ≤ w.im := by simpa [w,v] using y.property.2.1
    have hw₂ : w.im ≤ v := by simpa [w,v] using y.property.2.2
    rw [abs_le]
    constructor <;> linarith
  have h₂ : |u - v| ≤ u + v := by rw [abs_le]; constructor <;> linarith
  have hterm : |2 * t * (z.im - w.im) + t ^ 2 * (u - v)| ≤ t * (2 + t) * (u + v) := by
    calc
      _ ≤ |2 * t * (z.im - w.im)| + |t ^ 2 * (u - v)| := abs_add_le ..
      _ = (2 * t) * |z.im - w.im| + t ^ 2 * |u - v| := by
        rw [abs_mul, abs_mul (t ^ 2), abs_of_nonneg (by positivity : 0 ≤ 2*t),
          abs_of_nonneg (sq_nonneg t)]
      _ ≤ (2 * t) * (u + v) + t ^ 2 * (u + v) := by gcongr
      _ = _ := by ring
  have hsq :
      (D - E) * (D + E) = (u - v) * (2 * t * (z.im - w.im) + t ^ 2 * (u - v)) := by
    calc
      _ = D ^ 2 - E ^ 2 := by ring
      _ = _ := by simp only [D, E, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, shear_re, shear_im, u, v]; ring
  have hprod : |u - v| * (u + v) = |z.re - w.re| := by
    rw [← abs_of_nonneg (add_nonneg hu hv), ← abs_mul]
    congr 1
    linarith [show (u-v)*(u+v)=u^2-v^2 by ring]
  by_cases hzero : D + E = 0
  · have hzD : D = 0 := by linarith
    have hzE : E = 0 := by linarith
    rw [hzD, hzE, sub_self, abs_zero]
    positivity
  · apply le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (add_nonneg hd he) (Ne.symm hzero))
    calc
      |D - E| * (D + E) = |(D - E) * (D + E)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg hd he)]
      _ ≤ |u - v| * (t * (2 + t) * (u + v)) := by
        rw [hsq, abs_mul]
        exact mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
      _ = t * (2 + t) * |z.re - w.re| := by rw [← hprod]; ring
      _ ≤ t * (2 + t) * (D + E) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (re_bound z w).trans (by linarith)

end OMA.S_mo_389326

/-! ## Infinite Hausdorff distance from any convex set -/

namespace OMA.S_mo_389326

open Set Metric

private def arcPoint (t s : ℝ) : ℂ := ⟨s ^ 2, t * s⟩

private def arc (t : ℝ) : Set ℂ := {z | ∃ s : ℝ, 0 ≤ s ∧ z = arcPoint t s}

private theorem shear_axis_eq (t : ℝ) :
    ((fun x : (domain 0 : Type) => (shearHomeomorph t x).val) '' (Subtype.val ⁻¹' axis)) =
      arc t := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hin⟩, rfl⟩
    change x.val.im = 0 at hin
    refine ⟨Real.sqrt x.val.re, Real.sqrt_nonneg _, ?_⟩
    change shear t x.val = arcPoint t _
    apply Complex.ext
    · simp only [shear_re, arcPoint, Real.sq_sqrt x.property.1]
    · simp [arcPoint, hin]
  · rintro ⟨s, hs, rfl⟩
    let x : ℂ := ⟨s ^ 2, 0⟩
    have hx : x ∈ axis := ⟨sq_nonneg s, rfl⟩
    refine ⟨⟨x, axis_subset hx⟩, hx, ?_⟩
    change shear t x = arcPoint t s
    apply Complex.ext
    · simp [x, arcPoint]
    · simp [x, arcPoint, Real.sqrt_sq hs]

private theorem arc_far {t : ℝ} (ht : 0 < t) {C : Set ℂ} (hC : Convex ℝ C) :
    hausdorffEDist (arc t) C = ⊤ := by
  by_contra h
  let B := hausdorffDist (arc t) C + 1
  have hB : hausdorffDist (arc t) C < B := by dsimp [B]; linarith
  have hB₀ : 0 < B := hausdorffDist_nonneg.trans_lt hB
  let s := 8 * B / t + 8 * B + 2
  have hs₁ : 8 * B + 2 ≤ s := by
    dsimp [s]
    linarith [div_nonneg (by positivity : 0 ≤ 8 * B) ht.le]
  have hs : 0 ≤ s := by linarith
  have hst : 8 * B < t * s := by
    have hcancel : t * (8 * B / t) = 8 * B := by field_simp
    dsimp [s]
    calc
      8 * B = t * (8 * B / t) := hcancel.symm
      _ < t * (8 * B / t + 8 * B + 2) := by
        apply mul_lt_mul_of_pos_left _ ht
        linarith
  have hsq : 2 * B < (7 / 16 : ℝ) * s ^ 2 := by
    nlinarith [mul_nonneg hs (show 0 ≤ s - 1 by linarith)]
  let p := arcPoint t 0
  let q := arcPoint t (2 * s)
  have hp : p ∈ arc t := ⟨0, le_rfl, rfl⟩
  have hq : q ∈ arc t := ⟨2 * s, by positivity, rfl⟩
  obtain ⟨p', hp', hpd⟩ := exists_dist_lt_of_hausdorffDist_lt hp hB h
  obtain ⟨q', hq', hqd⟩ := exists_dist_lt_of_hausdorffDist_lt hq hB h
  let m := (1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • q'
  have hm : m ∈ C := hC hp' hq' (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, ⟨r, hr, rfl⟩, zd⟩ := exists_dist_lt_of_hausdorffDist_lt' hm hB h
  have hpre := abs_lt.mp ((re_bound p p').trans_lt hpd)
  have hpim := abs_lt.mp ((im_bound p p').trans_lt hpd)
  have hqre := abs_lt.mp ((re_bound q q').trans_lt hqd)
  have hqim := abs_lt.mp ((im_bound q q').trans_lt hqd)
  have hzre := abs_lt.mp ((re_bound (arcPoint t r) m).trans_lt zd)
  have hzim := abs_lt.mp ((im_bound (arcPoint t r) m).trans_lt zd)
  simp only [p, q, arcPoint, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hpre hpim hqre hqim
  simp only [m, arcPoint, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hzre hzim
  have hrgt : 5 / 4 * s < r := by
    by_contra! hle
    have hle₂ := pow_le_pow_left₀ hr hle 2
    nlinarith [hpre.2, hqre.2, hzre.1, hle₂]
  have him := mul_lt_mul_of_pos_left hrgt ht
  nlinarith [hpim.1, hqim.1, hzim.2]

end OMA.S_mo_389326

open OMA.S_mo_389326

theorem OMA.solution : type_of% @OMA.S_mo_389326.main := by
  refine ⟨closed_domain 0, domain_convex (by norm_num) (by norm_num), axis_convex, axis_subset, ?_⟩
  intro a ha
  let t := min (a / 4) (1 / 2 : ℝ)
  have ht₀ : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t ≤ 1 / 2 := min_le_right _ _
  have ht₂ : 4 * t ≤ a := by have hh : t ≤ a / 4 := min_le_left _ _; linarith
  refine ⟨domain t, closed_domain t, domain_convex ht₀.le (by linarith), shearHomeomorph t, ?_, ?_⟩
  · intro x y
    refine (shear_distortion ht₀.le x y).trans ?_
    calc
      _ ≤ 4 * t := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (show 2 + t ≤ 4 by linarith) ht₀.le
      _ ≤ a := ht₂
  · intro C _ hC
    rw [shear_axis_eq]
    exact arc_far ht₀ hC
