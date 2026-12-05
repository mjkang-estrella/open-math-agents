import OMAStatements.S_mo_438057

namespace OMA.X_mo_438057

open OMA.S_mo_438057 Set

private theorem inv_jensen {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) :
    1 / (a*u + b*v) ≤ a*(1/u) + b*(1/v) := by
  have hm : 0 < a*u + b*v := by
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : 0 < b := by linarith
      simpa [← h] using mul_pos hb' hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  have he : a*(1/u) + b*(1/v) = (a*v+b*u)/(u*v) := by field_simp <;> ring
  rw [he, div_le_div_iff₀ hm (mul_pos hu hv)]
  have hf : (a*v+b*u)*(a*u+b*v) = (a+b)^2*(u*v) + a*b*(u-v)^2 := by ring
  rw [hf, hab, one_pow, one_mul]
  simpa using (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v)))

private theorem profile_eq {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    profile c r = c/4*r - c^2/8 + (c^3/8)*(1/(c+2*r)) := by
  have h : c + 2*r ≠ 0 := by positivity
  unfold profile
  field_simp
  ring

private theorem profile_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ici 0) (profile c) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change profile c (a*x+b*y) ≤ a*profile c x+b*profile c y
  have hxy : 0 ≤ a*x+b*y := by positivity
  have hf : c+2*(a*x+b*y) = a*(c+2*x)+b*(c+2*y) := by
    linear_combination -c * hab
  have h := inv_jensen ha hb hab (show 0 < c+2*x by positivity) (show 0 < c+2*y by positivity)
  rw [← hf] at h
  have hg := mul_le_mul_of_nonneg_left h (show 0 ≤ c^3/8 by positivity)
  rw [profile_eq hc hxy, profile_eq hc hx, profile_eq hc hy]
  linear_combination hg + (c^2/8) * hab

private theorem profile_mono {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    profile c x ≤ profile c y := by
  have hy := hx.trans hxy
  unfold profile
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h : 0 ≤ 2*c*(y-x)*(c*(x+y)+2*x*y) := by
    have hd := sub_nonneg.2 hxy
    positivity
  nlinarith only [h]

theorem result : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hnorm hzero hV hT
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hnorm' : ‖A (a • x + b • y)‖ ≤ a*‖A x‖+b*‖A y‖ := by
      simpa only [map_add, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb] using norm_add_le (a • A x) (b • A y)
    exact (profile_mono hc (norm_nonneg _) hnorm').trans
      ((profile_convex hc).2 (show ‖A x‖ ∈ Ici 0 from norm_nonneg _)
        (show ‖A y‖ ∈ Ici 0 from norm_nonneg _) ha hb hab)
  · intro y
    let r := ‖A y‖
    let s := ‖y‖
    let θ := c / (c+r)
    have hr : 0 ≤ r := norm_nonneg _
    have hden : 0 < c+r := by positivity
    have hden' : 0 < c+2*r := by positivity
    have hθ : 0 < θ := div_pos hc hden
    have hθ₁ : θ ≤ 1 := (div_le_one hden).2 (by linarith)
    have hcv := hV.2 (mem_univ y) (mem_univ 0) hθ.le (sub_nonneg.2 hθ₁)
      (show θ + (1-θ) = 1 by ring)
    simp only [smul_zero, add_zero, hzero, smul_eq_mul, mul_zero] at hcv
    have hTaylor := hT (θ • y)
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.le] at hTaylor
    change (θ*r)^2/2 - (θ*s)^3/6 ≤ V (θ • y) at hTaylor
    have habs : s^3 ≤ r^3/c := (le_div_iff₀ hc).2 (by simpa [mul_comm] using hnorm y)
    have hscale := mul_le_mul_of_nonneg_left habs (pow_nonneg hθ.le 3)
    have hl : θ^2*r^2/2 - θ^3*(r^3/c)/6 ≤ θ*V y := by
      nlinarith only [hTaylor, hcv, hscale]
    have he : θ^2*r^2/2 - θ^3*(r^3/c)/6 - θ*profile c r =
        c^2*r^3*(2*c+r)/(6*(c+r)^3*(c+2*r)) := by
      dsimp only [θ, profile]
      field_simp
      ring
    have hdiff : 0 ≤ θ^2*r^2/2 - θ^3*(r^3/c)/6 - θ*profile c r := by
      rw [he]
      positivity
    exact le_of_mul_le_mul_left (by linarith only [hl, hdiff]) hθ

end OMA.X_mo_438057

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := OMA.X_mo_438057.result
