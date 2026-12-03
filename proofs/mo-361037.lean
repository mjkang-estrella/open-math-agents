import OMAStatements.S_mo_361037

open MeasureTheory Set

namespace OMA.X_mo_361037

theorem weightChange (f w v r : ℝ → ℝ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, r x * w x = v x)
    (hc : (∫ x in Ioo (0 : ℝ) 1, f x * w x) ≠ 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (f s*v s)/(∫ x in Ioo (0 : ℝ) 1, f x*v x) =
    ((f s*w s)/(∫ x in Ioo (0 : ℝ) 1, f x*w x)*r s) /
    (∫ x in Ioo (0 : ℝ) 1, (f x*w x)/(∫ x in Ioo (0 : ℝ) 1, f x*w x)*r x) := by
  let c := ∫ x in Ioo (0 : ℝ) 1, f x*w x
  have hpt (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (f x*w x)/c*r x = f x*v x/c := by
    rw [← h x hx]
    ring
  have hi : (∫ x in Ioo (0 : ℝ) 1, (f x*w x)/c*r x) =
      (∫ x in Ioo (0 : ℝ) 1, f x*v x)/c := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hpt x hx
  change _ = ((f s*w s)/c*r s)/(∫ x in Ioo (0 : ℝ) 1, (f x*w x)/c*r x)
  rw [hpt s hs, hi, div_div_div_cancel_right₀ hc]

end OMA.X_mo_361037

open OMA.X_mo_361037

theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  intro f
  dsimp only
  constructor
  · intro lam k _ hc s hs
    apply weightChange _ _ _ _ _ hc hs
    intro x hx
    simp only [pow_one]
    field_simp [hx.1.ne']
  · intro n k _ _ hc s hs
    apply weightChange _ _ _ _ _ hc hs
    intro x hx
    simp only [pow_one]
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
