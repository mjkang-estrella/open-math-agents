import OMAStatements.S_mo_376033

open Set OMA.S_mo_376033 in
theorem OMA.solution : type_of% @OMA.S_mo_376033.main := by
  intro f hf h1
  refine ⟨⟨convex_Ioi _, ?_⟩, by simp [perspectiveDual, h1], ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    let z := a * x + b * y
    have hz : 0 < z := by
      dsimp [z]
      rcases ha.eq_or_lt with ha' | ha'
      · have hb' : 0 < b := by linarith
        rw [← ha', zero_mul, zero_add]
        exact mul_pos hb' hy'
      · linarith only [mul_pos ha' hx', mul_nonneg hb hy'.le]
    let A := a * x / z
    let B := b * y / z
    have hA : 0 ≤ A := div_nonneg (mul_nonneg ha hx'.le) hz.le
    have hB : 0 ≤ B := div_nonneg (mul_nonneg hb hy'.le) hz.le
    have hAB : A + B = 1 := by dsimp [A, B]; rw [← add_div, div_self hz.ne']
    have harg : A * x⁻¹ + B * y⁻¹ = z⁻¹ := by
      calc
        A * x⁻¹ + B * y⁻¹ = a / z + b / z := by
          dsimp [A, B]
          field_simp [hx'.ne', hy'.ne', hz.ne'] <;> ring
        _ = z⁻¹ := by rw [← add_div, hab, one_div]
    have hc := hf.2 (show x⁻¹ ∈ Ioi 0 from inv_pos.mpr hx')
      (show y⁻¹ ∈ Ioi 0 from inv_pos.mpr hy') hA hB hAB
    simp only [smul_eq_mul, harg] at hc
    change z * f z⁻¹ ≤ a * (x * f x⁻¹) + b * (y * f y⁻¹)
    calc
      _ ≤ z * (A * f x⁻¹ + B * f y⁻¹) := mul_le_mul_of_nonneg_left hc hz.le
      _ = _ := by dsimp [A, B]; field_simp <;> ring
  · intro t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    simp [perspectiveDual, ← mul_assoc, ht']
  · intro u v
    change (∀ x : ℝ, 0 < x → u * x - x * f x⁻¹ ≤ v) ↔
      (∀ x : ℝ, 0 < x → -v * x - f x ≤ -u)
    constructor
    · intro h x hx
      have hh := mul_le_mul_of_nonneg_right (h x⁻¹ (inv_pos.2 hx)) hx.le
      rw [inv_inv, sub_mul, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one,
        mul_right_comm x⁻¹, inv_mul_cancel₀ hx.ne', one_mul] at hh
      linarith
    · intro h x hx
      have hh := mul_le_mul_of_nonneg_right (h x⁻¹ (inv_pos.2 hx)) hx.le
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one] at hh
      linarith
