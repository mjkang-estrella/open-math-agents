import OMAStatements.S_arxiv_2303_14563

open MeasureTheory OMA.S_arxiv_2303_14563 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14563.main := by
  intro N hN α T R l k hα hT hR hl Ψ σ f hf
  let D := ((N : ℝ) - 2) / α
  have hw (x : Boundary N) : harmonicWeight α x = D := by
    unfold harmonicWeight
    rw [mem_sphere_zero_iff_norm.mp x.property, Real.one_rpow]
    dsimp [D]
    field_simp [hα.ne']
    ring
  let g (x : Boundary N) := f x * cutoff R k Ψ x
  have hx (t : ℝ) : (∫ x, f x *
      ((1 - t / T) ^ l * (harmonicWeight α x * cutoff R k Ψ x)) ∂σ) =
      ((1 - t / T) ^ l * D) * ∫ x, g x ∂σ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp only [hw, g]; ring
  have htime : (∫ t in (0 : ℝ)..T, (1 - t / T) ^ l) = T / (l + 1) := by
    have ht := intervalIntegral.mul_integral_comp_add_mul
      (f := fun s : ℝ => s ^ l) (a := 0) (b := T) (c := -T⁻¹) (d := 1)
    have hn : -T⁻¹ * T = -1 := by rw [neg_mul, inv_mul_cancel₀ hT.ne']
    simp only [mul_zero, add_zero, hn, add_neg_cancel] at ht
    have h₀ : (0 : ℝ) ^ (l + 1) = 0 := Real.zero_rpow (by linarith)
    have hr : (∫ s in (1 : ℝ)..0, s ^ l) = -(1 / (l + 1)) := by
      rw [integral_rpow (Or.inl hl), Real.one_rpow, h₀, zero_sub, neg_div]
    rw [hr] at ht
    have ht' : -T⁻¹ * (∫ t in (0 : ℝ)..T, (1 - t / T) ^ l) = -(1 / (l + 1)) := by
      simpa only [sub_eq_add_neg, div_eq_mul_inv, neg_mul, mul_comm T⁻¹] using ht
    calc
      _ = (-T) * (-T⁻¹ * (∫ t in (0 : ℝ)..T, (1 - t / T) ^ l)) := by
        rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hT.ne', one_mul]
      _ = _ := by rw [ht']; ring
  simp_rw [hx]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, htime]
  change T / (l + 1) * (((N : ℝ) - 2) / α) * _ = _
  simp only [div_eq_mul_inv, mul_inv_rev, g]
  ring
