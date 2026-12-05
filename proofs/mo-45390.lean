import OMAStatements.S_mo_45390

open Filter Asymptotics Finset OMA.S_mo_45390

namespace OMA.X_mo_45390

private lemma slow_exp (c d : ℝ) (h : c < d) :
    (fun x : ℝ => Real.exp (c * x)) =o[atTop] (fun x => Real.exp (d * x)) := by
  rw [Real.isLittleO_exp_comp_exp_comp]
  simpa only [sub_mul, id_eq] using
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr h)).mpr
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)

private lemma delayed_bound (c : ℝ) (hc : 0 ≤ c) :
    delayed (fun x => Real.exp (c * x)) =O[atTop] (fun x => Real.exp (c * x)) := by
  apply isBigO_of_le
  intro x
  unfold delayed
  simp only [iteratedDeriv_exp_const_mul, mul_zero, Real.exp_zero, mul_one]
  have hm (k : ℕ) (hk : k ∈ range ⌈x⌉₊) : 0 ≤ x - (k : ℝ) :=
    sub_nonneg.mpr ((Nat.lt_ceil.mp (mem_range.mp hk)).le)
  rw [Real.norm_of_nonneg (sum_nonneg fun k hk => mul_nonneg (pow_nonneg hc _) (div_nonneg (pow_nonneg (hm k hk) _) (by positivity))), Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : 0 ≤ x
  · calc
      _ ≤ ∑ k ∈ range ⌈x⌉₊, (c * x) ^ k / (k.factorial : ℝ) := by
        apply sum_le_sum
        intro k hk
        rw [← mul_div_assoc, ← mul_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hc (hm k hk))
            (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hc) _)
          (by positivity)
      _ ≤ ∑' k : ℕ, (c * x) ^ k / (k.factorial : ℝ) :=
        (Real.summable_pow_div_factorial _).sum_le_tsum _ (fun k _ => by positivity)
      _ = _ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  · have hceil : ⌈x⌉₊ = 0 := Nat.eq_zero_of_not_pos (fun h => hx (Nat.ceil_pos.mp h).le)
    rw [hceil]
    simpa using (Real.exp_pos (c * x)).le

end OMA.X_mo_45390

open OMA.X_mo_45390

theorem OMA.solution : type_of% @OMA.S_mo_45390.main := by
  intro a b ha hb h c hc hcb
  let f (x : ℝ) := Real.exp x + Real.exp (c * x)
  change delayed f ~[atTop] (fun x => a * f (b * x))
  have hed : delayed f = delayed Real.exp + delayed (fun x => Real.exp (c * x)) := by
    funext x
    have hd (k : ℕ) : iteratedDeriv k f 0 =
        iteratedDeriv k Real.exp 0 + iteratedDeriv k (fun x => Real.exp (c * x)) 0 :=
      iteratedDeriv_fun_add Real.contDiff_exp.contDiffAt (by fun_prop)
    simp only [delayed, Pi.add_apply, hd, add_mul, sum_add_distrib]
  have hl : delayed (fun x => Real.exp (c * x)) =o[atTop] (fun x => a * Real.exp (b * x)) :=
    (delayed_bound c hc.le).trans_isLittleO (((slow_exp c b (hcb.trans_le (min_le_left _ _)))).const_mul_right ha.ne')
  have hs : c * b < b := by
    simpa using mul_lt_mul_of_pos_right (hcb.trans_le (min_le_right _ _)) hb
  have hr : (fun x => a * Real.exp (c * (b * x))) =o[atTop] (fun x => a * Real.exp (b * x)) := by
    simpa only [mul_assoc] using
      (((slow_exp (c * b) b hs).const_mul_left a).const_mul_right ha.ne')
  have h₁ := h.add_isLittleO hl
  have h₂ := (IsEquivalent.refl : (fun x => a * Real.exp (b * x)) ~[atTop] _).add_isLittleO hr
  rw [hed]
  refine (h₁.trans h₂.symm).congr_right (Eventually.of_forall fun x => ?_)
  change a * Real.exp (b * x) + a * Real.exp (c * (b * x)) = a * f (b * x)
  simp only [f, mul_add]
