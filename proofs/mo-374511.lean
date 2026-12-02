import OMAStatements.S_mo_374511

open Filter Topology Finset OMA.S_mo_374511

namespace OMA.X_mo_374511

private theorem prod_one (n : ℕ) :
    (∏ i ∈ range n, ((1 : ℝ) + i)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

private theorem prod_two (n : ℕ) :
    (∏ i ∈ range n, ((2 : ℝ) + i)) = (n+1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    change ((n+1).factorial : ℝ) * (2 + n) = ((n+1).succ.factorial : ℝ)
    rw [show (n+2).factorial = (n+2)*(n+1).factorial from Nat.factorial_succ (n+1)]
    push_cast
    ring

private theorem exp_series (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem k_coeff (x : ℝ) (n : ℕ) :
    (∏ i ∈ range n, ((1 : ℝ) + i)) / (∏ i ∈ range n, ((2 : ℝ) + i)) *
        x ^ n / (n.factorial : ℝ) = x ^ n / ((n+1).factorial : ℝ) := by
  rw [prod_one, prod_two]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem k_identity (x : ℝ) : x * M 1 2 x = Real.exp x - 1 := by
  unfold M
  simp_rw [k_coeff]
  rw [← tsum_mul_left, exp_series x, ← (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add 1]
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    add_sub_cancel_left]
  congr 1
  funext n
  rw [pow_succ]
  ring

private noncomputable def normalized (x : ℝ) : ℝ :=
  M 1 2 x / (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))

private theorem ratio (x : ℝ) (hx : x ≠ 0) : normalized x = 1 - Real.exp (-x) := by
  unfold normalized
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.Gamma_two, Real.Gamma_one,
    div_one, mul_one, Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp [hx, he]
  nlinarith [k_identity x]

end OMA.X_mo_374511

open OMA.X_mo_374511

theorem OMA.solution : type_of% @OMA.S_mo_374511.main := by
  change Tendsto normalized atTop (𝓝 1) ∧ Tendsto normalized atBot atBot ∧
    ¬ Tendsto normalized (cocompact ℝ) (𝓝 1)
  have ht : Tendsto normalized atTop (𝓝 1) := by
    have h := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    apply (show Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 1) by simpa using h').congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (ratio x hx.ne').symm
  have hb : Tendsto normalized atBot atBot := by
    have h := Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h' : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atBot atBot :=
      by
        have hn := tendsto_neg_atTop_atBot.comp h
        simpa [sub_eq_add_neg, Function.comp_def] using
          tendsto_atBot_add_const_left _ (1 : ℝ) hn
    apply h'.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (ratio x hx.ne).symm
  refine ⟨ht,hb,?_⟩
  intro hc
  have hpos : ∀ᶠ x in atBot, 0 < normalized x :=
    (hc.mono_left atBot_le_cocompact).eventually (lt_mem_nhds (by norm_num))
  have hneg : ∀ᶠ x in atBot, normalized x < 0 := hb.eventually_lt_atBot 0
  obtain ⟨x,hx,hx'⟩ := (hpos.and hneg).exists
  linarith
