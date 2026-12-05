import OMAStatements.S_mo_184768

open Filter Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hgerm f g hfg
  let r (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let B (n : ℕ) : ContDiffBump (0 : ℝ) :=
    ⟨r n / 2, r n, by positivity, by linarith [hr n]⟩
  let F (n : ℕ) : C(ℝ, ℝ) :=
    ⟨fun x => f x + B n x * (g x - f x),
      f.continuous.add ((B n).continuous.mul (g.continuous.sub f.continuous))⟩
  have hF (n : ℕ) : Φ (F n) = Φ g := by
    apply hgerm
    have hB := (B n).eventuallyEq_one_of_mem_ball (mem_ball_self (B n).rIn_pos)
    filter_upwards [hB] with x hx
    change B n x = 1 at hx
    change f x + B n x * (g x - f x) = g x
    rw [hx, one_mul]
    ring
  have hU : TendstoUniformly (fun n x => F n x) f atTop := by
    refine tendstoUniformly_iff.mpr ?_
    intro ε hε
    have hcont : ContinuousAt (fun x => g x - f x) 0 :=
      (g.continuous.sub f.continuous).continuousAt
    obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hcont ε hε
    have ht : Tendsto r atTop (𝓝 0) := by
      refine ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr ?_
      intro n
      simp [r]
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn x
    by_cases hx : (B n).rOut ≤ dist x 0
    · have hz := (B n).zero_of_le_dist hx
      change dist (f x) (f x + B n x * (g x - f x)) < ε
      simpa [hz] using hε
    · have hs := hsmall (lt_trans (lt_of_not_ge hx) hn)
      simp only [Real.dist_eq, ← hfg, sub_self, sub_zero] at hs
      change dist (f x) (f x + B n x * (g x - f x)) < ε
      rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (B n).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (B n).le_one).trans_lt hs
  have ht : Tendsto F atTop (𝓝 f) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (fun _ _ => hU.tendstoUniformlyOn)
  have ht' : Tendsto (fun n => Φ (F n)) atTop (𝓝 (Φ f)) :=
    hΦ.continuousAt.tendsto.comp ht
  have ht'' : Tendsto (fun n => Φ (F n)) atTop (𝓝 (Φ g)) := by
    simpa only [hF] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => Φ g) atTop (𝓝 (Φ g)))
  exact tendsto_nhds_unique ht' ht''
