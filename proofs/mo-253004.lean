import OMAStatements.S_mo_253004

namespace OMA.X_mo_253004
open MeasureTheory OMA.S_mo_253004 Metric Filter
open scoped Topology

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

theorem bump_test : IsTest (bump : ℝ → ℝ) := ⟨bump.contDiff, bump.hasCompactSupport⟩

theorem test_cont {φ : ℝ → ℝ} (h : IsTest φ) : Continuous φ := h.1.continuous

theorem test_deriv_cont {φ : ℝ → ℝ} (h : IsTest φ) : Continuous (deriv φ) :=
  h.1.continuous_deriv (by norm_cast)

theorem test_diff {φ : ℝ → ℝ} (h : IsTest φ) : Differentiable ℝ φ :=
  h.1.differentiable (by norm_cast)

theorem integrable_of_test {φ : ℝ → ℝ} (h : IsTest φ) (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] : Integrable φ μ :=
  (test_cont h).integrable_of_hasCompactSupport h.2

theorem integrable_deriv_of_test {φ : ℝ → ℝ} (h : IsTest φ) (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] : Integrable (deriv φ) μ :=
  (test_deriv_cont h).integrable_of_hasCompactSupport h.2.deriv

theorem integral_deriv_zero {φ : ℝ → ℝ} (h : IsTest φ) : ∫ x, deriv φ x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ((test_diff h) x).hasDerivAt)
    (integrable_deriv_of_test h volume) (integrable_of_test h volume)

/-- The derivative of the Dirac mass is not a signed Radon measure. -/
theorem not_measure (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q]
    (h : ∀ φ, IsTest φ → pair p q φ = -deriv φ 0) : False := by
  set K : Set ℝ := closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  set P := p.real K
  set Q := q.real K
  have hP : 0 ≤ P := measureReal_nonneg
  have hQ : 0 ≤ Q := measureReal_nonneg
  set ε : ℝ := 1 / (2 * (P + Q + 1))
  have hε : 0 < ε := by positivity
  set φ : ℝ → ℝ := fun x => ε * Real.sin (x / ε) * bump x
  have hφ : IsTest φ := by
    refine ⟨?_, ?_⟩
    · exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const ε))).mul
        bump.contDiff
    · exact bump.hasCompactSupport.mul_left
  have hd : deriv φ 0 = 1 := by
    have heq : φ =ᶠ[𝓝 0] fun x => ε * Real.sin (x / ε) := by
      have : closedBall (0:ℝ) (1/2) ∈ 𝓝 (0:ℝ) := closedBall_mem_nhds 0 (by norm_num)
      filter_upwards [this] with x hx
      simp only [φ, bump.one_of_mem_closedBall (by simpa [bump] using hx), mul_one]
    rw [heq.deriv_eq]
    have hin : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).div_const ε
    have hs : HasDerivAt (fun x : ℝ => Real.sin (x / ε)) (Real.cos (0 / ε) * (1 / ε)) 0 :=
      hin.sin
    have h1 := hs.const_mul ε
    rw [h1.deriv]; field_simp; simp
  have hvan : ∀ x, x ∉ K → φ x = 0 := by
    intro x hx
    have : bump x = 0 := bump.zero_of_le_dist (by
      simp only [K, mem_closedBall, not_le] at hx
      show (1:ℝ) ≤ dist x 0; linarith)
    simp [φ, this]
  have hbd : ∀ x ∈ K, ‖φ x‖ ≤ ε := by
    intro x _
    simp only [φ, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    have h1 := Real.abs_sin_le_one (x / ε)
    have h2 : |bump x| ≤ 1 := by rw [abs_of_nonneg bump.nonneg]; exact bump.le_one
    calc ε * |Real.sin (x / ε)| * |bump x| ≤ ε * 1 * 1 := by gcongr
      _ = ε := by ring
  have ip : ‖∫ x, φ x ∂p‖ ≤ ε * P := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hbd
  have iq : ‖∫ x, φ x ∂q‖ ≤ ε * Q := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hbd
  have hpair := h φ hφ
  rw [hd] at hpair
  unfold pair at hpair
  have hsum : ε * P + ε * Q < 1 := by
    have : ε * (P + Q) < 1 := by
      simp only [ε]; rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    linarith
  have : |∫ x, φ x ∂p - ∫ x, φ x ∂q| ≤ ε * P + ε * Q := by
    calc |∫ x, φ x ∂p - ∫ x, φ x ∂q| ≤ |∫ x, φ x ∂p| + |∫ x, φ x ∂q| := abs_sub _ _
      _ ≤ ε * P + ε * Q := add_le_add ip iq
  rw [hpair] at this
  norm_num at this
  linarith

noncomputable def R0 : Rep where
  n := 1
  pos k := if k = 1 then Measure.dirac 0 else 0
  neg _ := 0
  pos_lf k := by split_ifs <;> infer_instance
  neg_lf _ := by infer_instance

theorem lf_add : IsLocallyFiniteMeasure (Measure.dirac (0:ℝ) + volume) := by
  refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_ball_lt_top⟩

noncomputable def R1 : Rep where
  n := 1
  pos k := if k = 1 then Measure.dirac 0 + volume else 0
  neg _ := 0
  pos_lf k := by split_ifs
                 · exact lf_add
                 · infer_instance
  neg_lf _ := by infer_instance

theorem pair_R0 (φ : ℝ → ℝ) : pair (R0.pos 1) (R0.neg 1) φ = φ 0 := by
  simp [pair, R0, integral_dirac]

theorem pair_R1 {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    pair (R1.pos 1) (R1.neg 1) φ = φ 0 + ∫ x, φ x := by
  simp only [pair, R1, ↓reduceIte, integral_zero_measure, sub_zero]
  rw [integral_add_measure (hc.integrable_of_hasCompactSupport hs)
    (hc.integrable_of_hasCompactSupport hs), integral_dirac]

theorem summand_R0 {φ : ℝ → ℝ} (_h : IsTest φ) :
    (-1 : ℝ) ^ 1 * pair (R0.pos 1) (R0.neg 1) (iteratedDeriv 1 φ) = -deriv φ 0 := by
  rw [pair_R0, iteratedDeriv_one]; ring

theorem summand_R1 {φ : ℝ → ℝ} (h : IsTest φ) :
    (-1 : ℝ) ^ 1 * pair (R1.pos 1) (R1.neg 1) (iteratedDeriv 1 φ) = -deriv φ 0 := by
  rw [iteratedDeriv_one, pair_R1 (test_deriv_cont h) h.2.deriv, integral_deriv_zero h]; ring

theorem act_R0 {φ : ℝ → ℝ} (h : IsTest φ) : R0.act φ = -deriv φ 0 := by
  have := summand_R0 h
  simp only [Rep.act, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [show R0.n = 1 from rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [this]; simp [R0, pair]

theorem act_R1 {φ : ℝ → ℝ} (h : IsTest φ) : R1.act φ = -deriv φ 0 := by
  have := summand_R1 h
  simp only [Rep.act]
  rw [show R1.n = 1 from rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [this]; simp [R1, pair]

theorem minimal_of {R : Rep} (hRn : R.n = 1) (hR : ∀ φ, IsTest φ → R.act φ = -deriv φ 0) :
    MinimalOrder R := by
  intro R' hR'
  by_contra hn
  have hn0 : R'.n = 0 := by omega
  haveI := R'.pos_lf 0
  haveI := R'.neg_lf 0
  apply not_measure (R'.pos 0) (R'.neg 0)
  intro φ hφ
  have e := hR' φ hφ
  rw [hR φ hφ] at e
  simp only [Rep.act, hn0, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
    iteratedDeriv_zero] at e
  exact e

theorem summands_of {R : Rep} (hn : R.n = 1)
    (hR : ∀ φ, IsTest φ → (-1 : ℝ) ^ 1 * pair (R.pos 1) (R.neg 1) (iteratedDeriv 1 φ) =
      -deriv φ 0) : SummandsMinimal R := by
  intro k hk1 hk2 ⟨j, p, q, hj, hp, hq, hφ⟩
  have hk : k = 1 := by omega
  subst hk
  have hj0 : j = 0 := by omega
  subst hj0
  apply not_measure p q
  intro φ h
  have := hφ φ h
  rw [hR φ h] at this
  simp only [pow_zero, one_mul, iteratedDeriv_zero] at this
  exact this.symm

end OMA.X_mo_253004

open MeasureTheory OMA.S_mo_253004 OMA.X_mo_253004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro H
  have hmin0 : MinimalOrder R0 := minimal_of rfl (fun φ h => act_R0 h)
  have hmin1 : MinimalOrder R1 := minimal_of rfl (fun φ h => act_R1 h)
  have hs0 : SummandsMinimal R0 := summands_of rfl (fun φ h => summand_R0 h)
  have hs1 : SummandsMinimal R1 := summands_of rfl (fun φ h => summand_R1 h)
  have hsame : SameDist R0 R1 := fun φ h => by rw [act_R0 h, act_R1 h]
  have key := H R0 R1 hmin0 hs0 hmin1 hs1 hsame 1 le_rfl bump bump_test
  rw [pair_R0, pair_R1 (test_cont bump_test) bump_test.2] at key
  have hpos : 0 < ∫ x, bump x := bump.integral_pos
  linarith
