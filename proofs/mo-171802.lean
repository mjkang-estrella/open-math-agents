import OMAStatements.S_mo_171802

open Filter Function TopologicalSpace Set OMA.S_mo_171802
open scoped Topology ENNReal

section General

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma compact_of_strong (A : ℕ → X →L[𝕜] Y) (T : X →L[𝕜] Y)
    (h : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x))) {C : ℝ}
    (hC : ∀ n, ‖A n‖ ≤ C) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ A n x) T atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (n : ℕ) (x : K) := A n x.val
  let f (x : K) := T x.val
  have hLip (n : ℕ) : LipschitzWith C.toNNReal (F n) := by
    have hAn : LipschitzWith C.toNNReal (A n : X → Y) :=
      ContinuousLinearMap.lipschitzWith_of_opNorm_le ((hC n).trans (Real.le_coe_toNNReal C))
    exact LipschitzWith.of_dist_le_mul fun x y ↦ hAn.dist_le_mul x.val y.val
  have hEqui : Equicontinuous F := (LipschitzWith.uniformEquicontinuous F C.toNNReal hLip).equicontinuous
  have hPoint : Tendsto F atTop (𝓝 f) := tendsto_pi_nhds.mpr fun x ↦ h x.val
  exact tendstoUniformlyOn_iff_restrict.mpr <|
    UniformFun.tendsto_iff_tendstoUniformly.mp ((hEqui.tendsto_uniformFun_iff_pi atTop f).mpr hPoint)

private lemma strong_iff_compact [CompleteSpace X]
    (A : ℕ → X →L[𝕜] Y) (T : X →L[𝕜] Y) :
    (∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x))) ↔
      (∃ C : ℝ, ∀ n, ‖A n‖ ≤ C) ∧
        ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun n x ↦ A n x) T atTop K := by
  constructor
  · intro h
    have hb : ∃ C, ∀ n, ‖A n‖ ≤ C := banach_steinhaus (g := A) fun x ↦ by
      simpa only [bddAbove_def, forall_mem_range] using (h x).norm.bddAbove_range
    obtain ⟨C, hC⟩ := hb
    exact ⟨⟨C, hC⟩, fun K hK ↦ compact_of_strong A T h hC hK⟩
  · rintro ⟨_, h⟩ x
    exact (h {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)

private lemma separable_range [SeparableSpace 𝕜] {T : X →L[𝕜] Y} (h : Approximable T) :
    IsSeparable (Set.range T) := by
  obtain ⟨_, A, hRank, _, hLim⟩ := h
  have hs (n : ℕ) : IsSeparable (Set.range (A n)) := by
    change IsSeparable ((A n).toLinearMap.range : Set Y)
    obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional _).mpr (hRank n)
    rw [← hs]
    exact s.finite_toSet.isSeparable.span
  apply (IsSeparable.iUnion hs).closure.mono
  rintro y ⟨x, rfl⟩
  exact mem_closure_of_tendsto (hLim x) <| Eventually.of_forall fun n ↦
    Set.mem_iUnion_of_mem n ⟨x, rfl⟩

private lemma approximable_of_sep_range (hBAP : BoundedApproximation 𝕜 Y)
    {T : X →L[𝕜] Y} (hSep : IsSeparable (Set.range T)) : Approximable T := by
  obtain ⟨C, hC, hApprox⟩ := hBAP
  obtain ⟨s, hs, hrange⟩ := hSep
  obtain ⟨d, hd⟩ := Set.countable_iff_exists_subset_range.mp hs
  have hClosure : Set.range T ⊆ closure (Set.range d) := hrange.trans (closure_mono hd)
  have hFinite (n : ℕ) : (d '' Set.Iic n).Finite := (Set.finite_Iic n).image d
  have hOperators (n : ℕ) :=
    hApprox (d '' Set.Iic n) (hFinite n).isCompact (1 / ((n : ℝ) + 1)) (by positivity)
  choose A hRank hNorm hError using hOperators
  have hLimit (y : Y) (hy : y ∈ Set.range T) : Tendsto (fun n ↦ A n y) atTop (𝓝 y) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hDenom : 0 < 2 * (C + 1) := by positivity
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
      Metric.mem_closure_iff.mp (hClosure hy) (ε / (2 * (C + 1))) (div_pos hε hDenom)
    have hNear : ‖y - d i‖ < ε / (2 * (C + 1)) := by
      simpa [dist_eq_norm] using hi
    have hEventually : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < ε / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (eventually_lt_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
    refine ⟨max N i, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hni : i ≤ n := (le_max_right _ _).trans hn
    have hSum : A n y - y = A n (y - d i) + (A n (d i) - d i) + (d i - y) := by
      rw [map_sub]
      abel
    have hBound : ‖A n (y - d i)‖ ≤ C * ‖y - d i‖ :=
      ((A n).le_opNorm (y - d i)).trans (mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg _))
    have hApproxD := hError n (d i) (show d i ∈ d '' Set.Iic n from ⟨i, hni, rfl⟩)
    have hSmall : (C + 1) * ‖y - d i‖ < ε / 2 := by
      have hh := (lt_div_iff₀ hDenom).mp hNear
      nlinarith
    rw [dist_eq_norm]
    calc
      ‖A n y - y‖ ≤ ‖A n (y - d i)‖ + ‖A n (d i) - d i‖ + ‖d i - y‖ := by
        rw [hSum]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C + 1) * ‖y - d i‖ + 1 / ((n : ℝ) + 1) := by
        rw [norm_sub_rev (d i) y]
        linarith
      _ < ε := by linarith [hN n hnN]
  refine ⟨C * ‖T‖, (fun n ↦ (A n).comp T), ?_, ?_, fun x ↦ hLimit (T x) ⟨x, rfl⟩⟩
  · intro n
    let _ : FiniteDimensional 𝕜 (A n).toLinearMap.range := hRank n
    apply Submodule.finiteDimensional_of_le (S₂ := (A n).toLinearMap.range)
    exact LinearMap.range_comp_le_range _ _
  · intro n
    exact ((A n).opNorm_comp_le T).trans (mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg T))

private lemma id_approximable_of_sep [SeparableSpace X] (hBAP : BoundedApproximation 𝕜 X) :
    Approximable (ContinuousLinearMap.id 𝕜 X) :=
  approximable_of_sep_range hBAP (isSeparable_range continuous_id)

private lemma sep_bap_of_id [SeparableSpace 𝕜] (h : Approximable (ContinuousLinearMap.id 𝕜 X)) :
    SeparableSpace X ∧ BoundedApproximation 𝕜 X := by
  constructor
  · have hs := separable_range h
    exact isSeparable_univ_iff.mp (by simpa using hs)
  · obtain ⟨C, A, hRank, hNorm, hLim⟩ := h
    refine ⟨C, (norm_nonneg (A 0)).trans (hNorm 0), fun K hK ε hε ↦ ?_⟩
    have hu := compact_of_strong A (ContinuousLinearMap.id 𝕜 X) hLim hNorm hK
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
    refine ⟨A n, hRank n, hNorm n, fun x hx ↦ le_of_lt ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using hn x hx

private lemma approx_of_approx_id (T : X →L[𝕜] Y)
    (h : Approximable (ContinuousLinearMap.id 𝕜 X)) : Approximable T := by
  obtain ⟨C, A, hRank, hNorm, hLim⟩ := h
  refine ⟨‖T‖ * C, fun n ↦ T.comp (A n), ?_, ?_, ?_⟩
  · intro n
    have hfg := (Submodule.fg_iff_finiteDimensional _).mpr (hRank n)
    exact (Submodule.fg_iff_finiteDimensional _).mp (by
      change (T.toLinearMap.comp (A n).toLinearMap).range.FG
      rw [LinearMap.range_comp]
      exact hfg.map _)
  · intro n
    exact (T.opNorm_comp_le (A n)).trans (mul_le_mul_of_nonneg_left (hNorm n) (norm_nonneg T))
  · intro x
    exact (T.continuous.tendsto x).comp (hLim x)

end General

private lemma ellOne_nonseparable : ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 1) := by
  intro h
  let v (r : ℝ) : lp (fun _ : ℝ ↦ ℝ) 1 := lp.single 1 r 1
  have hd (i j : ℝ) (hij : i ≠ j) : 1 ≤ dist (v i) (v j) := by
    rw [dist_eq_norm]
    have hcoord := lp.norm_apply_le_norm one_ne_zero (v i - v j) i
    simpa [v, lp.coeFn_sub, lp.single_apply, hij, Ne.symm hij] using hcoord
  have hb : Pairwise (Disjoint on (fun i : ℝ ↦ Metric.ball (v i) (1/2))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hi := Metric.mem_ball.mp hx
    have hj := Metric.mem_ball.mp hy
    have ht := dist_triangle (v i) x (v j)
    rw [dist_comm (v i) x] at ht
    linarith [hd i j hij]
  exact not_countable (α := ℝ) (hb.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num)))

private noncomputable def truncateOne (n : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  ∑ i ∈ Finset.range n, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 i).comp
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i)

private lemma truncateOne_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    truncateOne n x = ∑ i ∈ Finset.range n, lp.single 1 i (x i) := by
  simp [truncateOne, lp.evalCLM]

private lemma truncateOne_rank (n : ℕ) : FiniteDimensional ℝ (truncateOne n).toLinearMap.range := by
  let s : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
    (fun i : ℕ ↦ lp.single 1 i (1 : ℝ)) '' (Finset.range n : Set ℕ)
  let : FiniteDimensional ℝ (Submodule.span ℝ s) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.range n).finite_toSet.image _)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ s)
  rintro _ ⟨x, rfl⟩
  change truncateOne n x ∈ Submodule.span ℝ s
  rw [truncateOne_apply]
  apply Submodule.sum_mem
  intro i hi
  have hmem : lp.single 1 i (1 : ℝ) ∈ Submodule.span ℝ s :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  simpa [← lp.single_smul] using (Submodule.span ℝ s).smul_mem (x i) hmem

private lemma truncateOne_norm (n : ℕ) : ‖truncateOne n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, truncateOne_apply]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [lp.norm_single (p := (1 : ℝ≥0∞)) (by norm_num)]
  simpa using lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) (by simp) x (Finset.range n)

private lemma ellOne_id : Approximable (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  refine ⟨1, truncateOne, truncateOne_rank, truncateOne_norm, fun x ↦ ?_⟩
  simpa only [truncateOne_apply, ContinuousLinearMap.id_apply] using
    (lp.hasSum_single (p := (1 : ℝ≥0∞)) (by simp) x).tendsto_sum_nat

theorem OMA.solution : type_of% @OMA.S_mo_171802.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro 𝕜 _ _ X Y _ _ _ _ _ _
    exact ⟨strong_iff_compact, fun h T ↦ ⟨separable_range, approximable_of_sep_range h⟩⟩
  · intro 𝕜 _ _ E _ _ _
    constructor
    · constructor
      · intro h
        exact sep_bap_of_id (h E (ContinuousLinearMap.id 𝕜 E))
      · rintro ⟨hSep, hBAP⟩ F _ _ _ T
        exact approx_of_approx_id T (id_approximable_of_sep hBAP)
    · constructor
      · intro h
        exact sep_bap_of_id (h E (ContinuousLinearMap.id 𝕜 E))
      · rintro ⟨hSep, hBAP⟩ F _ _ _ T
        exact approximable_of_sep_range hBAP (IsSeparable.of_separableSpace _)
  · refine ⟨ellOne_nonseparable, fun T ↦ ?_⟩
    obtain ⟨hSep, hBAP⟩ := sep_bap_of_id ellOne_id
    exact approximable_of_sep_range hBAP (IsSeparable.of_separableSpace _)
