import OMAStatements.S_mo_105792

namespace OMA.S_mo_105792

open Filter InnerProductSpace
open scoped Topology InnerProductSpace ENNReal

private abbrev I := ℕ ⊕ ℕ

private noncomputable def coordinate (i : I) : H →L[ℂ] ℂ :=
  innerSL ℂ (lp.single 2 i 1)

@[simp] private lemma coordinate_apply (i : I) (x : H) : coordinate i x = x i := by
  simp [coordinate, lp.inner_single_left, RCLike.inner_apply]

private lemma weak_tendsto_iff {u : ℕ → H} {x : H} :
    Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H x)) ↔
      ∀ g : H →L[ℂ] ℂ, Tendsto (fun n => g (u n)) atTop (𝓝 (g x)) := by
  apply WeakBilin.tendsto_iff_forall_eval_tendsto
  intro v w hvw
  ext i
  simpa using LinearMap.congr_fun hvw (coordinate i)

private lemma weak_norm_bound {u : ℕ → H} {x : H}
    (hu : Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H x))) :
    ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  have hpointwise (y : H) : ∃ M : ℝ, ∀ n, ‖innerSL ℂ (u n) y‖ ≤ M := by
    obtain ⟨M, hM⟩ := ((weak_tendsto_iff.mp hu (innerSL ℂ y)).norm).bddAbove_range
    refine ⟨M, fun n => ?_⟩
    simpa [norm_inner_symm, innerSL_apply_apply] using hM (Set.mem_range_self n)
  simpa only [innerSL_apply_norm] using banach_steinhaus hpointwise

private lemma coordinate_tendsto_zero (v : H) :
    Tendsto (fun n : ℕ => ‖v (Sum.inr n)‖) atTop (𝓝 0) := by
  have hs : Summable (fun n : ℕ => ‖v (Sum.inr n)‖ ^ 2) := by
    have h := (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simp only [htwo, Real.rpow_two] at h
    exact h.comp_injective Sum.inr_injective
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using ht

private noncomputable def weight (j : ℕ) : ℂ := ((4 : ℝ) ^ j : ℝ)

private noncomputable def direction (j n : ℕ) : H :=
  lp.single 2 (Sum.inl j) (weight j) + lp.single 2 (Sum.inr n) 1

private lemma direction_inner (j n : ℕ) (x : H) :
    ⟪direction j n, x⟫_ℂ = weight j * x (Sum.inl j) + x (Sum.inr n) := by
  simp [direction, weight, lp.inner_single_left, RCLike.inner_apply, mul_comm]
  rw [Complex.conj_ofNat 4, mul_comm]

private noncomputable def op (n : ℕ) : H →L[ℂ] H :=
  match (Nat.unpair n).1 with
  | 0 => 0
  | j + 1 => rankOne ℂ (direction j n) (direction j n)

private lemma op_symmetric (n : ℕ) : (op n).toLinearMap.IsSymmetric := by
  unfold op
  split
  · exact LinearMap.IsSymmetric.zero
  · exact isSymmetric_rankOne_self _

private lemma pair_tendsto (j : ℕ) : Tendsto (Nat.pair j) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.right_le_pair j n) tendsto_id

private noncomputable def correction (x : H) (n : ℕ) : ℂ :=
  match (Nat.unpair n).1 with
  | 0 => 0
  | j + 1 => weight j * x (Sum.inl j) + x (Sum.inr n)

private noncomputable def domain : Submodule ℂ H where
  carrier := {x | ∃ M : ℝ, ∀ j, ‖weight j * x (Sum.inl j)‖ ≤ M}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨Mx, hx⟩ ⟨My, hy⟩
    refine ⟨Mx + My, fun j => ?_⟩
    change ‖weight j * (x (Sum.inl j) + y (Sum.inl j))‖ ≤ Mx + My
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hx j) (hy j))
  smul_mem' := by
    rintro c x ⟨M, hx⟩
    refine ⟨‖c‖ * M, fun j => ?_⟩
    change ‖weight j * (c * x (Sum.inl j))‖ ≤ ‖c‖ * M
    rw [mul_left_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)

private lemma domain_single (i : I) (a : ℂ) : (lp.single 2 i a : H) ∈ domain := by
  change ∃ M : ℝ, ∀ j, ‖weight j * (lp.single 2 i a : H) (Sum.inl j)‖ ≤ M
  cases i with
  | inl k =>
    refine ⟨‖weight k * a‖, fun j => ?_⟩
    by_cases h : j = k
    · subst j; simp
    · rw [lp.single_apply_ne _ _ _ (fun he => h (Sum.inl.inj he)), mul_zero]
      simpa only [norm_zero] using norm_nonneg (weight k * a)
  | inr k => exact ⟨0, by simp⟩

private lemma domain_dense : Dense (domain : Set H) := by
  classical
  intro x
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num) x)
  exact Filter.Eventually.of_forall fun s => subset_closure
    (domain.sum_mem fun i _ => domain_single i (x i))

private lemma forward (x y : H) (h : (x, y) ∈ weakGraph op) : x ∈ domain ∧ y = 0 := by
  rcases h with ⟨u, hu, hv⟩
  have hy : y = 0 := by
    ext i
    have hi := (weak_tendsto_iff.mp hv (coordinate i)).comp (pair_tendsto 0)
    have ht : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (y i)) := by
      simpa [Function.comp_def, op] using hi
    exact tendsto_nhds_unique ht tendsto_const_nhds
  obtain ⟨M, hM⟩ := weak_norm_bound hu
  obtain ⟨N, hN⟩ := weak_norm_bound hv
  refine ⟨⟨N + M, fun j => ?_⟩, hy⟩
  let w := Nat.pair (j + 1)
  have hlim : Tendsto (fun n => ‖weight j * u (w n) (Sum.inl j)‖)
      atTop (𝓝 ‖weight j * x (Sum.inl j)‖) := by
    have h := (weak_tendsto_iff.mp hu (coordinate (Sum.inl j))).comp (pair_tendsto (j + 1))
    simp only [coordinate_apply, Function.comp_def] at h
    exact (tendsto_const_nhds.mul h).norm
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro n
  have hout : (op (w n) (u (w n))) (Sum.inr (w n)) =
      weight j * u (w n) (Sum.inl j) + u (w n) (Sum.inr (w n)) := by
    simp only [w, op, Nat.unpair_pair, rankOne_apply, direction_inner]
    change _ * direction j (Nat.pair (j + 1) n) (Sum.inr (Nat.pair (j + 1) n)) = _
    have hd : direction j (Nat.pair (j + 1) n) (Sum.inr (Nat.pair (j + 1) n)) = 1 := by
      change (lp.single 2 (Sum.inl j) (weight j) : H) _ + (lp.single 2 (Sum.inr _) 1 : H) _ = 1
      simp
    rw [hd, mul_one]
  have hright := (lp.norm_apply_le_norm (by norm_num) (u (w n)) (Sum.inr (w n))).trans (hM (w n))
  have happ := (lp.norm_apply_le_norm (by norm_num) (op (w n) (u (w n))) (Sum.inr (w n))).trans
    (hN (w n))
  rw [hout] at happ
  simpa only [add_sub_cancel_right] using
    (norm_sub_le (weight j * u (w n) (Sum.inl j) + u (w n) (Sum.inr (w n)))
      (u (w n) (Sum.inr (w n)))).trans (add_le_add happ hright)

private lemma backward (x : H) (hx : x ∈ domain) : (x, 0) ∈ weakGraph op := by
  obtain ⟨M, hM⟩ := hx
  let u : ℕ → H := fun n => x - lp.single 2 (Sum.inr n) (correction x n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb (n : ℕ) : ‖correction x n‖ ≤ M + ‖x‖ := by
    unfold correction
    split
    · simpa using add_nonneg hM0 (norm_nonneg x)
    · exact (norm_add_le _ _).trans
        (add_le_add (hM _) (lp.norm_apply_le_norm (by norm_num) x _))
  have hop (n : ℕ) : op n (u n) = 0 := by
    unfold op
    split
    · rfl
    · rename_i j hj
      rw [rankOne_apply, direction_inner]
      have hleft : u n (Sum.inl j) = x (Sum.inl j) := by
        change x (Sum.inl j) - (lp.single 2 (Sum.inr n) (correction x n) : H) (Sum.inl j) = _
        simp
      have hright : u n (Sum.inr n) = x (Sum.inr n) - correction x n := by
        change x (Sum.inr n) - (lp.single 2 (Sum.inr n) (correction x n) : H) (Sum.inr n) = _
        simp
      rw [hleft, hright]
      have hc : correction x n = weight j * x (Sum.inl j) + x (Sum.inr n) := by
        simp [correction, hj]
      rw [hc, ← add_sub_assoc, sub_self, zero_smul]
  refine ⟨u, weak_tendsto_iff.mpr fun g => ?_, ?_⟩
  · let v : H := (toDual ℂ H).symm g
    have hg (a : H) : g a = ⟪v, a⟫_ℂ := (toDual_symm_apply (𝕜 := ℂ)).symm
    have hesc : Tendsto (fun n => g (lp.single 2 (Sum.inr n) (correction x n))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => (M + ‖x‖) * ‖v (Sum.inr n)‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := M + ‖x‖)).mul (coordinate_tendsto_zero v)
      apply squeeze_zero_norm (fun n => ?_) hlim
      rw [hg, lp.inner_single_right, RCLike.inner_apply]
      simp only [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hb n) (norm_nonneg (v (Sum.inr n)))
    simpa [u, map_sub] using tendsto_const_nhds.sub hesc
  · simp only [hop]
    exact tendsto_const_nhds

private lemma domain_proper : ∃ x : H, x ∉ domain := by
  let term (j : ℕ) : H := lp.single 2 (Sum.inl j) ((1 / 2 : ℂ) ^ j)
  have hs : Summable term := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => (1 / 2 : ℝ) ^ j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro j
    simp [term, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_pow]
  let x : H := ∑' j, term j
  refine ⟨x, fun hx => ?_⟩
  have hcoord (j : ℕ) : x (Sum.inl j) = (1 / 2 : ℂ) ^ j := by
    rw [← coordinate_apply (Sum.inl j) x]
    change coordinate (Sum.inl j) (∑' k, term k) = _
    rw [ContinuousLinearMap.map_tsum _ hs]
    simp only [coordinate_apply, term]
    rw [tsum_eq_single j]
    · simp
    · intro k hk
      simp [Ne.symm hk]
  obtain ⟨M, hM⟩ := hx
  have hunbounded : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨j, hj⟩ := (hunbounded.eventually_gt_atTop M).exists
  have h := hM j
  rw [hcoord, norm_mul, weight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_pow, norm_div, norm_one] at h
  norm_num at h
  rw [← mul_pow] at h
  norm_num at h
  exact (not_le_of_gt hj) h

private noncomputable def limitOp : H →ₗ.[ℂ] H := ⟨domain, 0⟩

private lemma weakGraph_eq : weakGraph op = (limitOp.graph : Set (H × H)) := by
  ext ⟨x, y⟩
  have hgraph : (x, y) ∈ (limitOp.graph : Set (H × H)) ↔ x ∈ domain ∧ y = 0 := by
    simp [LinearPMap.mem_graph_iff, limitOp, eq_comm]
  rw [hgraph]
  exact ⟨forward x y, fun ⟨hx, hy⟩ => hy ▸ backward x hx⟩

private lemma graph_not_closed : ¬ IsClosed (limitOp.graph : Set (H × H)) := by
  intro hclosed
  have hpre := hclosed.preimage (continuous_id.prodMk (continuous_const (y := (0 : H))))
  have heq : (fun x : H => (x, (0 : H))) ⁻¹' (limitOp.graph : Set (H × H)) =
      (domain : Set H) := by
    ext x
    simp [limitOp]
  change IsClosed ((fun x : H => (x, (0 : H))) ⁻¹' (limitOp.graph : Set (H × H))) at hpre
  rw [heq] at hpre
  obtain ⟨x, hx⟩ := domain_proper
  exact hx (by simpa [hpre.closure_eq] using domain_dense x)

end OMA.S_mo_105792

open OMA.S_mo_105792

theorem OMA.solution : type_of% @OMA.S_mo_105792.main :=
  ⟨op, limitOp, op_symmetric, domain_dense, weakGraph_eq, graph_not_closed⟩
