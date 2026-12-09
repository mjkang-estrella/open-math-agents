import OMAStatements.S_mo_443726

/-! ## A complete normed space of convergent sequences -/

namespace OMA.S_mo_443726

open scoped ZeroAtInfty BoundedContinuousFunction Topology
open Filter Set
open BoundedContinuousFunction (const)

private abbrev Null := C₀(ℕ, ℝ)

private abbrev Ambient := (ℕ →ᵇ ℝ) × Null

private def model (t : ℝ) : Submodule ℝ Ambient where
  carrier := {x | ∀ k, x.1 k - t * x.2 k = x.1 0 - t * x.2 0}
  zero_mem' := by intro k; simp
  add_mem' := by
    intro x y hx hy k
    have h₁ := hx k
    have h₂ := hy k
    change (x.1 k + y.1 k) - t * (x.2 k + y.2 k) =
      (x.1 0 + y.1 0) - t * (x.2 0 + y.2 0)
    linarith
  smul_mem' := by
    intro c x hx k
    have h := hx k
    change c * x.1 k - t * (c * x.2 k) = c * x.1 0 - t * (c * x.2 0)
    linear_combination c * h

private abbrev Space (t : ℝ) := ↥(model t)

private noncomputable instance (t : ℝ) : Norm (Space t →L[ℝ] ℝ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := Space t) (F := ℝ)

private theorem cont_null_eval (k : ℕ) : Continuous (fun f : Null => f k) :=
  ((BoundedContinuousFunction.evalCLM ℝ k).continuous).comp
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous

private theorem closed_model (t : ℝ) : IsClosed (model t : Set Ambient) := by
  have he : (model t : Set Ambient) =
      ⋂ k : ℕ, {x : Ambient | x.1 k - t * x.2 k = x.1 0 - t * x.2 0} := by
    ext x
    change (∀ k, x.1 k - t * x.2 k = x.1 0 - t * x.2 0) ↔ _
    simp only [mem_iInter, mem_ofPred_eq]
  rw [he]
  apply isClosed_iInter
  intro k
  have h₁ (j : ℕ) : Continuous (fun x : Ambient => x.1 j) :=
    ((BoundedContinuousFunction.evalCLM ℝ j).continuous).comp continuous_fst
  have h₂ (j : ℕ) : Continuous (fun x : Ambient => x.2 j) :=
    (cont_null_eval j).comp continuous_snd
  exact isClosed_eq ((h₁ k).sub ((h₂ k).const_mul t)) ((h₁ 0).sub ((h₂ 0).const_mul t))

private noncomputable instance (t : ℝ) : CompleteSpace (Space t) :=
  (closed_model t).isComplete.completeSpace_coe

private noncomputable def scalarPart {t : ℝ} (x : Space t) : ℝ :=
  x.val.1 0 - t * x.val.2 0

private noncomputable def nullPart {t : ℝ} (x : Space t) : Null :=
  t • x.val.2

private theorem model_relation {t : ℝ} (x : Space t) (k : ℕ) :
    x.val.1 k = scalarPart x + nullPart x k := by
  have h := x.property k
  change x.val.1 k - t * x.val.2 k = _ at h
  change x.val.1 k = x.val.1 0 - t * x.val.2 0 + t * x.val.2 k
  linarith

private noncomputable def assemble (t : ℝ) (ht : t ≠ 0) (s : ℝ) (u : Null) : Space t :=
  ⟨(const ℕ s + u.toBCF, t⁻¹ • u), by
    intro k
    change s + u k - t * (t⁻¹ * u k) = s + u 0 - t * (t⁻¹ * u 0)
    simp [← mul_assoc, ht]⟩

private theorem assemble_fst {t : ℝ} (ht : t ≠ 0) (s : ℝ) (u : Null) (k : ℕ) :
    (assemble t ht s u).val.1 k = s + u k := rfl

private theorem null_norm_le {u : Null} {B : ℝ} (hB : 0 ≤ B) :
    ‖u‖ ≤ B ↔ ∀ k, |u k| ≤ B := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hB]
  rfl

private theorem null_apply_le (u : Null) (k : ℕ) : |u k| ≤ ‖u‖ :=
  (null_norm_le (norm_nonneg u)).1 le_rfl k

private theorem model_norm_le {t : ℝ} {x : Space t} {B : ℝ} (hB : 0 ≤ B)
    (h₁ : ∀ k, |x.val.1 k| ≤ B) (h₂ : ∀ k, |x.val.2 k| ≤ B) : ‖x‖ ≤ B := by
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ B
  exact max_le ((BoundedContinuousFunction.norm_le hB).2 h₁) ((null_norm_le hB).2 h₂)

private theorem model_fst_le {t : ℝ} (x : Space t) (k : ℕ) : |x.val.1 k| ≤ ‖x‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm x.val.1 k).trans (le_max_left _ _)

private theorem model_snd_le {t : ℝ} (x : Space t) (k : ℕ) : |x.val.2 k| ≤ ‖x‖ :=
  (null_apply_le x.val.2 k).trans (le_max_right _ _)

private theorem null_tendsto (u : Null) : Tendsto (fun k => u k) atTop (𝓝 0) := by
  rw [← cocompact_eq_atTop]
  exact zero_at_infty u

private theorem scalar_bound {t : ℝ} (x : Space t) :
    |scalarPart x| ≤ ‖x‖ := by
  have h₀ := (tendsto_const_nhds (x := scalarPart x)).add (null_tendsto (nullPart x))
  have h₁ : Tendsto (fun k => x.val.1 k) atTop (𝓝 (scalarPart x)) := by
    simpa only [model_relation x, add_zero] using h₀
  exact le_of_tendsto h₁.abs (Eventually.of_forall (model_fst_le x))

private theorem null_bound {t : ℝ} (ht : 0 ≤ t) (x : Space t) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    |nullPart x k| ≤ t := by
  change |t * x.val.2 k| ≤ t
  rw [abs_mul, abs_of_nonneg ht]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ((model_snd_le x k).trans hx) ht

private noncomputable def basisOne (t : ℝ) (ht : t ≠ 0) : Space t := assemble t ht 1 0

private theorem basisOne_norm (t : ℝ) (ht : t ≠ 0) : ‖basisOne t ht‖ ≤ 1 := by
  apply model_norm_le (by norm_num)
  · intro k
    change |(1 : ℝ) + (0 : ℝ)| ≤ 1
    norm_num
  · intro k
    change |t⁻¹ * (0 : ℝ)| ≤ 1
    simp

private noncomputable def nullLinear (t : ℝ) (ht : t ≠ 0) : Null →ₗ[ℝ] Space t where
  toFun u := assemble t ht 0 u
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · ext k
      change 0 + (u k + v k) = (0 + u k) + (0 + v k)
      simp
    · ext k
      change t⁻¹ * (u k + v k) = t⁻¹ * u k + t⁻¹ * v k
      ring
  map_smul' r u := by
    apply Subtype.ext
    apply Prod.ext
    · ext k
      change 0 + r * u k = r * (0 + u k)
      simp
    · ext k
      change t⁻¹ * (r * u k) = r * (t⁻¹ * u k)
      ring

private theorem nullLinear_norm {t : ℝ} (ht : 1 ≤ t) (u : Null) :
    ‖nullLinear t (by linarith) u‖ ≤ ‖u‖ := by
  apply model_norm_le (norm_nonneg u)
  · intro k
    change |0 + u k| ≤ ‖u‖
    simpa using null_apply_le u k
  · intro k
    change |t⁻¹ * u k| ≤ ‖u‖
    have ht₀ : 0 < t := by linarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht₀)]
    calc
      _ ≤ 1 * |u k| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact inv_le_one_of_one_le₀ ht
      _ ≤ _ := by simpa using null_apply_le u k

private noncomputable def nullEmbed (t : ℝ) (ht : 1 ≤ t) : Null →L[ℝ] Space t := by
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Null) (F := Space t)
    (σ := RingHom.id ℝ) (nullLinear t (by linarith)) 1 ?_
  intro u
  rw [one_mul]
  exact nullLinear_norm ht u

private theorem model_decomp {t : ℝ} (ht : 1 ≤ t) (x : Space t) :
    x = scalarPart x • basisOne t (by linarith) + nullEmbed t ht (nullPart x) := by
  have ht₀ : t ≠ 0 := by linarith
  apply Subtype.ext
  apply Prod.ext
  · ext k
    change x.val.1 k = scalarPart x * (1 + 0) + (0 + t * x.val.2 k)
    simpa only [nullPart, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, zero_add, add_zero, mul_one]
      using model_relation x k
  · ext k
    change x.val.2 k = scalarPart x * (t⁻¹ * 0) + t⁻¹ * (t * x.val.2 k)
    simp [← mul_assoc, ht₀]

private def finiteVector (s : Finset ℕ) (a : ℕ → ℝ) : Null where
  toFun k := if k ∈ s then a k else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [if_neg]
    intro hs
    exact (not_lt_of_ge hk) (Finset.mem_range.1 (hn hs))

@[simp] private theorem finiteVector_apply (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    finiteVector s a k = if k ∈ s then a k else 0 := rfl

private theorem finiteVector_norm (s : Finset ℕ) (a : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ k ∈ s, |a k| ≤ B) : ‖finiteVector s a‖ ≤ B := by
  apply (null_norm_le hB).2
  intro k
  rw [finiteVector_apply]
  split_ifs with hk
  · exact ha _ hk
  · simpa using hB

private def delta (k : ℕ) : Null := finiteVector {k} (fun _ => 1)

private theorem finiteVector_eq_sum (s : Finset ℕ) (a : ℕ → ℝ) :
    finiteVector s a = ∑ k ∈ s, a k • delta k := by
  ext j
  change finiteVector s a j = (∑ k ∈ s, a k • delta k) j
  let e : Null →+ ℝ :=
    { toFun := fun u => u j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change finiteVector s a j = e (∑ k ∈ s, a k • delta k)
  rw [map_sum]
  change finiteVector s a j = ∑ k ∈ s, (a k • delta k) j
  simp [ZeroAtInftyContinuousMap.smul_apply, delta, Finset.sum_ite_eq']

end OMA.S_mo_443726

/-! ## Expansion of dual functionals using absolutely summable coefficients -/

namespace OMA.S_mo_443726

open scoped ZeroAtInfty BoundedContinuousFunction Topology BigOperators
open Filter Set Finset

private structure MassOne (g : ℕ → ℝ) : Prop where
  sum_abs : Summable (fun k => |g k|)
  mass_le : (∑' k, |g k|) ≤ 1

private noncomputable def pairing (g u : ℕ → ℝ) : ℝ := ∑' k, g k * u k

private theorem mass_one_of_finsets {g : ℕ → ℝ}
    (h : ∀ s : Finset ℕ, ∑ k ∈ s, |g k| ≤ 1) : MassOne g := by
  have hs := summable_of_sum_le (fun k => abs_nonneg (g k)) h
  exact ⟨hs, hs.tsum_le_of_sum_le h⟩

private theorem MassOne.sum_finset {g : ℕ → ℝ} (h : MassOne g) (s : Finset ℕ) :
    ∑ k ∈ s, |g k| ≤ 1 :=
  (h.sum_abs.sum_le_tsum s (fun k _ => abs_nonneg (g k))).trans h.mass_le

private theorem MassOne.apply_le {g : ℕ → ℝ} (h : MassOne g) (k : ℕ) :
    |g k| ≤ 1 := by simpa using h.sum_finset {k}

private theorem pair_terms_summable {g u : ℕ → ℝ} (h : MassOne g) {C : ℝ}
    (hu : ∀ k, |u k| ≤ C) : Summable (fun k => |g k * u k|) := by
  refine (h.sum_abs.mul_right C).of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hu k) (abs_nonneg _)

private theorem pair_summable {g u : ℕ → ℝ} (h : MassOne g) {C : ℝ}
    (hu : ∀ k, |u k| ≤ C) : Summable (fun k => g k * u k) :=
  (by simpa only [Real.norm_eq_abs] using pair_terms_summable h hu :
    Summable (fun k => ‖g k * u k‖)).of_norm

private theorem trunc_tendsto (u : Null) :
    Tendsto (fun n => finiteVector (range n) (fun k => u k)) atTop (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := Metric.tendsto_nhds.mp (null_tendsto u) (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [dist_eq_norm]
  refine ((null_norm_le (B := ε / 2) (by positivity)).2 fun k => ?_).trans_lt (by linarith)
  change |finiteVector (range m) (fun k => u k) k - u k| ≤ ε / 2
  rw [finiteVector_apply]
  by_cases hk : k < m
  · rw [if_pos (mem_range.mpr hk), sub_self, abs_zero]
    positivity
  · rw [if_neg (by simpa using hk), zero_sub, abs_neg]
    exact le_of_lt (by simpa [dist_eq_norm, Real.norm_eq_abs] using hn k (hm.trans (le_of_not_gt hk)))

private noncomputable def weights (f : Null →L[ℝ] ℝ) (k : ℕ) : ℝ := f (delta k)

private theorem finiteVector_eval (f : Null →L[ℝ] ℝ) (s : Finset ℕ) (u : ℕ → ℝ) :
    f (finiteVector s u) = ∑ k ∈ s, weights f k * u k := by
  rw [finiteVector_eq_sum, map_sum]
  simp only [map_smul, smul_eq_mul, weights, mul_comm]

private theorem weights_mass {f : Null →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) : MassOne (weights f) := by
  apply mass_one_of_finsets
  intro s
  let a (k : ℕ) : ℝ := if weights f k < 0 then -1 else 1
  have hn : ‖finiteVector s a‖ ≤ 1 :=
    finiteVector_norm _ _ (by norm_num) (fun k _ => by unfold a; split <;> norm_num)
  have he : f (finiteVector s a) = ∑ k ∈ s, |weights f k| := by
    rw [finiteVector_eval]
    apply sum_congr rfl
    intro k _
    dsimp [a]
    split_ifs with hk
    · simp [abs_of_neg hk]
    · simp [abs_of_nonneg (le_of_not_gt hk)]
  have h := f.le_opNorm (finiteVector s a)
  rw [Real.norm_eq_abs, he, abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at h
  exact h.trans (by simpa using mul_le_mul hf hn (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))

private theorem functional_pairing {f : Null →L[ℝ] ℝ} (hf : MassOne (weights f))
    (u : Null) : f u = pairing (weights f) (fun k => u k) := by
  have h := (f.continuous.tendsto u).comp (trunc_tendsto u)
  have hs := (pair_summable hf (null_apply_le u)).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique ?_ hs
  simpa only [Function.comp_def, finiteVector_eval] using h

private noncomputable def restrictNull {t : ℝ} (ht : 1 ≤ t) (f : Space t →L[ℝ] ℝ) :
    Null →L[ℝ] ℝ := f.comp (nullEmbed t ht)

set_option maxHeartbeats 2000000 in
private theorem restrictNull_norm {t : ℝ} (ht : 1 ≤ t) {f : Space t →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    ‖restrictNull ht f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Null) (F := ℝ)
    (restrictNull ht f) (by norm_num)
  intro u
  let v : Space t := nullEmbed t ht u
  change ‖f v‖ ≤ 1 * ‖u‖
  have hv : ‖v‖ ≤ ‖u‖ := nullLinear_norm ht u
  calc
    ‖f v‖ ≤ ‖f‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Space t) (F := ℝ) f v
    _ ≤ _ := mul_le_mul hf hv (norm_nonneg v) (by norm_num)

private noncomputable def dualScalar {t : ℝ} (ht : 1 ≤ t) (f : Space t →L[ℝ] ℝ) : ℝ :=
  f (basisOne t (by linarith))

set_option maxHeartbeats 2000000 in
private theorem dualScalar_bound {t : ℝ} (ht : 1 ≤ t) {f : Space t →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    |dualScalar ht f| ≤ 1 := by
  let v : Space t := basisOne t (by linarith)
  change |f v| ≤ 1
  rw [← Real.norm_eq_abs]
  calc
    ‖f v‖ ≤ ‖f‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Space t) (F := ℝ) f v
    _ ≤ 1 * 1 := mul_le_mul hf (basisOne_norm _ _) (norm_nonneg v) (by norm_num)
    _ = _ := by norm_num

set_option maxHeartbeats 2000000 in
private theorem dual_formula {t : ℝ} (ht : 1 ≤ t) {f : Space t →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1)
    (x : Space t) :
    f x = dualScalar ht f * scalarPart x +
      pairing (weights (restrictNull ht f)) (fun k => nullPart x k) := by
  have hp := functional_pairing (weights_mass (restrictNull_norm ht hf)) (nullPart x)
  have h := congrArg (fun x => f x) (model_decomp ht x)
  simp only [map_add, map_smul, smul_eq_mul] at h
  change f x = scalarPart x * dualScalar ht f + restrictNull ht f (nullPart x) at h
  rw [h, hp, mul_comm (scalarPart x)]

end OMA.S_mo_443726

/-! ## Subsequence limits and uniform bounds on the pairing tails -/

namespace OMA.S_mo_443726

open scoped Topology BigOperators
open Filter Set Finset

private noncomputable def headPair (g u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, g k * u k

private theorem headPair_tendsto {g u : ℕ → ℝ} (hg : MassOne g) {C : ℝ}
    (hu : ∀ k, |u k| ≤ C) :
    Tendsto (headPair g u) atTop (𝓝 (pairing g u)) :=
  (pair_summable hg hu).hasSum.tendsto_sum_nat

private theorem pair_tail_bound {g u : ℕ → ℝ} (hg : MassOne g) {C D : ℝ}
    (hu : ∀ k, |u k| ≤ D) (hC : 0 ≤ C) (n : ℕ) (h : ∀ k ≥ n, |u k| ≤ C) :
    |pairing g u - headPair g u n| ≤ C := by
  have hsplit := (pair_summable hg hu).sum_add_tsum_nat_add n
  have hsplitG := hg.sum_abs.sum_add_tsum_nat_add n
  have ha := (summable_nat_add_iff (f := fun k => |g k * u k|) n).2
    (pair_terms_summable hg hu)
  have hG := (summable_nat_add_iff (f := fun k => |g k|) n).2 hg.sum_abs
  have h₁ : (∑' k : ℕ, |g (k+n)|) ≤ 1 := by
    linarith [hg.mass_le, sum_nonneg (s := range n) (f := fun k => |g k|)
      (fun _ _ => abs_nonneg _)]
  have h₂ : pairing g u - headPair g u n = ∑' k : ℕ, g (k+n) * u (k+n) := by
    rw [pairing, ← hsplit]
    simp [headPair]
  rw [h₂]
  calc
    _ ≤ ∑' k : ℕ, |g (k+n) * u (k+n)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using ha :
          Summable fun k : ℕ => ‖g (k+n) * u (k+n)‖))
    _ ≤ ∑' k : ℕ, |g (k+n)| * C := by
      refine ha.tsum_le_tsum (fun k => ?_) (hG.mul_right C)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h _ (Nat.le_add_left _ _)) (abs_nonneg _)
    _ ≤ C := by
      rw [tsum_mul_right]
      simpa using mul_le_mul_of_nonneg_right h₁ hC

private theorem limit_mass {g : ℕ → ℕ → ℝ} {L : ℕ → ℝ} (hg : ∀ m, MassOne (g m))
    (h : ∀ k, Tendsto (fun m => g m k) atTop (𝓝 (L k))) : MassOne L := by
  apply mass_one_of_finsets
  intro s
  have hs : Tendsto (fun m => ∑ k ∈ s, |g m k|) atTop (𝓝 (∑ k ∈ s, |L k|)) :=
    tendsto_finset_sum _ (fun k _ => (h k).abs)
  exact le_of_tendsto hs (Eventually.of_forall (fun m => (hg m).sum_finset s))

private theorem headPair_cont {g : ℕ → ℕ → ℝ} {L u : ℕ → ℝ}
    (h : ∀ k, Tendsto (fun m => g m k) atTop (𝓝 (L k))) (n : ℕ) :
    Tendsto (fun m => headPair (g m) u n) atTop (𝓝 (headPair L u n)) :=
  tendsto_finset_sum _ (fun k _ => (h k).mul_const (u k))

private theorem pairing_in_second {g : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hg : MassOne g) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n k, |u n k| ≤ C)
    (h : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (v k))) :
    Tendsto (fun n => pairing g (u n)) atTop (𝓝 (pairing g v)) := by
  refine tendsto_tsum_of_dominated_convergence (hg.sum_abs.mul_right C)
    (fun k => (h k).const_mul (g k)) (Eventually.of_forall fun n k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hu n k) (abs_nonneg _)

private theorem pairing_in_first_null {g : ℕ → ℕ → ℝ} {L u : ℕ → ℝ}
    (hg : ∀ m, MassOne (g m)) (hL : MassOne L) {D : ℝ} (hu : ∀ k, |u k| ≤ D)
    (h : ∀ k, Tendsto (fun m => g m k) atTop (𝓝 (L k))) (hu₀ : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun m => pairing (g m) u) atTop (𝓝 (pairing L u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu₀ (ε/3) (by positivity))
  have H (k : ℕ) (hk : n ≤ k) : |u k| ≤ ε / 3 := by
    exact (by simpa [Real.dist_eq] using hn k hk : |u k| < ε / 3).le
  have hhead := Metric.tendsto_nhds.mp (headPair_cont (u := u) h n) (ε/3) (by positivity)
  filter_upwards [hhead] with m hm
  have h₁ := pair_tail_bound (hg m) hu (show 0 ≤ ε/3 by positivity) n H
  have h₂ := pair_tail_bound hL hu (show 0 ≤ ε/3 by positivity) n H
  have h₂' : dist (headPair L u n) (pairing L u) ≤ ε/3 := by
    rw [dist_comm, Real.dist_eq]
    exact h₂
  have h₁' : dist (pairing (g m) u) (headPair (g m) u n) ≤ ε/3 := by
    rw [Real.dist_eq]
    exact h₁
  have hs := dist_triangle4 (pairing (g m) u) (headPair (g m) u n) (headPair L u n) (pairing L u)
  linarith

private theorem pairing_limit_error {g : ℕ → ℕ → ℝ} {L u : ℕ → ℝ} {B C : ℝ}
    (hg : ∀ m, MassOne (g m)) (hL : MassOne L) (hC : 0 ≤ C) (hu : ∀ k, |u k| ≤ C)
    (h : ∀ k, Tendsto (fun m => g m k) atTop (𝓝 (L k)))
    (hb : Tendsto (fun m => pairing (g m) u) atTop (𝓝 B)) :
    |B - pairing L u| ≤ C := by
  have hn (n : ℕ) : |B - headPair L u n| ≤ C :=
    le_of_tendsto (hb.sub (headPair_cont h n)).abs
      (Eventually.of_forall fun m => pair_tail_bound (hg m) hu hC n (fun k _ => hu k))
  exact le_of_tendsto (tendsto_const_nhds.sub (headPair_tendsto hL hu)).abs
    (Eventually.of_forall hn)

private theorem bounded_subsequence (f : ℕ → ℕ → ℝ) {C : ℝ}
    (h : ∀ n k, |f n k| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ℕ → ℝ,
      (∀ k, |L k| ≤ C) ∧ ∀ k, Tendsto (fun n => f (φ n) k) atTop (𝓝 (L k)) := by
  let S : Set (ℕ → ℝ) := Set.pi univ (fun _ => Icc (-C) C)
  have hs : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hf (n : ℕ) : f n ∈ S := fun k _ => abs_le.mp (h n k)
  obtain ⟨L, hL, φ, hφ, hT⟩ := hs.tendsto_subseq hf
  refine ⟨φ, hφ, L, fun k => abs_le.mpr (hL k (Set.mem_univ k)), ?_⟩
  exact tendsto_pi_nhds.mp hT

end OMA.S_mo_443726

/-! ## Bounding all iterated-limit gaps -/

namespace OMA.S_mo_443726

open scoped Topology BigOperators ZeroAtInfty
open Filter Set

private theorem upper_gap {t d : ℝ} (ht : 1 ≤ t) (hd : d ∈ limitGaps (Space t)) :
    d ≤ t := by
  rcases hd with ⟨x, f, a, b, A, B, hx, hf, ha, hb, hA, hB, rfl⟩
  have ht₀ : 0 ≤ t := by linarith
  let xp (n j : ℕ) : ℝ :=
    Nat.casesOn j (scalarPart (x n)) (fun k => nullPart (x n) k)
  let fp (m j : ℕ) : ℝ :=
    Nat.casesOn j (dualScalar ht (f m)) (fun k => weights (restrictNull ht (f m)) k)
  have hxp (n k : ℕ) : |xp n k| ≤ t := by
    cases k with
    | zero => exact ((scalar_bound (x n)).trans (hx n)).trans ht
    | succ k => exact null_bound ht₀ (x n) (hx n) k
  have hfp (m k : ℕ) : |fp m k| ≤ 1 := by
    cases k with
    | zero => exact dualScalar_bound ht (hf m)
    | succ k => exact (weights_mass (restrictNull_norm ht (hf m))).apply_le k
  obtain ⟨φ, hφ, xp', hxpb, hxpl⟩ := bounded_subsequence xp hxp
  obtain ⟨ψ, hψ, fp', _, hfpl⟩ := bounded_subsequence fp hfp
  let s := xp' 0
  let u (k : ℕ) := xp' (k+1)
  let S (n : ℕ) := scalarPart (x (φ n))
  let U (n k : ℕ) := nullPart (x (φ n)) k
  let c := fp' 0
  let g (k : ℕ) := fp' (k+1)
  let C (m : ℕ) := dualScalar ht (f (ψ m))
  let G (m : ℕ) := weights (restrictNull ht (f (ψ m)))
  have hS : Tendsto S atTop (𝓝 s) := hxpl 0
  have hU (k : ℕ) : Tendsto (fun n => U n k) atTop (𝓝 (u k)) := hxpl (k+1)
  have hU_le (n k : ℕ) : |U n k| ≤ t := hxp (φ n) (k+1)
  have hu_le (k : ℕ) : |u k| ≤ t := hxpb (k+1)
  have hC : Tendsto C atTop (𝓝 c) := hfpl 0
  have hG (k : ℕ) : Tendsto (fun m => G m k) atTop (𝓝 (g k)) := hfpl (k+1)
  have hGmass (m : ℕ) : MassOne (G m) := weights_mass (restrictNull_norm ht (hf (ψ m)))
  have hgmass : MassOne g := limit_mass hGmass hG
  have hformula (m n : ℕ) :
      f (ψ m) (x (φ n)) = C m * S n + pairing (G m) (U n) :=
    dual_formula ht (hf (ψ m)) (x (φ n))
  have hinnerB (m : ℕ) : b (ψ m) = C m * s + pairing (G m) u := by
    refine tendsto_nhds_unique ((hb (ψ m)).comp hφ.tendsto_atTop) ?_
    simpa only [Function.comp_def, hformula] using
      ((hS.const_mul (C m)).add (pairing_in_second (hGmass m) ht₀ hU_le hU))
  have hinnerA (n : ℕ) : a (φ n) = c * S n + pairing g (U n) := by
    refine tendsto_nhds_unique ((ha (φ n)).comp hψ.tendsto_atTop) ?_
    simpa only [Function.comp_def, hformula] using
      ((hC.mul_const (S n)).add
        (pairing_in_first_null hGmass hgmass (hU_le n) hG (null_tendsto (nullPart (x (φ n))))))
  have hAval : A = c * s + pairing g u := by
    refine tendsto_nhds_unique (hA.comp hφ.tendsto_atTop) ?_
    simpa only [Function.comp_def, hinnerA] using
      ((hS.const_mul c).add (pairing_in_second hgmass ht₀ hU_le hU))
  have hBl : Tendsto (fun m => pairing (G m) u) atTop (𝓝 (B - c * s)) := by
    have hT := (hB.comp hψ.tendsto_atTop).sub (hC.mul_const s)
    simpa only [Function.comp_def, hinnerB, add_sub_cancel_left] using hT
  have hbound := pairing_limit_error hGmass hgmass ht₀ hu_le hG hBl
  rw [hAval, abs_sub_comm, ← sub_sub]
  exact hbound

end OMA.S_mo_443726

/-! ## A pair of sequences attaining the bound -/

namespace OMA.S_mo_443726

open scoped Topology BigOperators ZeroAtInfty
open Filter Set

private noncomputable def evaluation (t : ℝ) (m : ℕ) : Space t →L[ℝ] ℝ :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Space t) (F := ℝ) (σ := RingHom.id ℝ)
    { toFun := fun x => x.val.1 m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x.val.1 m‖ ≤ 1 * ‖x‖
      simpa only [Real.norm_eq_abs, one_mul] using model_fst_le x m)

private theorem evaluation_norm (t : ℝ) (m : ℕ) : ‖evaluation t m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Space t) (F := ℝ)
    (evaluation t m) (by norm_num)
  intro x
  change ‖x.val.1 m‖ ≤ 1 * ‖x‖
  simpa only [Real.norm_eq_abs, one_mul] using model_fst_le x m

private noncomputable def pulse {t : ℝ} (ht : 1 ≤ t) (n : ℕ) : Space t :=
  assemble t (by linarith) (-t / 2) (finiteVector (Finset.range n) (fun _ => t))

private theorem pulse_first {t : ℝ} (ht : 1 ≤ t) (n k : ℕ) :
    (pulse ht n).val.1 k = if k < n then t / 2 else -t / 2 := by
  change -t / 2 + finiteVector (Finset.range n) (fun _ => t) k = _
  simp only [finiteVector_apply, Finset.mem_range]
  split_ifs <;> ring

private theorem pulse_norm {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) (n : ℕ) :
    ‖pulse ht n‖ ≤ 1 := by
  apply model_norm_le (by norm_num)
  · intro k
    rw [pulse_first]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · intro k
    change |t⁻¹ * finiteVector (Finset.range n) (fun _ => t) k| ≤ 1
    rw [finiteVector_apply]
    split_ifs <;> simp [show t ≠ 0 by linarith]

private theorem lower_gap {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) :
    t ∈ limitGaps (Space t) := by
  refine ⟨pulse ht, evaluation t, fun _ => -t / 2, fun _ => t / 2, -t / 2, t / 2,
    pulse_norm ht ht', evaluation_norm t, ?_, ?_, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  · intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    change -t / 2 = (pulse ht n).val.1 m
    rw [pulse_first, if_neg (not_lt.mpr hm)]
  · intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    change t / 2 = (pulse ht n).val.1 m
    rw [pulse_first, if_pos hn]
  · rw [show -(t : ℝ) / 2 - t / 2 = -t by ring, abs_neg, abs_of_nonneg (by linarith)]

end OMA.S_mo_443726

open OMA.S_mo_443726

theorem OMA.solution : type_of% @OMA.S_mo_443726.main := by
  intro t ht ht'
  refine ⟨Space t, inferInstance, inferInstance, inferInstance, ?_⟩
  apply le_antisymm
  · exact csSup_le ⟨t, lower_gap ht ht'⟩ (fun _ h => upper_gap ht h)
  · exact le_csSup ⟨t, fun _ h => upper_gap ht h⟩ (lower_gap ht ht')
