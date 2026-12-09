import OMAStatements.S_mo_277967

namespace OMA.SineSampling

open OMA.S_mo_277967
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators NNReal ENNReal

private def copies (k : ℕ) : ℕ := 131072 * (k + 1) ^ 2
private abbrev Terms (k : ℕ) := Fin (k + 1) × Fin (copies k)
private def length (k : ℕ) : ℕ := (k + 1) * copies k

private lemma copies_pos (k : ℕ) : 0 < copies k := by
  unfold copies
  positivity

private lemma copies_large (k : ℕ) : 64 ≤ (copies k : ℝ) := by
  have h : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h' : 1 ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ h
  push_cast [copies]
  linarith

private noncomputable def unitMass : Measure ℝ := volume.restrict (Icc 0 1)

private instance unitMass_probability : IsProbabilityMeasure unitMass where
  measure_univ := by simp [unitMass, Real.volume_Icc]

private noncomputable def mean (v : ℝ) : ℝ := (1 - cos v) / v

private lemma mean_eq_integral {v : ℝ} (hv : 0 < v) :
    ∫ u, sin (v * u) ∂unitMass = mean v := by
  rw [unitMass, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_mul_left sin hv.ne']
  simp [mean, div_eq_mul_inv, mul_comm]

private lemma mean_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ mean v :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) hv.le

private lemma mean_large {v : ℝ} (hlo : 1 / 2 ≤ v) (hhi : v ≤ 1) : 1 / 16 ≤ mean v := by
  have hv : 0 < v := by linarith
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x := v) (by
    rw [abs_of_pos hv]
    linarith [Real.pi_gt_three])
  have hpi : (Real.pi : ℝ) ^ 2 ≤ 16 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcoef : (1 / 8 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg v)
  unfold mean
  apply (le_div_iff₀ hv).mpr
  nlinarith [mul_nonneg hv.le (show 0 ≤ v - 1 / 2 by linarith)]

private lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [pow_succ, Nat.mul_two]
      omega

private lemma find_scale (k : ℕ) (t : ℝ) (h₁ : 1 ≤ t) (h₂ : t ≤ (2 : ℝ) ^ k) :
    ∃ j : Fin (k + 1), 1 / 2 ≤ t / (2 : ℝ) ^ (j : ℕ) ∧
      t / (2 : ℝ) ^ (j : ℕ) ≤ 1 := by
  let hex : ∃ j : ℕ, t ≤ (2 : ℝ) ^ j := ⟨k, h₂⟩
  let j := Nat.find hex
  have hj : j ≤ k := Nat.find_min' hex h₂
  have hl : (2 : ℝ) ^ j / 2 ≤ t := by
    cases hj' : j with
    | zero => norm_num; linarith
    | succ i =>
        have hi : i < Nat.find hex := by change i < j; omega
        have hlt := lt_of_not_ge (Nat.find_min hex hi)
        rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
        exact hlt.le
  refine ⟨⟨j, by omega⟩, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    simpa [div_eq_mul_inv, mul_comm] using hl
  · exact (div_le_one (by positivity)).mpr (Nat.find_spec hex)

private noncomputable def sampleMean {k : ℕ} (t : ℝ) (i : Terms k) : ℝ :=
  mean (t / (2 : ℝ) ^ (i.1 : ℕ))

private noncomputable def sampleValue {k : ℕ} (t : ℝ) (i : Terms k) (u : ℝ) : ℝ :=
  sin ((t / (2 : ℝ) ^ (i.1 : ℕ)) * u)

private lemma total_mean_aux (k R : ℕ) (t : ℝ) (h₁ : 1 ≤ t) (h₂ : t ≤ (2 : ℝ) ^ k) :
    (R : ℝ) / 16 ≤ ∑ i : Fin (k + 1) × Fin R, mean (t / (2 : ℝ) ^ (i.1 : ℕ)) := by
  obtain ⟨j, hjlo, hjhi⟩ := find_scale k t h₁ h₂
  have hj := mean_large hjlo hjhi
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one h₁
  rw [Fintype.sum_prod_type]
  let slice (v : Fin (k + 1)) : ℝ := ∑ _i : Fin R, mean (t / (2 : ℝ) ^ (v : ℕ))
  change (R : ℝ) / 16 ≤ ∑ v : Fin (k + 1), slice v
  have hn (v : Fin (k + 1)) : 0 ≤ slice v :=
    Finset.sum_nonneg (fun _ _ ↦ mean_nonneg (div_pos ht (pow_pos (by norm_num) _)))
  have hslice : slice j = (R : ℝ) * mean (t / (2 : ℝ) ^ (j : ℕ)) := by
    unfold slice
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (R : ℝ) / 16 ≤ slice j := by
      rw [hslice, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hj) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.single_le_sum (fun i _ ↦ hn i) (Finset.mem_univ j)

private lemma total_mean (k : ℕ) (t : ℝ) (h₁ : 1 ≤ t) (h₂ : t ≤ (2 : ℝ) ^ k) :
    (copies k : ℝ) / 16 ≤ ∑ i : Terms k, sampleMean (k := k) t i :=
  total_mean_aux k (copies k) t h₁ h₂

private noncomputable def law (k : ℕ) : Measure (Terms k → ℝ) :=
  Measure.pi fun _ ↦ unitMass

private instance law_probability (k : ℕ) : IsProbabilityMeasure (law k) := by
  unfold law
  infer_instance

private lemma eval_law (k : ℕ) (i : Terms k) :
    MeasurePreserving (fun u : Terms k → ℝ ↦ u i) (law k) unitMass :=
  measurePreserving_eval (fun _ ↦ unitMass) i

private noncomputable def deficit {k : ℕ} (t : ℝ) (i : Terms k) (u : Terms k → ℝ) : ℝ :=
  sampleMean (k := k) t i - sampleValue (k := k) t i (u i)

private lemma deficit_subGaussian (k : ℕ) (t : ℝ) (ht : 0 < t) (i : Terms k) :
    HasSubgaussianMGF (deficit (k := k) t i) 1 (law k) := by
  let X : (Terms k → ℝ) → ℝ := fun u ↦ -sampleValue (k := k) t i (u i)
  have hm : Measurable X := by unfold X sampleValue; fun_prop
  have hb : ∀ᵐ u ∂law k, X u ∈ Icc (-1 : ℝ) 1 :=
    Eventually.of_forall fun u ↦ by
      unfold X sampleValue
      exact ⟨by linarith [sin_le_one ((t / 2 ^ (i.1 : ℕ)) * u i)],
        by linarith [neg_one_le_sin ((t / 2 ^ (i.1 : ℕ)) * u i)]⟩
  have hExp : (∫ u, X u ∂law k) = -sampleMean (k := k) t i := by
    let f : ℝ → ℝ := fun u ↦ -sampleValue (k := k) t i u
    have hEval := eval_law k i
    have hf : Measurable f := by unfold f sampleValue; fun_prop
    have he := integral_map hEval.measurable.aemeasurable
      (hf.aestronglyMeasurable (μ := (law k).map fun u : Terms k → ℝ ↦ u i))
    rw [hEval.map_eq] at he
    change (∫ u, X u ∂law k) = -sampleMean (k := k) t i
    rw [← he]
    simp only [f, integral_neg, sampleValue, sampleMean]
    rw [mean_eq_integral (by positivity : 0 < t / (2 : ℝ) ^ (i.1 : ℕ))]
  have h := hasSubgaussianMGF_of_mem_Icc (μ := law k) hm.aemeasurable hb
  rw [hExp] at h
  have hh : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    norm_num [Real.norm_eq_abs]
  rw [hh] at h
  have heq : (fun u ↦ X u - -sampleMean (k := k) t i) = deficit (k := k) t i := by
    funext u
    dsimp [X, deficit]
    ring
  rwa [heq] at h

private lemma iIndep_deficit (k : ℕ) (t : ℝ) :
    iIndepFun (deficit (k := k) t) (law k) := by
  change iIndepFun (fun i (u : Terms k → ℝ) ↦ sampleMean (k := k) t i - sampleValue (k := k) t i (u i))
    (Measure.pi (fun _ ↦ unitMass))
  apply iIndepFun_pi (μ := fun _ : Terms k ↦ unitMass)
    (X := fun i u ↦ sampleMean (k := k) t i - sampleValue (k := k) t i u)
  intro i
  apply Measurable.aemeasurable
  unfold sampleValue
  fun_prop

private lemma bad_probability (k : ℕ) (t : ℝ) (ht : 0 < t) :
    law k {u | (copies k : ℝ) / 64 ≤ ∑ i : Terms k, deficit (k := k) t i u}
      ≤ ENNReal.ofReal (exp (-16 * ((k : ℝ) + 1))) := by
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (iIndep_deficit k t)
    (c := fun _ ↦ (1 : ℝ≥0)) (s := Finset.univ)
    (fun i _ ↦ deficit_subGaussian k t ht i) (show 0 ≤ (copies k : ℝ) / 64 by positivity)
  have hsum : (∑ _i : Terms k, (1 : ℝ≥0)) = (((k + 1) * copies k : ℕ) : ℝ≥0) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcopies : (copies k : ℝ) = 131072 * ((k : ℝ) + 1) ^ 2 := by
    unfold copies
    push_cast
    rfl
  have he : -((copies k : ℝ) / 64) ^ 2 /
      (2 * (↑(∑ _i : Terms k, (1 : ℝ≥0)) : ℝ)) = -16 * ((k : ℝ) + 1) := by
    rw [hsum]
    push_cast
    rw [hcopies]
    field_simp
    ring
  rw [he] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal h)

private def mesh (k : ℕ) : ℕ := 256 * (k + 1)
private def gridSize (k : ℕ) : ℕ := mesh k * (2 ^ k - 1) + 1
private noncomputable def gridPoint (k : ℕ) (j : Fin (gridSize k)) : ℝ :=
  1 + (j : ℕ) / (mesh k : ℝ)

private lemma mesh_pos (k : ℕ) : 0 < (mesh k : ℝ) := by
  push_cast [mesh]
  positivity

private lemma grid_bounds (k : ℕ) (i : Fin (gridSize k)) :
    1 ≤ gridPoint k i ∧ gridPoint k i ≤ (2 : ℝ) ^ k := by
  have hi : (i : ℕ) ≤ mesh k * (2 ^ k - 1) := by
    have := i.isLt
    unfold gridSize at this
    omega
  have hpow : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by decide)
  have hir : ((i : ℕ) : ℝ) ≤ (mesh k : ℝ) * ((2 : ℝ) ^ k - 1) := by
    calc
      _ ≤ (↑(mesh k * (2 ^ k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hi
      _ = _ := by push_cast [Nat.cast_sub hpow]; rfl
  have hl : 1 ≤ gridPoint k i := by
    unfold gridPoint
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (mesh_pos k).le)
  refine ⟨hl, ?_⟩
  have hd := (div_le_iff₀ (mesh_pos k)).mpr
    (show (i : ℝ) ≤ ((2 : ℝ) ^ k - 1) * mesh k by simpa [mul_comm] using hir)
  unfold gridPoint
  linarith

private lemma grid_size_bound (k : ℕ) :
    (gridSize k : ℝ) * exp (-16 * ((k : ℝ) + 1)) < 1 := by
  have hb : gridSize k ≤ 2 ^ (2 * k + 9) := by
    calc
      gridSize k ≤ (512 * (k + 1)) * 2 ^ k := by
        unfold gridSize mesh
        have h₁ : 256 * (k + 1) * (2 ^ k - 1) ≤ 256 * (k + 1) * 2 ^ k := by
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have h₂ : 1 ≤ 256 * (k + 1) * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith
      _ ≤ (512 * 2 ^ k) * 2 ^ k := by gcongr; exact succ_le_two_pow k
      _ = 2 ^ (2 * k + 9) := by
        rw [pow_add, show 2 * k = k + k by omega, pow_add]
        ring
  have he : (gridSize k : ℝ) ≤ exp (2 * (k : ℝ) + 9) := by
    have hg : (gridSize k : ℝ) ≤ (2 : ℝ) ^ (2 * k + 9) := by exact_mod_cast hb
    have htwo : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo (2 * k + 9)
    refine hg.trans (hp.trans ?_)
    rw [← Real.exp_nat_mul, mul_one]
    push_cast
    exact le_rfl
  calc
    _ ≤ exp (2 * (k : ℝ) + 9) * exp (-16 * ((k : ℝ) + 1)) := by gcongr
    _ = exp ((2 * (k : ℝ) + 9) + -16 * ((k : ℝ) + 1)) := (Real.exp_add _ _).symm
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])

set_option maxHeartbeats 1200000 in
private lemma good_grid (k : ℕ) :
    ∃ u : Terms k → ℝ, (∀ i, u i ∈ Icc (0 : ℝ) 1) ∧
      ∀ j : Fin (gridSize k),
        3 < 64 / (copies k : ℝ) * ∑ i : Terms k, sampleValue (k := k) (gridPoint k j) i (u i) := by
  classical
  let bad (j : Fin (gridSize k)) : Set (Terms k → ℝ) :=
    {u | (copies k : ℝ) / 64 ≤ ∑ i : Terms k, deficit (k := k) (gridPoint k j) i u}
  let B := ⋃ j, bad j
  have hprob : (law k) B < 1 := by
    calc
      (law k) B ≤ ∑' j, (law k) (bad j) := measure_iUnion_le _
      _ ≤ ∑' _j : Fin (gridSize k), ENNReal.ofReal (exp (-16 * ((k : ℝ) + 1))) :=
        ENNReal.tsum_le_tsum fun j ↦ bad_probability k _ (by linarith [(grid_bounds k j).1])
      _ = ENNReal.ofReal ((gridSize k : ℝ) * exp (-16 * ((k : ℝ) + 1))) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul]
        · simp
        · positivity
      _ < 1 := by
        have hh := (ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < 1 by norm_num)).mpr
          (grid_size_bound k)
        simpa using hh
  have hadom : ∀ᵐ u ∂law k, ∀ i, u i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have hp := eval_law k i
    apply ae_of_ae_map hp.measurable.aemeasurable
    rw [hp.map_eq]
    exact ae_restrict_mem measurableSet_Icc
  have hex : ∃ u, (∀ i, u i ∈ Icc (0 : ℝ) 1) ∧ u ∉ B := by
    by_contra! h
    have ha : (Set.univ : Set (Terms k → ℝ)) ≤ᵐ[law k] B :=
      hadom.mono fun u hu _ ↦ h u hu
    have hm := measure_mono_ae ha
    rw [measure_univ] at hm
    exact (not_le_of_gt hprob) hm
  obtain ⟨u, hu, huB⟩ := hex
  refine ⟨u, hu, fun j ↦ ?_⟩
  have hn : u ∉ bad j := fun hj ↦ huB (mem_iUnion.mpr ⟨j, hj⟩)
  have hneg : ∑ i : Terms k, deficit (k := k) (gridPoint k j) i u < (copies k : ℝ) / 64 :=
    lt_of_not_ge hn
  simp only [deficit, Finset.sum_sub_distrib] at hneg
  have hm := total_mean k _ (grid_bounds k j).1 (grid_bounds k j).2
  have hs : (3 * (copies k : ℝ)) / 64 <
      ∑ i : Terms k, sampleValue (k := k) (gridPoint k j) i (u i) := by linarith
  have hpos : 0 < (copies k : ℝ) := by exact_mod_cast copies_pos k
  calc
    3 = (64 / (copies k : ℝ)) * (3 * (copies k : ℝ) / 64) := by field_simp
    _ < _ := mul_lt_mul_of_pos_left hs (by positivity)

private lemma grid_near (k : ℕ) (t : ℝ) (h₁ : 1 ≤ t) (h₂ : t ≤ (2 : ℝ) ^ k) :
    ∃ j : Fin (gridSize k), |t - gridPoint k j| ≤ 1 / (mesh k : ℝ) := by
  let x := (t - 1) * (mesh k : ℝ)
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr h₁) (mesh_pos k).le
  let q := ⌊x⌋₊
  have hq := Nat.floor_le hx
  have hq' := Nat.lt_floor_add_one x
  have hp : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by decide)
  have hle : (q : ℝ) ≤ (mesh k * (2 ^ k - 1) : ℕ) := by
    apply hq.trans
    push_cast [Nat.cast_sub hp]
    dsimp [x]
    calc
      (t - 1) * (mesh k : ℝ) ≤ ((2 : ℝ) ^ k - 1) * (mesh k : ℝ) := by gcongr
      _ = _ := by ring
  have hqN : q < gridSize k := by
    have h : q ≤ mesh k * (2 ^ k - 1) := by exact_mod_cast hle
    unfold gridSize
    omega
  refine ⟨⟨q, hqN⟩, ?_⟩
  have hlow : (q : ℝ) / mesh k ≤ t - 1 := (div_le_iff₀ (mesh_pos k)).mpr hq
  have hhigh : t - 1 < ((q : ℝ) + 1) / mesh k := (lt_div_iff₀ (mesh_pos k)).mpr hq'
  have he : ((q : ℝ) + 1) / mesh k = (q : ℝ) / mesh k + 1 / mesh k := add_div _ _ _
  change |t - (1 + (q : ℝ) / mesh k)| ≤ 1 / (mesh k : ℝ)
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma sampling_delay (k : ℕ) :
    ∃ r : Terms k → ℝ, (∀ i, r i ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (1 : ℝ) ((2 : ℝ) ^ k),
        5 / 2 < 64 / (copies k : ℝ) * ∑ i, sin (r i * t) := by
  obtain ⟨u, hu, hg⟩ := good_grid k
  let r (i : Terms k) := u i / (2 : ℝ) ^ (i.1 : ℕ)
  have hr (i : Terms k) : r i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (hu i).1 (by positivity), ?_⟩
    apply (div_le_one (by positivity)).mpr
    exact (hu i).2.trans (one_le_pow₀ (by norm_num))
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  obtain ⟨j, hj⟩ := grid_near k t ht.1 ht.2
  have hl (i : Terms k) :
      sin (r i * gridPoint k j) - 1 / (mesh k : ℝ) ≤ sin (r i * t) := by
    have hh := Real.abs_sin_sub_sin_le (r i * gridPoint k j) (r i * t)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hr i).1,
      abs_sub_comm (gridPoint k j) t] at hh
    have hf := mul_le_mul (hr i).2 hj (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith [le_abs_self (sin (r i * gridPoint k j) - sin (r i * t))]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hl i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin] at hs
  have hval (i : Terms k) : sampleValue (k := k) (gridPoint k j) i (u i) =
      sin (r i * gridPoint k j) := by unfold sampleValue r; congr 1; ring
  have hp : 0 < (copies k : ℝ) := by exact_mod_cast copies_pos k
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 64 / (copies k : ℝ) by positivity)
  have he : (64 / (copies k : ℝ)) * (((k + 1) * copies k : ℕ) * (1 / (mesh k : ℝ))) =
      1 / 4 := by
    push_cast [mesh]
    field_simp
    ring
  rw [mul_sub, he] at hmul
  simpa only [hval] using (show 5 / 2 < 64 / (copies k : ℝ) * ∑ i, sin (r i * t) by
    have hgg := hg j
    simp only [hval] at hgg
    linarith)

private lemma rounded_delay (k : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∃ b : Terms k → ℕ, (∀ i, 0 < b i ∧ b i ≤ 2 * M) ∧
      ∀ t ∈ Icc (1 : ℝ) ((2 : ℝ) ^ k),
        2 < 64 / (copies k : ℝ) * ∑ i, sin ((b i : ℝ) / M * t) := by
  obtain ⟨r, hr, hdelay⟩ := sampling_delay k
  obtain ⟨M, hM⟩ := exists_nat_gt (256 * ((k : ℝ) + 1) * 2 ^ k)
  have hMp : 0 < (M : ℝ) := lt_trans (by positivity) hM
  let b (i : Terms k) := ⌊r i * (M : ℝ)⌋₊ + 1
  have hb (i : Terms k) : 0 < b i ∧ b i ≤ 2 * M := by
    have hh : (⌊r i * (M : ℝ)⌋₊ : ℝ) ≤ (M : ℝ) :=
      (Nat.floor_le (mul_nonneg (hr i).1 hMp.le)).trans (by
        simpa using mul_le_mul_of_nonneg_right (hr i).2 hMp.le)
    have hn : ⌊r i * (M : ℝ)⌋₊ ≤ M := by exact_mod_cast hh
    have hmN : 0 < M := by exact_mod_cast hMp
    exact ⟨Nat.zero_lt_succ _, by dsimp [b]; omega⟩
  refine ⟨M, by exact_mod_cast hMp, b, hb, fun t ht ↦ ?_⟩
  have hl (i : Terms k) :
      sin (r i * t) - (2 : ℝ) ^ k / M ≤ sin ((b i : ℝ) / M * t) := by
    have hfloor := Nat.floor_le (mul_nonneg (hr i).1 hMp.le)
    have hfloor' := Nat.lt_floor_add_one (r i * (M : ℝ))
    have h₁ : r i ≤ (b i : ℝ) / M := (le_div_iff₀ hMp).mpr (by simpa [b] using hfloor'.le)
    have h₂ : (b i : ℝ) / M - r i ≤ 1 / M := by
      have he : (b i : ℝ) / M ≤ r i + 1 / M := (div_le_iff₀ hMp).mpr (by
        push_cast [b]
        have he : (r i + 1 / (M : ℝ)) * M = r i * M + 1 := by field_simp
        rw [he]
        linarith)
      linarith
    have hh := Real.abs_sin_sub_sin_le (r i * t) ((b i : ℝ) / M * t)
    rw [← sub_mul, abs_mul, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t),
      abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub] at hh
    have hf := mul_le_mul h₂ ht.2 (by linarith [ht.1] : 0 ≤ t) (by positivity : 0 ≤ 1 / (M : ℝ))
    rw [one_div_mul_eq_div] at hf
    linarith [le_abs_self (sin (r i * t) - sin ((b i : ℝ) / M * t))]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hl i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin] at hs
  have hp : 0 < (copies k : ℝ) := by exact_mod_cast copies_pos k
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 64 / (copies k : ℝ) by positivity)
  rw [mul_sub] at hmul
  have he : (64 / (copies k : ℝ)) * (((k + 1) * copies k : ℕ) * ((2 : ℝ) ^ k / M)) ≤
      1 / 4 := by
    have hh : (64 / (copies k : ℝ)) *
        (((k + 1) * copies k : ℕ) * ((2 : ℝ) ^ k / M)) =
        64 * ((k : ℝ) + 1) * 2 ^ k / M := by
      push_cast
      field_simp
    rw [hh]
    apply (div_le_iff₀ hMp).mpr
    linarith
  linarith [hdelay t ht]

private lemma first_zero (f : ℝ → ℝ) (hf : Continuous f) {ε D T₀ : ℝ} (hε : 0 < ε)
    (hD : ε ≤ D) (hpos : ∀ t, 0 < t → t ≤ D → 0 < f t)
    (hT₀ : ε ≤ T₀) (hzero : f T₀ = 0) :
    ∃ T, D < T ∧ T ≤ T₀ ∧ f T = 0 ∧ ∀ t, 0 < t → t < T → 0 < f t := by
  let S : Set ℝ := Icc ε T₀ ∩ {t | f t = 0}
  have hS : IsClosed S := isClosed_Icc.inter (isClosed_eq hf continuous_const)
  have hne : S.Nonempty := ⟨T₀, ⟨hT₀, le_rfl⟩, hzero⟩
  have hb : BddBelow S := ⟨ε, fun x hx ↦ hx.1.1⟩
  let T := sInf S
  have hT : T ∈ S := hS.csInf_mem hne hb
  have hDT : D < T := by
    by_contra! h
    have hh := hpos T (by linarith [hT.1.1]) h
    exact (ne_of_gt hh) hT.2
  refine ⟨T, hDT, hT.1.2, hT.2, fun t ht htT ↦ ?_⟩
  by_cases htd : t ≤ D
  · exact hpos t ht htd
  by_contra! hnon
  have ht1 : ε ≤ t := by linarith
  have h1 : 0 < f ε := hpos ε hε hD
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' ht1 hf.continuousOn
    (show 0 ∈ Icc (f t) (f ε) from ⟨hnon, h1.le⟩)
  have hxS : x ∈ S := ⟨⟨hx.1, hx.2.trans (htT.le.trans hT.1.2)⟩, hfx⟩
  exact (not_lt_of_ge (csInf_le hb hxS)) (hx.2.trans_lt htT)

private lemma witness (k : ℕ) :
    ∃ a w : Fin (length k + 1) → ℝ,
      (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ i, 0 < w i) ∧ a 0 = 1 ∧ w 0 = 1 ∧
      ∃ T : ℝ, (2 : ℝ) ^ k < T ∧ sineSum a w T = 0 ∧
        ∀ t : ℝ, 0 < t → t < T → 0 < sineSum a w t := by
  obtain ⟨M, hM, b, hb, hdelay⟩ := rounded_delay k
  let e : Fin (length k) ≃ Terms k := finProdFinEquiv.symm
  let a : Fin (length k + 1) → ℝ := Fin.cons 1 fun _ ↦ 64 / (copies k : ℝ)
  let w : Fin (length k + 1) → ℝ := Fin.cons 1 fun i ↦ (b (e i) : ℝ) / M
  have hMp : 0 < (M : ℝ) := by exact_mod_cast hM
  have ha (i : Fin (length k + 1)) : 0 ≤ a i ∧ a i ≤ 1 := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [a]
    · change 0 ≤ 64 / (copies k : ℝ) ∧ 64 / (copies k : ℝ) ≤ 1
      have h : 0 < (copies k : ℝ) := by exact_mod_cast copies_pos k
      exact ⟨div_nonneg (by norm_num) h.le, (div_le_one h).mpr (copies_large k)⟩
  have hw (i : Fin (length k + 1)) : 0 < w i ∧ w i ≤ 2 := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · norm_num [w]
    · change 0 < (b (e j) : ℝ) / M ∧ (b (e j) : ℝ) / M ≤ 2
      exact ⟨div_pos (by exact_mod_cast (hb (e j)).1) hMp,
        (div_le_iff₀ hMp).mpr (by exact_mod_cast (hb (e j)).2)⟩
  have hsum (t : ℝ) : sineSum a w t =
      sin t + 64 / (copies k : ℝ) * ∑ i : Terms k, sin ((b i : ℝ) / M * t) := by
    unfold sineSum
    rw [Fin.sum_univ_succ]
    simp only [a, w, Fin.cons_zero, Fin.cons_succ, one_mul]
    rw [← Finset.mul_sum]
    congr 2
    exact e.sum_comp (fun i ↦ sin ((b i : ℝ) / M * t))
  have hpos (t : ℝ) (ht : 0 < t) (htD : t ≤ (2 : ℝ) ^ k) : 0 < sineSum a w t := by
    by_cases ht1 : 1 ≤ t
    · rw [hsum]
      linarith [hdelay t ⟨ht1, htD⟩, neg_one_le_sin t]
    rw [hsum]
    have hf : 0 ≤ ∑ i : Terms k, sin ((b i : ℝ) / M * t) := by
      apply Finset.sum_nonneg
      intro i _
      have hw' : (b i : ℝ) / M ≤ 2 := (div_le_iff₀ hMp).mpr (by exact_mod_cast (hb i).2)
      have hwp : 0 ≤ (b i : ℝ) / M := by positivity
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hw' ht.le, Real.pi_gt_three]
    exact add_pos_of_pos_of_nonneg
      (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_gt_three]))
      (mul_nonneg (by positivity) hf)
  let T₀ : ℝ := (M : ℝ) * (2 * Real.pi)
  have hT₀ : 1 ≤ T₀ := by
    have hh : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hM.ne')
    dsimp [T₀]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ Real.pi by positivity), Real.pi_gt_three]
  have hz : sineSum a w T₀ = 0 := by
    rw [hsum]
    have he (n : ℕ) : sin (n * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 n
    have hscale (i : Terms k) : ((b i : ℝ) / M) * T₀ = (b i : ℝ) * (2 * Real.pi) := by
      dsimp [T₀]
      field_simp
    simp only [T₀, he, hscale, Finset.sum_const_zero, mul_zero, add_zero]
  have hc : Continuous (sineSum a w) := by unfold sineSum; fun_prop
  obtain ⟨T, hT, _, hzT, hp⟩ := first_zero (sineSum a w) hc zero_lt_one (one_le_pow₀ (by norm_num)) hpos hT₀ hz
  exact ⟨a, w, ha, fun i ↦ (hw i).1, rfl, rfl, T, hT, hzT, hp⟩

set_option maxRecDepth 4000 in
private lemma length_growth (C : ℝ) (hC : 0 < C) (d N : ℕ) :
    ∃ k : ℕ, N ≤ length k + 1 ∧ C * ((length k : ℝ) + 1) ^ d < (2 : ℝ) ^ k := by
  let c : ℝ := C * (1048577 : ℝ) ^ d
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (3 * d) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ (by norm_num)
  have hp : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (3 * d) / (2 : ℝ) ^ k < 1 / c :=
    (tendsto_order.mp ht).2 _ (by positivity)
  obtain ⟨k, hk, hbound⟩ := ((eventually_ge_atTop (N + 1)).and hp).exists
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hn : N ≤ length k + 1 := by
    unfold length copies
    have h₁ : 1 ≤ 131072 * (k + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h₂ := Nat.mul_le_mul_left (k + 1) h₁
    omega
  have hsize : (length k : ℝ) + 1 ≤ 1048577 * (k : ℝ) ^ 3 := by
    have h₁ : ((k : ℝ) + 1) ^ 3 ≤ (2 * (k : ℝ)) ^ 3 := by gcongr; linarith
    have h₂ : 1 ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
    push_cast [length, copies]
    nlinarith [show 131072 * ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 =
      131072 * ((k : ℝ) + 1) ^ 3 by ring]
  have hlim : c * (k : ℝ) ^ (3 * d) < (2 : ℝ) ^ k := by
    have hh := (div_lt_iff₀ (show 0 < (2 : ℝ) ^ k by positivity)).mp hbound
    have hh' := mul_lt_mul_of_pos_left hh hc
    have he : c * (1 / c * (2 : ℝ) ^ k) = (2 : ℝ) ^ k := by field_simp
    exact hh'.trans_le he.le
  refine ⟨k, hn, ?_⟩
  calc
    C * ((length k : ℝ) + 1) ^ d ≤ C * (1048577 * (k : ℝ) ^ 3) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (Nat.cast_nonneg (length k)) zero_le_one) hsize d) hC.le
    _ = c * (k : ℝ) ^ (3 * d) := by rw [mul_pow, pow_mul, ← mul_assoc]
    _ < _ := hlim


-- Triangular integrals and their dyadic sum give a uniform upper bound.
private noncomputable def cosWindow (c : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, (1-u)*cos (c*u)
private noncomputable def sinWindow (c : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, (1-u)*sin (c*u)

private theorem cosWindow_zero : cosWindow 0 = 1/2 := by
  unfold cosWindow
  simp only [zero_mul, cos_zero, mul_one]
  have d (u : ℝ) : HasDerivAt (fun x : ℝ => x - x^2/2) (1-u) u := by
    convert (hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 2) using 1 <;>
      first | rfl | norm_num [id]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private theorem cosWindow_eval {c : ℝ} (hc : c ≠ 0) :
    cosWindow c = (1-cos c)/c^2 := by
  have d (u : ℝ) : HasDerivAt (fun x : ℝ => (1-x)*sin (c*x)/c - cos (c*x)/c^2)
      ((1-u)*cos (c*u)) u := by
    have hl := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)
    have hu := (hasDerivAt_id u).const_mul c
    have hs := (hasDerivAt_sin (c*u)).comp u hu
    have hk := (hasDerivAt_cos (c*u)).comp u hu
    convert ((hl.mul hs).div_const c).sub (hk.div_const (c^2)) using 1 <;>
      first | rfl | (simp only [id_eq, zero_sub, mul_one, Function.comp_apply, Pi.sub_apply]
                     <;> field_simp <;> ring)
  rw [cosWindow, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [sub_div]
  ring

private theorem sinWindow_eval {c : ℝ} (hc : c ≠ 0) :
    sinWindow c = 1/c - sin c/c^2 := by
  have d (u : ℝ) : HasDerivAt (fun x : ℝ => -(1-x)*cos (c*x)/c - sin (c*x)/c^2)
      ((1-u)*sin (c*u)) u := by
    have hl := ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).neg
    have hu := (hasDerivAt_id u).const_mul c
    have hs := (hasDerivAt_sin (c*u)).comp u hu
    have hk := (hasDerivAt_cos (c*u)).comp u hu
    convert ((hl.mul hk).div_const c).sub (hs.div_const (c^2)) using 1 <;>
      first | rfl | (simp only [id_eq, zero_sub, neg_neg, mul_one, Function.comp_apply,
                                Pi.sub_apply, Pi.neg_apply] <;> field_simp <;> ring)
  rw [sinWindow, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

private theorem cosWindow_nonneg (c : ℝ) : 0 ≤ cosWindow c := by
  rcases eq_or_ne c 0 with rfl|h
  · rw [cosWindow_zero]
    norm_num
  · rw [cosWindow_eval h]
    exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

private theorem cosWindow_le {c L : ℝ} (hL : 0 < L) (hc : L ≤ c) :
    cosWindow c ≤ 2/L^2 := by
  rw [cosWindow_eval (hL.trans_le hc).ne']
  have hcp := hL.trans_le hc
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hl : L^2 ≤ c^2 := by gcongr
  calc
    (1-cos c)*L^2 ≤ 2*L^2 :=
      mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos c]) (sq_nonneg _)
    _ ≤ _ := by linarith

private theorem sinWindow_small {x : ℝ} (hx : 0 ≤ x) : sinWindow x ≤ x := by
  rw [sinWindow]
  have hint : IntervalIntegrable (fun u : ℝ => (1-u)*sin (x*u)) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => (1-u)*sin (x*u))).intervalIntegrable _ _
  calc
    _ ≤ ∫ _u in (0 : ℝ)..1, x := by
      apply intervalIntegral.integral_mono_on zero_le_one hint (continuous_const.intervalIntegrable _ _)
      intro u hu
      have hs := Real.sin_le (mul_nonneg hx hu.1)
      calc
        _ ≤ (1-u)*(x*u) := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu.2)
        _ ≤ (1-u)*x := mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_left hu.2 hx) (sub_nonneg.mpr hu.2)
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (show 1-u ≤ 1 by linarith [hu.1]) hx
    _ = x := by simp

private theorem sinWindow_large {x : ℝ} (hx : 0 < x) : sinWindow x ≤ 2/x := by
  rw [sinWindow_eval hx.ne']
  have hl : -x ≤ sin x := by
    have hh := Real.abs_sin_le_abs (x := x)
    rw [abs_of_pos hx] at hh
    exact (abs_le.mp hh).1
  calc
    _ ≤ 1/x - (-x)/x^2 :=
      sub_le_sub_left (div_le_div_of_nonneg_right hl (sq_nonneg _)) _
    _ = _ := by field_simp; ring

private noncomputable def potential (x : ℝ) : ℝ :=
  if x ≤ 1 then 8-x else 4/x

private theorem potential_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ potential x := by
  unfold potential
  split
  · linarith
  · positivity

private theorem potential_le {x : ℝ} (hx : 0 < x) : potential x ≤ 8 := by
  unfold potential
  split
  · linarith
  · apply (div_le_iff₀ hx).mpr
    linarith

private theorem potential_diff {x : ℝ} (hx : 0 < x) :
    sinWindow x ≤ potential x - potential (2*x) := by
  unfold potential
  split
  · rename_i h₁
    by_cases h₂ : 2*x ≤ 1
    · rw [if_pos h₂]
      linarith [sinWindow_small hx.le]
    · rw [if_neg h₂]
      have h₃ : 4/(2*x) ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith [sinWindow_small hx.le]
  · rename_i h₁
    rw [if_neg (by linarith)]
    have h : 4/x-4/(2*x) = 2/x := by field_simp; ring
    rw [h]
    exact sinWindow_large hx

private noncomputable def totalWindow {n : ℕ} (a w : Fin n → ℝ) (L : ℝ) : ℝ :=
  ∑ i, a i * sinWindow (w i * L)

private theorem totalWindow_integral {n : ℕ} (a w : Fin n → ℝ) (L : ℝ) :
    totalWindow a w L = ∫ u in (0 : ℝ)..1, (1-u)*sineSum a w (L*u) := by
  unfold totalWindow sineSum
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)]
  apply Finset.sum_congr rfl
  intro i _
  rw [sinWindow, ← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  rw [← mul_assoc (w i) L u, mul_left_comm]

private theorem product_window (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, 2*((1-u)*sin (a*u)*sin (b*u))) =
      cosWindow (a-b) - cosWindow (a+b) := by
  have eq (u : ℝ) : 2*((1-u)*sin (a*u)*sin (b*u)) =
      (1-u)*cos ((a-b)*u) - (1-u)*cos ((a+b)*u) := by
    rw [sub_mul a b u, add_mul a b u, cos_sub, cos_add]
    ring
  simp only [eq, cosWindow]
  rw [intervalIntegral.integral_sub] <;> apply Continuous.intervalIntegrable <;> fun_prop

private theorem window_lower {m : ℕ} (a w : Fin (m+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hw : ∀ i, 0 < w i)
    (ha0 : a 0 = 1) (hw0 : w 0 = 1) {L : ℝ}
    (hL : 4*((m : ℝ)+1) ≤ L) (hp : ∀ t ∈ Icc 0 L, 0 ≤ sineSum a w t) :
    1/8 ≤ totalWindow a w L := by
  let n : ℝ := (m : ℝ)+1
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hLp : 0 < L := by linarith
  have hsum : (∫ u in (0 : ℝ)..1, 2*((1-u)*sineSum a w (L*u)*sin (L*u))) =
      ∑ i, a i * (cosWindow ((w i-1)*L) - cosWindow ((w i+1)*L)) := by
    have he (u : ℝ) :
        2*((1-u)*sineSum a w (L*u)*sin (L*u)) =
          ∑ i, a i * (2*((1-u)*sin ((w i*L)*u)*sin (L*u))) := by
      simp only [sineSum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc (w i) L u]
      ring
    simp only [he]
    rw [intervalIntegral.integral_finsetSum (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, product_window]
    simp only [sub_mul, add_mul, one_mul]
  have hdiff : (1/2 : ℝ) - n*(2/L^2) ≤
      ∑ i, a i * (cosWindow ((w i-1)*L) - cosWindow ((w i+1)*L)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hneg : (∑ i, a i*cosWindow ((w i+1)*L)) ≤ n*(2/L^2) := by
      calc
        _ ≤ ∑ _i : Fin (m+1), 2/L^2 := by
          apply Finset.sum_le_sum
          intro i _
          have hl : L ≤ (w i+1)*L := by nlinarith [hw i]
          exact (mul_le_mul_of_nonneg_right (ha i).2 (cosWindow_nonneg _)).trans
            (by simpa using cosWindow_le hLp hl)
        _ = _ := by simp [n, nsmul_eq_mul]
    have hpos : (1/2 : ℝ) ≤ ∑ i, a i*cosWindow ((w i-1)*L) := by
      have hh := Finset.single_le_sum
        (f := fun i : Fin (m+1) => a i*cosWindow ((w i-1)*L))
        (fun i _ => mul_nonneg (ha i).1 (cosWindow_nonneg _)) (Finset.mem_univ 0)
      simpa [ha0, hw0, cosWindow_zero] using hh
    linarith
  have hint : (∫ u in (0 : ℝ)..1, 2*((1-u)*sineSum a w (L*u)*sin (L*u))) ≤
      (∫ u in (0 : ℝ)..1, 2*((1-u)*sineSum a w (L*u))) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply Continuous.intervalIntegrable
      unfold sineSum
      fun_prop
    · apply Continuous.intervalIntegrable
      unfold sineSum
      fun_prop
    · intro u hu
      have h := hp (L*u) ⟨mul_nonneg hLp.le hu.1, by
        simpa using mul_le_mul_of_nonneg_left hu.2 hLp.le⟩
      have hwgt := mul_nonneg (sub_nonneg.mpr hu.2) h
      have hh := mul_le_mul_of_nonneg_left (sin_le_one (L*u)) hwgt
      linarith
  rw [hsum, intervalIntegral.integral_const_mul, ← totalWindow_integral] at hint
  have hLsq : 8*n ≤ L^2 := by
    have hsq : (4*n)^2 ≤ L^2 := by gcongr
    nlinarith [mul_nonneg (show 0 ≤ n-1 by linarith) (show 0 ≤ n by linarith)]
  have h₈ : n*(2/L^2) ≤ 1/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  linarith

private noncomputable def totalPotential {n : ℕ} (a w : Fin n → ℝ) (L : ℝ) : ℝ :=
  ∑ i, a i * potential (w i * L)

private theorem potential_step {n : ℕ} (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 < w i) {L : ℝ} (hL : 0 < L) :
    totalWindow a w L ≤ totalPotential a w L - totalPotential a w (L*2) := by
  unfold totalWindow totalPotential
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, ← mul_assoc]
  rw [mul_comm (w i * L) 2]
  exact mul_le_mul_of_nonneg_left (potential_diff (mul_pos (hw i) hL)) (ha i)

private theorem potential_telescope {n : ℕ} (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 < w i) {L : ℝ} (hL : 0 < L) (K : ℕ)
    (hk : ∀ j < K, 1/8 ≤ totalWindow a w (L*2^j)) :
    (K : ℝ)/8 ≤ totalPotential a w L - totalPotential a w (L*2^K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have ha' := ih (fun j hj => hk j (by omega))
    have hk' := hk K (Nat.lt_succ_self _)
    have hp := potential_step a w ha hw (show 0 < L*2^K by positivity)
    rw [pow_succ, ← mul_assoc]
    push_cast
    linarith

private theorem upper_nonpositive {m : ℕ} (a w : Fin (m+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hw : ∀ i, 0 < w i) (ha0 : a 0 = 1) (hw0 : w 0 = 1) :
    ∃ t ∈ Ioc 0 (4*((m : ℝ)+1) * 2^(64*(m+1))), sineSum a w t ≤ 0 := by
  let L : ℝ := 4*((m : ℝ)+1)
  let K : ℕ := 64*(m+1)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hwin (j : ℕ) : L ≤ L*2^j := by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hL.le
  by_contra! h
  have htotal := potential_telescope a w (fun i => (ha i).1) hw hL K (fun j hj => ?_)
  · have hlower : 0 ≤ totalPotential a w (L*2^K) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (ha i).1 (potential_nonneg (mul_pos (hw i) (by positivity))))
    have hupper : totalPotential a w L ≤ 8*((m : ℝ)+1) := by
      calc
        _ ≤ ∑ _i : Fin (m+1), (8 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hp := potential_nonneg (mul_pos (hw i) hL)
          exact (mul_le_mul_of_nonneg_right (ha i).2 hp).trans
            (by simpa using potential_le (mul_pos (hw i) hL))
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
    dsimp [K] at htotal
    push_cast at htotal
    linarith
  · apply window_lower a w ha hw ha0 hw0 (hwin j)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl|hp
    · simp [sineSum]
    · have hu : t ≤ L*2^(64*(m+1)) := ht.2.trans (by
        have hj' : j ≤ 64*(m+1) := by dsimp [K] at hj; omega
        gcongr <;> norm_num)
      exact (h t ⟨hp,hu⟩).le

private theorem positive_near_zero {m : ℕ} (a w : Fin (m+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hw : ∀ i, 0 < w i) (ha0 : a 0 = 1) (hw0 : w 0 = 1) :
    ∃ ε > 0, ∀ t, 0 < t → t ≤ ε → 0 < sineSum a w t := by
  let B : ℝ := 1 + ∑ i, w i
  have hBn : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => (hw i).le)
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨1/B, by positivity, fun t ht hε => ?_⟩
  have hbound (i : Fin (m+1)) : w i * t ≤ 1 := by
    have hi : w i ≤ B := by
      dsimp [B]
      linarith [Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ i)]
    have := mul_le_mul_of_nonneg_right hi ht.le
    have hBt := (le_div_iff₀ hB).mp hε
    nlinarith
  unfold sineSum
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (ha i).1
      (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (hw i).le ht.le)
        ((hbound i).trans (by linarith [pi_gt_three])))
  · refine ⟨0,Finset.mem_univ _,?_⟩
    rw [ha0, hw0, one_mul, one_mul]
    exact sin_pos_of_pos_of_lt_pi ht (lt_of_le_of_lt (by simpa [hw0] using hbound 0)
      (by linarith [pi_gt_three]))

private theorem upper_first_zero {m : ℕ} (a w : Fin (m+1) → ℝ) (ha : Admissible a w) :
    ∃ T : ℝ, T ≤ 4*((m : ℝ)+1) * 2^(64*(m+1)) ∧ FirstPositiveZero a w T := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ha
  obtain ⟨u,hu,hu₀⟩ := upper_nonpositive a w h₀ h₁ h₂ h₃
  obtain ⟨ε,hε,hp⟩ := positive_near_zero a w h₀ h₁ h₂ h₃
  have hlt : ε < u := lt_of_not_ge (fun he => (not_lt_of_ge hu₀) (hp u hu.1 he))
  have hc : Continuous (sineSum a w) := by unfold sineSum; fun_prop
  obtain ⟨v,hv,hv₀⟩ := intermediate_value_Icc' hlt.le hc.continuousOn
    (show 0 ∈ Icc (sineSum a w u) (sineSum a w ε) from ⟨hu₀,(hp ε hε le_rfl).le⟩)
  obtain ⟨T,ht,hTv,hz,hpos⟩ := first_zero (sineSum a w) hc hε le_rfl hp hv.1 hv₀
  exact ⟨T,hTv.trans (hv.2.trans hu.2),hε.trans ht,hz,hpos⟩

private theorem pad {m : ℕ} (a w : Fin (m+1) → ℝ) (ha : Admissible a w) (r : ℕ) :
    ∃ a' w' : Fin (m+r+1) → ℝ, Admissible a' w' ∧ sineSum a' w' = sineSum a w := by
  induction r with
  | zero => exact ⟨a,w,ha,rfl⟩
  | succ r ihr =>
    obtain ⟨a',w',ha',he⟩ := ihr
    let c := Fin.snoc (α := fun _ => ℝ) a' 0
    let v := Fin.snoc (α := fun _ => ℝ) w' 1
    refine ⟨c,v,⟨?_,?_,?_,?_⟩,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        change 0 ≤ c (Fin.last (m+r+1)) ∧ c (Fin.last (m+r+1)) ≤ 1
        simp [c]
      | cast i => simpa [c] using ha'.1 i
    · intro i
      induction i using Fin.lastCases with
      | last =>
        change 0 < v (Fin.last (m+r+1))
        simp [v]
      | cast i => simpa [v] using ha'.2.1 i
    · simpa [c,Fin.snoc_apply_zero] using ha'.2.2.1
    · simpa [v,Fin.snoc_apply_zero] using ha'.2.2.2
    · rw [← he]
      funext t
      change (∑ i : Fin (m+r+1+1), c i * sin (v i*t)) = ∑ i, a' i * sin (w' i*t)
      rw [Fin.sum_univ_castSucc]
      simp [c,v]

private theorem lower_first_zero (k m : ℕ) (hm : 131072*(k+1)^3 ≤ m) :
    ∃ a w : Fin (m+1) → ℝ, Admissible a w ∧
      ∃ T : ℝ, (2 : ℝ)^k < T ∧ FirstPositiveZero a w T := by
  have sz : length k = 131072*(k+1)^3 := by unfold length copies; ring
  have hm' : m = length k + (m - length k) := by omega
  obtain ⟨a,w,ha,hw,ha0,hw0,T,hT,hz,hp⟩ := witness k
  rw [hm']
  obtain ⟨a',w',had,he⟩ := pad a w ⟨ha,hw,ha0,hw0⟩ (m-length k)
  refine ⟨a',w',had,T,hT,?_⟩
  unfold FirstPositiveZero
  rw [he]
  exact ⟨(by positivity : (0 : ℝ) < (2 : ℝ)^k).trans hT,hz,hp⟩

end OMA.SineSampling

open OMA.SineSampling

theorem OMA.solution : type_of% @OMA.S_mo_277967.main := by
  refine ⟨lower_first_zero,fun _ => upper_first_zero,?_⟩
  intro C hC d N
  obtain ⟨k, hk, hCk⟩ := length_growth C hC d N
  obtain ⟨a, w, ha, hw, h₀, h₁, T, hT, hz, hp⟩ := witness k
  exact ⟨length k, hk, a, w, ⟨ha,hw,h₀,h₁⟩, T, hCk.trans hT,
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ k).trans hT, hz, hp⟩
