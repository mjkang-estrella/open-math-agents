import OMAStatements.S_mo_450790

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_450790

private theorem exponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def translate (n : ℤ) : H →ₗᵢ[ℂ] H where
  toFun v := ⟨fun i => v (i + n), by
    apply (memℓp_gen_iff exponent_pos).2
    exact (Equiv.addRight n).summable_iff.2 ((lp.memℓp v).summable exponent_pos)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    rfl
  map_smul' c v := by
    apply lp.ext
    funext i
    rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow exponent_pos, lp.norm_eq_tsum_rpow exponent_pos v]
    change (∑' i : ℤ, ‖v (i + n)‖ ^ (2 : ℝ≥0∞).toReal) ^ _ =
      (∑' i : ℤ, ‖v i‖ ^ (2 : ℝ≥0∞).toReal) ^ _
    exact congrArg (fun x : ℝ => x ^ (1 / (2 : ℝ≥0∞).toReal))
      ((Equiv.addRight n).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal))

private def shift (n : ℤ) : Operators :=
  (translate n).toContinuousLinearMap

@[simp] private theorem shift_apply (n : ℤ) (v : H) (i : ℤ) :
    shift n v i = v (i + n) := rfl

private theorem norm_shift_le (n : ℤ) : ‖shift n‖ ≤ 1 :=
  (translate n).norm_toContinuousLinearMap_le

private def coordinate (i : ℤ) : Operators :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 i)

@[simp] private theorem coordinate_apply (i : ℤ) (v : H) :
    coordinate i v = lp.single 2 i (v i) := rfl

private theorem zero_of_corners (A : Operators)
    (h : ∀ i j, coordinate i * (A * coordinate j) = 0) : A = 0 := by
  have hsingle (j : ℤ) : A (lp.single 2 j (1 : ℂ)) = 0 := by
    apply lp.ext
    funext i
    have hi := congrArg (fun B : Operators => B (lp.single 2 j (1 : ℂ)) i) (h i j)
    simpa [mul_apply_eq_comp] using hi
  apply ContinuousLinearMap.ext
  intro v
  have hv := A.hasSum (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) v)
  have hterm (j : ℤ) : A (lp.single 2 j (v j)) = 0 := by
    rw [← mul_one (v j), ← smul_eq_mul, lp.single_smul, map_smul, hsingle, smul_zero]
  simp only [hterm] at hv
  simpa only [zero_apply] using hv.unique hasSum_zero

private theorem admissible_const (A : Operators) : admissible (fun _ => A) :=
  ⟨stronglyMeasurable_const, ‖A‖, fun _ => le_rfl⟩

private theorem admissible_mul {f g : OperatorFunctions}
    (hf : admissible f) (hg : admissible g) : admissible (f * g) := by
  obtain ⟨hfm, C, hfC⟩ := hf
  obtain ⟨hgm, D, hgD⟩ := hg
  refine ⟨hfm.mul hgm, C * D, fun x => ?_⟩
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hfC x) (hgD x) (norm_nonneg _) ((norm_nonneg _).trans (hfC x)))

private def cut (q : ℚ × ℚ) : OperatorFunctions :=
  (Ioo (q.1 : ℝ) (q.2 : ℝ)).indicator (fun _ => 1)

private theorem admissible_cut (q : ℚ × ℚ) : admissible (cut q) := by
  refine ⟨stronglyMeasurable_const.indicator measurableSet_Ioo, ‖(1 : Operators)‖, ?_⟩
  intro x
  by_cases hx : x ∈ Ioo (q.1 : ℝ) (q.2 : ℝ)
  · simp [cut, hx]
  · simp [cut, hx]

private def level (t s : ℝ) : ℤ :=
  ⌊(|s - t|)⁻¹⌋

private theorem measurable_level (t : ℝ) : Measurable (level t) := by
  exact ((measurable_id.sub_const t).abs.inv).floor

private theorem admissible_shifts {n : ℝ → ℤ} (hn : Measurable n) :
    admissible (fun x => shift (n x)) :=
  ⟨(show StronglyMeasurable (shift : ℤ → Operators) from
       StronglyMeasurable.of_discrete).comp_measurable hn, 1, fun x => norm_shift_le (n x)⟩

private theorem cut_corners (t : ℝ) (i j : ℤ) :
    ∃ q : ℚ × ℚ, cut q t = 1 ∧
      (cut q * ((fun _ => coordinate i) *
        ((fun s => shift (level t s)) * (fun _ => coordinate j))) : OperatorFunctions)
        =ᵐ[probability] 0 := by
  let k : ℤ := max (j - i + 1) 1
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k from lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (le_max_right _ _))
  have hδ : 0 < ((k : ℝ)⁻¹) := inv_pos.mpr hk
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - (k : ℝ)⁻¹ < t by linarith)
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + (k : ℝ)⁻¹ by linarith)
  refine ⟨(a, b), by simp [cut, hat, htb], ?_⟩
  have ht : ∀ᵐ s ∂probability, s ≠ t := by
    rw [ae_iff]
    simp [probability]
  filter_upwards [ht] with s hst
  by_cases hs : s ∈ Ioo (a : ℝ) (b : ℝ)
  · have hd₀ : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    have hd : |s - t| < (k : ℝ)⁻¹ := by
      exact abs_lt.mpr ⟨by linarith [ha, hs.1], by linarith [hb, hs.2]⟩
    have hlarge : (k : ℝ) ≤ (|s - t|)⁻¹ := by
      have h := (inv_lt_inv₀ hδ hd₀).2 hd
      simpa only [inv_inv] using h.le
    have hlev : k ≤ level t s := Int.le_floor.mpr hlarge
    have hki : j - i + 1 ≤ k := le_max_left _ _
    have hne : i + level t s ≠ j := by omega
    simp only [Pi.mul_apply, cut, indicator_of_mem hs, one_mul,
      Pi.zero_apply]
    apply ContinuousLinearMap.ext
    intro v
    simp [Pi.single_eq_of_ne hne]
  · simp [cut, hs]

end OMA.S_mo_450790

open OMA.S_mo_450790

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_450790.main := by
  rintro ⟨lift, hrep, hclass, hmul, hone⟩
  let : IsProbabilityMeasure probability := ⟨by
    simp [probability, Real.volume_Icc]⟩
  have hcoordinates : ∀ᵐ t ∂probability, ∀ i : ℤ,
      lift (fun _ => coordinate i) t = coordinate i :=
    ae_all_iff.mpr fun i => hrep _ (admissible_const (coordinate i))
  have hcuts : ∀ᵐ t ∂probability, ∀ q : ℚ × ℚ, lift (cut q) t = cut q t :=
    ae_all_iff.mpr fun q => hrep _ (admissible_cut q)
  have hzero : ∀ᵐ t ∂probability, lift 0 t = 0 :=
    hrep _ (admissible_const 0)
  obtain ⟨t, htC, htQ, ht0⟩ := (hcoordinates.and (hcuts.and hzero)).exists
  let F : OperatorFunctions := fun s => shift (level t s)
  let G : OperatorFunctions := fun s => shift (-level t s)
  have hF : admissible F := admissible_shifts (measurable_level t)
  have hG : admissible G := admissible_shifts (measurable_level t).neg
  have hfgt : F * G = 1 := by
    funext s
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext i
    simp [F, G, add_assoc]
  have liftZero : lift F t = 0 := by
    apply zero_of_corners
    intro i j
    obtain ⟨q, hqt, hq⟩ := cut_corners t i j
    let P : OperatorFunctions := fun _ => coordinate i
    let Q : OperatorFunctions := fun _ => coordinate j
    have hP : admissible P := admissible_const _
    have hQ : admissible Q := admissible_const _
    have hFQ := admissible_mul hF hQ
    have hPFQ := admissible_mul hP hFQ
    have hcut := admissible_cut q
    have heq := hclass _ _ (admissible_mul hcut hPFQ) (admissible_const 0) hq
    rw [hmul _ _ hcut hPFQ, hmul _ _ hP hFQ, hmul _ _ hF hQ] at heq
    have ht := congrFun heq t
    have hzeroAt : lift (fun _ => (0 : Operators)) t = 0 := ht0
    simpa [P, Q, htQ q, hqt, htC i, htC j, hzeroAt] using ht
  have h := congrFun (hmul _ _ hF hG) t
  rw [hfgt, hone] at h
  have hunit : (1 : Operators) = 0 := by simpa [liftZero] using h
  have hscalar := congrArg (fun A : Operators => A (lp.single 2 (0 : ℤ) (1 : ℂ)) 0) hunit
  simp at hscalar

end
