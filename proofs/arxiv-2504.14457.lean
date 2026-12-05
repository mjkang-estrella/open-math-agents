import OMAStatements.S_arxiv_2504_14457

open OMA.S_arxiv_2504_14457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main := by
  have rp : ∀ q a b : ℝ, -1 < q → ∫ x in a..b, x ^ q = (b ^ (q + 1) - a ^ (q + 1)) / (q + 1) :=
    fun q a b hq => integral_rpow (Or.inl hq)
  have congrII : ∀ {f g : ℝ → ℝ} {a b : ℝ}, IntervalIntegrable f MeasureTheory.volume a b →
      Set.EqOn f g (Set.uIcc a b) → IntervalIntegrable g MeasureTheory.volume a b := by
    intro f g a b hf h
    exact hf.congr (fun x hx => h (Set.uIoc_subset_uIcc hx))
  refine ⟨?_, ?_⟩
  · intro H t hH0 hH1 ht
    rw [rp _ _ _ (by linarith)]
    have e : 2 * H - 1 + 1 = 2 * H := by ring
    rw [e, Real.zero_rpow (by linarith)]
    ring
  · intro H t hH0 hH1 ht
    set p := 2 * H - 2 with hp
    have hp1 : -1 < p := by rw [hp]; linarith
    have hpp : p + 1 ≠ 0 := by linarith
    have hq0 : (0 : ℝ) ≤ p + 1 := by linarith
    -- the two halves of the singular kernel
    have hleft : ∀ s, 0 ≤ s → IntervalIntegrable (fun r : ℝ => |s - r| ^ p) MeasureTheory.volume 0 s ∧
        ∫ r in (0 : ℝ)..s, |s - r| ^ p = s ^ (p + 1) / (p + 1) := by
      intro s hs
      have heq : Set.EqOn (fun r : ℝ => |s - r| ^ p) (fun r => (s - r) ^ p) (Set.uIcc 0 s) := by
        intro r hr
        rw [Set.uIcc_of_le hs] at hr
        simp only
        rw [abs_of_nonneg (by linarith [hr.2])]
      have hii : IntervalIntegrable (fun r : ℝ => (s - r) ^ p) MeasureTheory.volume 0 s := by
        have := (intervalIntegral.intervalIntegrable_rpow' (a := s) (b := 0) hp1).comp_sub_left s
        simpa using this
      refine ⟨congrII hii (fun r hr => (heq hr).symm), ?_⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_left
        (fun x => x ^ p), sub_self, sub_zero, rp _ _ _ hp1, Real.zero_rpow hpp, sub_zero]
    have hright : ∀ s t, s ≤ t → IntervalIntegrable (fun r : ℝ => |s - r| ^ p) MeasureTheory.volume s t ∧
        ∫ r in s..t, |s - r| ^ p = (t - s) ^ (p + 1) / (p + 1) := by
      intro s t hst
      have heq : Set.EqOn (fun r : ℝ => |s - r| ^ p) (fun r => (r - s) ^ p) (Set.uIcc s t) := by
        intro r hr
        rw [Set.uIcc_of_le hst] at hr
        simp only
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]
      have hii : IntervalIntegrable (fun r : ℝ => (r - s) ^ p) MeasureTheory.volume s t := by
        have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - s) hp1).comp_sub_right s
        simpa using this
      refine ⟨congrII hii (fun r hr => (heq hr).symm), ?_⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_right
        (fun x => x ^ p), sub_self, rp _ _ _ hp1, Real.zero_rpow hpp, sub_zero]
    have hG : ∀ s, ∫ r in s..t, (r - s) ^ p = (t - s) ^ (p + 1) / (p + 1) := by
      intro s
      rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ p), sub_self, rp _ _ _ hp1,
        Real.zero_rpow hpp, sub_zero]
    have hF : ∀ s ∈ Set.uIcc 0 t, ∫ r in (0 : ℝ)..t, |s - r| ^ p =
        s ^ (p + 1) / (p + 1) + (t - s) ^ (p + 1) / (p + 1) := by
      intro s hs
      rw [Set.uIcc_of_le ht.le] at hs
      rw [← intervalIntegral.integral_add_adjacent_intervals (hleft s hs.1).1 (hright s t hs.2).1,
        (hleft s hs.1).2, (hright s t hs.2).2]
    have hcont1 : Continuous (fun s : ℝ => s ^ (p + 1)) := Real.continuous_rpow_const hq0
    have hcont2 : Continuous (fun s : ℝ => (t - s) ^ (p + 1)) :=
      (Real.continuous_rpow_const hq0).comp (continuous_const.sub continuous_id)
    have hI1 : ∫ s in (0 : ℝ)..t, s ^ (p + 1) = t ^ (p + 2) / (p + 2) := by
      rw [rp _ _ _ (by linarith), Real.zero_rpow (by linarith), sub_zero]
      ring_nf
    have hI2 : ∫ s in (0 : ℝ)..t, (t - s) ^ (p + 1) = t ^ (p + 2) / (p + 2) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (p + 1)), sub_self, sub_zero, hI1]
    have hsum : ∫ s in (0 : ℝ)..t, (s ^ (p + 1) / (p + 1) + (t - s) ^ (p + 1) / (p + 1)) =
        2 * (t ^ (p + 2) / (p + 2)) / (p + 1) := by
      rw [intervalIntegral.integral_add ((hcont1.div_const _).intervalIntegrable _ _)
        ((hcont2.div_const _).intervalIntegrable _ _), intervalIntegral.integral_div,
        intervalIntegral.integral_div, hI1, hI2]
      ring
    have hp2 : p + 2 = 2 * H := by rw [hp]; ring
    have hH : H ≠ 0 := by linarith
    have h2H1 : 2 * H - 1 ≠ 0 := by linarith
    refine ⟨fun s hs => ?_, ?_, ?_⟩
    · rw [Set.mem_Icc] at hs
      exact (hleft s hs.1).1.trans (hright s t hs.2).1
    · rw [intervalIntegral.integral_congr hF, hsum]
      simp_rw [hG]
      rw [intervalIntegral.integral_div, hI2]
      ring
    · simp_rw [hG]
      rw [intervalIntegral.integral_div, hI2, hp2]
      have : p + 1 = 2 * H - 1 := by rw [hp]; ring
      rw [this]
      field_simp
