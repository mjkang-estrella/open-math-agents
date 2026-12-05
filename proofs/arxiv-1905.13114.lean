import OMAStatements.S_arxiv_1905_13114

open OMA.S_arxiv_1905_13114 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_13114.main := by
  intro a b ha hab z hz
  let A := ‖z.1‖ ^ 2
  let B := ‖z.2‖ ^ 2
  let p := 2 * k₁ a b
  let q := 2 * k₂ a b
  let H (s : ℝ) := A * s ^ (-p) + B * s ^ (-q)
  have hlogA : 0 < Real.log ‖a‖ := Real.log_pos ha
  have hlogB : 0 < Real.log ‖b‖ := Real.log_pos (ha.trans_le hab)
  have hp : 0 < p := by unfold p k₁; positivity
  have hq : 0 < q := by unfold q k₂; positivity
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  have hpos : 0 < A ∨ 0 < B := by
    by_contra! h
    apply hz
    apply Prod.ext
    · exact norm_eq_zero.mp (by nlinarith [h.1] : ‖z.1‖ = 0)
    · exact norm_eq_zero.mp (by nlinarith [h.2] : ‖z.2‖ = 0)
  have hanti : StrictAntiOn H (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx
    have h₁ := Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos hp)
    have h₂ := Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos hq)
    rcases hpos with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ h)
        (mul_le_mul_of_nonneg_left h₂.le hB)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le hA)
        (mul_lt_mul_of_pos_left h₂ h)
  have hright : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hlarge : ∃ x : ℝ, 0 < x ∧ 1 < H x := by
    rcases hpos with h | h
    · have ht := Tendsto.const_mul_atTop h
        (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hp))
      obtain ⟨x,hx,hxx⟩ := (hright.and ((tendsto_atTop.1 ht) 2)).exists
      exact ⟨x,hx, by dsimp [H]; linarith [mul_nonneg hB (Real.rpow_nonneg hx.le (-q))]⟩
    · have ht := Tendsto.const_mul_atTop h
        (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hq))
      obtain ⟨x,hx,hxx⟩ := (hright.and ((tendsto_atTop.1 ht) 2)).exists
      exact ⟨x,hx, by dsimp [H]; linarith [mul_nonneg hA (Real.rpow_nonneg hx.le (-p))]⟩
  obtain ⟨x,hx,hxH⟩ := hlarge
  have hzero : Tendsto H atTop (𝓝 0) := by
    simpa [H] using (((tendsto_rpow_neg_atTop hp).const_mul A).add
      ((tendsto_rpow_neg_atTop hq).const_mul B))
  obtain ⟨y,hxy,hyH⟩ := ((eventually_gt_atTop x).and (hzero.eventually_lt_const zero_lt_one)).exists
  have hc : ContinuousOn H (Icc x y) := by
    intro s hs
    have h0 : s ≠ 0 := (hx.trans_le hs.1).ne'
    exact (((Real.continuousAt_rpow_const s (-p) (.inl h0)).const_mul A).add
      ((Real.continuousAt_rpow_const s (-q) (.inl h0)).const_mul B)).continuousWithinAt
  obtain ⟨s,hs,hsH⟩ := intermediate_value_Icc' hxy.le hc (show 1 ∈ Icc (H y) (H x) from ⟨hyH.le,hxH.le⟩)
  have hs0 : 0 < s := hx.trans_le hs.1
  have hdef (t : ℝ) :
      H t = ‖z.1‖ ^ 2 * t ^ (-2 * k₁ a b) + ‖z.2‖ ^ 2 * t ^ (-2 * k₂ a b) := by
    simp only [H,A,B,p,q,neg_mul]
  refine ⟨s, ⟨hs0, (hdef s).symm.trans hsH⟩, ?_⟩
  rintro t ⟨ht,htH⟩
  exact hanti.injOn ht hs0 ((hdef t).trans (htH.trans hsH.symm))
