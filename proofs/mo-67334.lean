import OMAStatements.S_mo_67334

open OMA.S_mo_67334 in
theorem OMA.solution : type_of% @OMA.S_mo_67334.main := by
  refine ⟨by decide, by unfold CoversPairs; decide, fun F hF hcov => ?_, by unfold CoversPairs; decide⟩
  classical
  -- every point lies in at least two blocks
  have htwo : ∀ x ∈ V, 2 ≤ (F.filter (fun b => x ∈ b)).card := by
    intro x hx
    have hsub : V.erase x ⊆ (F.filter (fun b => x ∈ b)).biUnion (fun b => b.erase x) := by
      intro y hy
      rw [Finset.mem_erase] at hy
      obtain ⟨b, hb, hxb, hyb⟩ := hcov x hx y hy.2 (Ne.symm hy.1)
      rw [Finset.mem_biUnion]
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩, Finset.mem_erase.mpr ⟨hy.1, hyb⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ b ∈ F.filter (fun b => x ∈ b), (b.erase x).card =
        ∑ b ∈ F.filter (fun b => x ∈ b), 4 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_filter] at hb
      rw [Finset.card_erase_of_mem hb.2, (hF b hb.1).1]
    rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx] at h1
    have hV : V.card = 8 := by decide
    omega
  -- double counting incidences
  have hcount : ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card = ∑ b ∈ F, b.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hF b hb).2]
  have hsum5 : ∑ b ∈ F, b.card = 5 * F.card := by
    rw [Finset.sum_congr rfl (fun b hb => (hF b hb).1), Finset.sum_const, smul_eq_mul, mul_comm]
  have hge : 2 * V.card ≤ ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum htwo
  have hV : V.card = 8 := by decide
  omega
