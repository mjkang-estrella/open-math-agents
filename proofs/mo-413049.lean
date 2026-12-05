import OMAStatements.S_mo_413049

open Set OMA.S_mo_413049 in
theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g hG hD hc hsub hf hg hbound
  let gap := modulusGap f g
  let S := gap '' frontier D
  have hnon (z) (hz : z ∈ frontier D) : 0 < gap z := sub_pos.mpr (hbound z hz)
  have hnn : ∀ t ∈ S, 0 ≤ t := by rintro _ ⟨z,hz,rfl⟩; exact (hnon z hz).le
  have hmin := Real.sInf_nonneg hnn
  have hcont : ContinuousOn gap (closure D) :=
    ((hf.continuousOn.mono hsub).norm).sub ((hg.continuousOn.mono hsub).norm)
  refine ⟨hc.of_isClosed_subset (isClosed_closure.isClosed_le hcont continuousOn_const) (fun z hz => hz.1), ?_, ?_⟩
  · intro z hz
    change z ∈ closure D ∧ gap z ≤ sInf S / 2 at hz
    by_contra h
    have hb : z ∈ frontier D := by simpa [frontier, hD.interior_eq] using And.intro hz.1 h
    have hi := csInf_le (show BddBelow S from ⟨0, hnn⟩) (show gap z ∈ S from ⟨z,hb,rfl⟩)
    linarith [hnon z hb, hz.2]
  · intro z hz hzero
    refine ⟨subset_closure hz, ?_⟩
    have he : f z = -g z := eq_neg_of_add_eq_zero_left hzero
    change ‖f z‖ - ‖g z‖ ≤ sInf S / 2
    simpa [he] using (show (0:ℝ) ≤ sInf S / 2 by linarith) 
