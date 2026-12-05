import OMAStatements.S_mo_96420

open scoped ENNReal

open OMA.S_mo_96420 in
theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  have hpos (a : ℝ≥0∞) : PositiveInValueQuantale a ↔ 0 < a := by
    constructor
    · intro h
      by_contra! ha
      have ha0 : a = 0 := le_antisymm ha bot_le
      subst a
      have he : sInf (Set.Ioi (0 : ℝ≥0∞)) = 0 := by
        apply le_antisymm _ bot_le
        by_contra! hh
        obtain ⟨b, hb, hb'⟩ := exists_between hh
        exact (not_lt_of_ge (sInf_le (show b ∈ Set.Ioi 0 from hb))) hb'
      obtain ⟨b, hb, hba⟩ := h _ he
      exact not_lt_of_ge hba hb
    · intro ha S hS
      by_contra! hn
      have he : a ≤ sInf S := le_sInf fun b hb => (hn b hb).le
      rw [hS] at he
      exact (not_lt_of_ge he) ha
  refine ⟨ℝ≥0∞, inferInstance, inferInstance, rfl, zero_ne_one,
    (hpos _).2 (by simp), ?_, ?_⟩
  · intro a b ha hb
    exact (hpos _).2 (lt_inf_iff.mpr ⟨(hpos _).1 ha, (hpos _).1 hb⟩)
  · intro a S
    constructor
    · rw [sInf_eq_iInf, ENNReal.add_iInf₂]
    · simp_rw [sSup_eq_iSup, ENNReal.mul_iSup]
