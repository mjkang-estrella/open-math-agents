import OMAStatements.S_mo_487307

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_487307.main := by
  letI : MeasurableSpace Bool := ⊥
  have measurableAny (f : Bool → Bool) : Measurable f := by
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · rw [preimage_empty]
      exact MeasurableSet.empty
    · rw [preimage_univ]
      exact MeasurableSet.univ
  let T : Bool ≃ᵐ Bool :=
    { Equiv.boolNot with
      measurable_toFun := measurableAny _
      measurable_invFun := measurableAny _ }
  let μ : Measure Bool := Measure.dirac false
  haveI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have fixed : {ω | T ω = ω} = ∅ := by
    ext b
    change (Bool.not b = b) ↔ b ∈ (∅ : Set Bool)
    cases b <;> decide
  refine ⟨Bool, ⊥, μ, T, ?_, ?_, by rw [fixed]; exact MeasurableSet.empty, by simp [fixed], ?_⟩
  · intro h
    obtain ⟨S, _, hm, hsep⟩ := h.countably_separated.exists_countable_separating
    apply (by decide : true ≠ false)
    apply hsep true (mem_univ _) false (mem_univ _)
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp (hm s hs) with rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩
  · intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · rw [preimage_empty]
    · rw [preimage_univ]
  · have hmem : MemLp (fun _ : Bool => (1 : ℂ)) ∞ μ := memLp_const 1
    let f := hmem.toLp _
    refine ⟨f, ?_, ?_⟩
    · intro h
      have hz : (f : Bool → ℂ) =ᵐ[μ] (fun _ : Bool => 0) := by
        rw [h]
        exact Lp.coeFn_zero ℂ ∞ μ
      have hzero : (fun _ : Bool => (1 : ℂ)) =ᵐ[μ] (fun _ : Bool => 0) :=
        hmem.coeFn_toLp.symm.trans hz
      obtain ⟨_, hno⟩ := hzero.exists
      exact one_ne_zero hno
    · intro g
      obtain ⟨c, hc⟩ := eq_const_of_measurable_bot (Lp.stronglyMeasurable (g : Lp ℂ ∞ μ)).measurable
      filter_upwards with b
      change f b * g b = g (T.symm b) * f b
      rw [congrFun hc b, congrFun hc (T.symm b), mul_comm]
