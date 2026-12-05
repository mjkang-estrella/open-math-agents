import OMAStatements.S_mo_372927

open MeasureTheory Set Filter OMA.S_mo_372927
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372927.main) := by
  intro h
  let ν : Measure Bool := Measure.dirac false + (∞ : ℝ≥0∞) • Measure.dirac true
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hf : Measurable f := by
    intro s hs
    trivial
  have hn (b : Bool) : 0 ≤ f b := by cases b <;> simp [f]
  have hInf {s : Set Bool} (hs : true ∈ s) : ν s = ∞ := by
    simp [ν, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem hs]
  have hnew : IsNewIntegral ν f 0 := by
    intro U hU
    refine ⟨{{false}}, ?_, ?_⟩
    · refine ⟨countable_singleton _, ?_, ?_, ?_⟩
      · rintro A hA
        have he : A = {false} := mem_singleton_iff.mp hA
        subst A
        exact ⟨⟨measurableSet_singleton _, by simp [ν, Measure.add_apply, Measure.smul_apply]⟩,
          singleton_nonempty _⟩
      · intro A hA B hB hAB
        exact (hAB ((mem_singleton_iff.mp hA).trans (mem_singleton_iff.mp hB).symm)).elim
      · simp [FinMeas, ν, Measure.add_apply, Measure.smul_apply]
    · intro B hB _ b hb
      refine ⟨0, mem_of_mem_nhds hU, ?_⟩
      have hz (C : B) : f (b C) * (ν (C : Set Bool)).toReal = 0 := by
        have hne : b C ≠ true := by
          intro he
          exact (hB.2.1 C C.property).1.2 (hInf (he ▸ hb C))
        have hfalse : b C = false := by cases hbc : b C <;> simp_all
        simp [f, hfalse]
      simpa only [hz] using (hasSum_zero : HasSum (fun _ : B => (0 : ℝ)) 0)
  have hi := (h Bool ν f hf hn).2 ⟨0, hnew⟩
  have hj : Integrable f ((∞ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_add_measure.mp hi).2
  have hfinite := hj.2
  rw [HasFiniteIntegral, lintegral_smul_measure, lintegral_dirac] at hfinite
  simp [f] at hfinite
