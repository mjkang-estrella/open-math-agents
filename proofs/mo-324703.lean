import OMAStatements.S_mo_324703

open OMA.S_mo_324703 MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_324703.main := by
  classical
  intro X Y _ _ _ _ n m _ _ x y γ
  let S := (sampleValues x) ×ˢ (sampleValues y)
  have hzero {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
      {k : ℕ} (z : Fin k → A) : empirical z ((sampleValues z : Set A)ᶜ) = 0 := by
    have hm (i : Fin k) : z i ∈ sampleValues z := by simp [sampleValues]
    simp [empirical, Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply, hm]
  have hmap {A : Type} [MeasurableSpace A] (f : X × Y → A) (hf : Measurable f)
      (w : X × Y → ℝ≥0∞) :
      (∑ z ∈ S, w z • Measure.dirac z).map f = ∑ z ∈ S, w z • Measure.dirac (f z) := by
    rw [Measure.map_finset_sum hf.aemeasurable]
    simp_rw [Measure.map_smul, Measure.map_dirac' hf]
  constructor
  · rintro ⟨hx, hy⟩
    have hX : γ (Prod.fst ⁻¹' ((sampleValues x : Set X)ᶜ)) = 0 := by
      rw [← Measure.map_apply measurable_fst (sampleValues x).finite_toSet.measurableSet.compl,
        hx, hzero]
    have hY : γ (Prod.snd ⁻¹' ((sampleValues y : Set Y)ᶜ)) = 0 := by
      rw [← Measure.map_apply measurable_snd (sampleValues y).finite_toSet.measurableSet.compl,
        hy, hzero]
    have hcompl : γ ((S : Set (X × Y))ᶜ) = 0 := by
      rw [show ((S : Set (X × Y))ᶜ) =
        Prod.fst ⁻¹' ((sampleValues x : Set X)ᶜ) ∪ Prod.snd ⁻¹' ((sampleValues y : Set Y)ᶜ) by
          ext z
          simp [S]
          tauto]
      exact measure_union_null hX hY
    have hr : γ.restrict (S : Set (X × Y)) = γ :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hcompl)
    have hS : (⋃ z ∈ S, ({z} : Set (X × Y))) = (S : Set (X × Y)) := by ext z; simp
    let w : X × Y → ℝ≥0∞ := fun z => γ {z}
    have hγ : γ = ∑ z ∈ S, w z • Measure.dirac z := calc
      _ = γ.restrict (S : Set (X × Y)) := hr.symm
      _ = Measure.sum (fun z : S => γ.restrict {z.val}) := by
        rw [← hS]
        exact Measure.restrict_biUnion_finset
          (fun _ _ _ _ h => Set.disjoint_singleton.mpr h) (fun _ => measurableSet_singleton _)
      _ = _ := by rw [Measure.sum_fintype, ← Finset.sum_attach S]; simp [Measure.restrict_singleton, w]
    refine ⟨w, hγ, ?_, ?_⟩
    · rwa [hγ, hmap Prod.fst measurable_fst] at hx
    · rwa [hγ, hmap Prod.snd measurable_snd] at hy
  · rintro ⟨w, hγ, hx, hy⟩
    rw [hγ, hmap Prod.fst measurable_fst, hmap Prod.snd measurable_snd]
    exact ⟨hx, hy⟩
