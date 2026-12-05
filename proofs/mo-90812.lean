import OMAStatements.S_mo_90812

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_90812.main := by
  intro A _ _ _ μ _ g hg
  let κ := condDistrib (id : A → A) g μ
  have hκ : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (condDistrib id g μ))
  let T (x : A) : ℝ × A := (g x, x)
  have hT : Measurable T := hg.prodMk measurable_id
  have hdis : (μ.map g) ⊗ₘ κ = μ.map T := compProd_map_condDistrib measurable_id.aemeasurable
  refine ⟨κ, hκ, ?_, ?_⟩
  · let S : Set (ℝ × A) := {p | g p.2 = p.1}
    have hS : MeasurableSet S := measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    have hnull : ((μ.map g) ⊗ₘ κ) Sᶜ = 0 := by
      rw [hdis, Measure.map_apply hT hS.compl]
      have hpre : T ⁻¹' Sᶜ = ∅ := by ext x; simp [T, S]
      rw [hpre, measure_empty]
    rw [Measure.compProd_apply hS.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS.compl)] at hnull
    filter_upwards [hnull] with r hr
    have hmeas : MeasurableSet {x | g x = r} := hg (measurableSet_singleton r)
    exact (prob_compl_eq_zero_iff hmeas).mp hr
  · rintro f hf ⟨C, hC⟩
    have hf' : Measurable (fun p : ℝ × A => f p.2) := hf.comp measurable_snd
    have hi : Integrable (fun p : ℝ × A => f p.2) ((μ.map g) ⊗ₘ κ) := by
      rw [hdis]
      exact Integrable.of_bound hf'.aestronglyMeasurable C (ae_of_all _ fun p => hC p.2)
    rw [← Measure.integral_compProd hi, hdis, integral_map hT.aemeasurable hf'.aestronglyMeasurable]
