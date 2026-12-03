import OMAStatements.S_arxiv_2410_04443

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2410_04443
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro H
  let p : Parameters := ⟨0, 1, 0, 0, 1, 1⟩
  let q : Parameters := ⟨0, 2, 0, 0, 1, 1⟩
  have hp : p.Admissible := by norm_num [Parameters.Admissible, p]
  have hq : q.Admissible := by norm_num [Parameters.Admissible, q]
  obtain ⟨est, he⟩ := H 1 1 one_pos one_pos p hp
  have hlaw : observationLaw 1 1 p = observationLaw 1 1 q := by
    have heq : observations 1 p = observations 1 q := by
      funext z n
      simp [observations, p, q]
    simp [observationLaw, heq, pathMeasure, drift, p, q]
  haveI : IsProbabilityMeasure (pathMeasure 1 1 p) := by
    unfold pathMeasure
    infer_instance
  haveI : IsProbabilityMeasure (observationLaw 1 1 p) := by
    unfold observationLaw
    apply Measure.isProbabilityMeasure_map
    · apply Measurable.aemeasurable
      apply measurable_pi_lambda
      intro n
      simp [observations, p]
      fun_prop
  have h₁ := he p hp
  have h₂ := he q hq
  rw [← hlaw] at h₂
  obtain ⟨y, hy, hy'⟩ := (h₁.and h₂).exists
  have hc := tendsto_nhds_unique hy.2 hy'.2
  have := congrArg (fun z : ParameterCoordinates => z.2.1) hc
  norm_num [Parameters.coordinates, p, q] at this
