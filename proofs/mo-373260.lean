import OMAStatements.S_mo_373260

import Mathlib

open MeasureTheory Filter Topology Set OMA.S_mo_373260 in
theorem OMA.solution : type_of% @OMA.S_mo_373260.main := by
  intro X _ _ _ _ M
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
  constructor
  · intro h
    apply isCompact_iff_isSeqCompact.mpr
    intro u hu
    obtain ⟨ε, _, hpos, hε⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    choose v hv hd using fun n => Metric.mem_closure_iff.mp (hu n) (ε n) (hpos n)
    obtain ⟨a,φ,hφ,ha⟩ := h v hv
    have hdist : Tendsto (fun n => dist (v n) (u n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg)
        (fun n => (dist_comm _ _).trans_le (hd n).le) hε
    exact ⟨a, isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun n => subset_closure (hv (φ n))),
      φ, hφ, ha.congr_dist (hdist.comp hφ.tendsto_atTop)⟩
  · intro h u hu
    obtain ⟨a,_,φ,hφ,ha⟩ := h.isSeqCompact (fun n => subset_closure (hu n))
    exact ⟨a,φ,hφ,ha⟩
