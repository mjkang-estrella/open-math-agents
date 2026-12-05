import OMAStatements.S_mo_52952

open MeasureTheory Filter Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  have hb : Bornology.IsBounded (thickening 1 (frontier Ω)) :=
    (hΩ.closure.subset frontier_subset_closure).thickening
  have ht := tendsto_measure_thickening_of_isClosed
    (μ := volume) ⟨1, zero_lt_one, hb.measure_lt_top.ne⟩ isClosed_frontier
  exact ⟨fun h ↦ h ▸ ht, fun h ↦ tendsto_nhds_unique ht h⟩
