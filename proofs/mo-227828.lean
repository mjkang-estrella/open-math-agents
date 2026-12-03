import OMAStatements.S_mo_227828

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν _ s hs hμ
  refine ⟨sᶜ, hs.measurableSet.compl, hμ, ?_⟩
  simpa using hs.measure_zero ν
