import OMAStatements.S_mo_208230

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hm hd he
  calc
    μ s + μ s = μ (s ∪ f ⁻¹' s) := by
      rw [measure_union hd hm, he]
    _ ≤ μ univ := measure_mono (subset_univ _)
