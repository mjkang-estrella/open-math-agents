import OMAStatements.S_mo_187801

theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  simp only [OMA.S_mo_187801.points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, ?_⟩ <;> norm_num [OMA.S_mo_187801.onCurve]
