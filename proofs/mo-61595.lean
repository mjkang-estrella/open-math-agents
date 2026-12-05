import OMAStatements.S_mo_61595

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_61595.main := by
  refine ⟨by decide, ?_, ?_, by decide, by decide⟩
  · intro a b
    cases a <;> cases b <;> decide
  · intro a b
    cases a <;> cases b <;> decide
