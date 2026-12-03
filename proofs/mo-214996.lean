import OMAStatements.S_mo_214996

theorem OMA.solution : type_of% @OMA.S_mo_214996.main := by
  intro a b x
  simp [Matrix.det_fin_three]
  <;> ring
