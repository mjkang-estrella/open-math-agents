import OMAStatements.S_mo_456404

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]; ring
  · simp [OMA.S_mo_456404.reflect]
  · simp [OMA.S_mo_456404.pairing]
  · simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]
  · simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]
