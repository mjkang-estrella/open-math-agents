import OMAStatements.S_mo_316613

theorem OMA.solution : type_of% @OMA.S_mo_316613.main := by
  intro m hm
  dsimp
  constructor
  · ring
  · have h : 0 ≤ m * (9 * m - 5) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [h]
