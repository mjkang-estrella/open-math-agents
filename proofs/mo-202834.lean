import OMAStatements.S_mo_202834

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  rw [mul_comm (w - σ w) (z - σ z), show w - z = -(z - w) by ring, map_neg, neg_mul_neg]
