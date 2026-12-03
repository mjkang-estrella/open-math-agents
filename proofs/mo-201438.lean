import OMAStatements.S_mo_201438

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hp
  rw [sub_mul, mul_sub, mul_sub, hp]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
  ring
