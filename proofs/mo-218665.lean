import OMAStatements.S_mo_218665

open Matrix OMA.S_mo_218665 in
theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have h : (L a b * L a b) 0 2 = a * b := by
    simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    exact mul_pos ha hb
  · intro i
    fin_cases i <;> simp [L, Fin.sum_univ_three] <;> ring
