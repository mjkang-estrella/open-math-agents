import OMAStatements.S_mo_237860

open OMA.S_mo_237860

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply] <;> simp [skew, Fin.sum_univ_two, Matrix.one_apply, ha]
