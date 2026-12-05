import OMAStatements.S_mo_304342

open OMA.S_mo_304342 in
theorem OMA.solution : type_of% @OMA.S_mo_304342.main := by
  intro x
  have h (i : Fin 4) : A.mulVec x i = x ⟨i.val, by omega⟩ := by
    fin_cases i <;> norm_num [A,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
      apply congrArg x <;> decide
  constructor
  · intro he
    exact ⟨(h 0).symm.trans (congrFun he 0), (h 1).symm.trans (congrFun he 1),
      (h 2).symm.trans (congrFun he 2), (h 3).symm.trans (congrFun he 3)⟩
  · rintro ⟨h0,h1,h2,h3⟩
    funext i
    rw [h]
    fin_cases i <;> assumption
