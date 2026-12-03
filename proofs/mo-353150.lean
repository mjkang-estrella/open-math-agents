import OMAStatements.S_mo_353150

open OMA.S_mo_353150

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  have hr : tableaux [3] row = 1 ∧ tableaux [1,2] row = 1 ∧ tableaux [1,1,1] row = 1 := by
    decide +kernel
  have hh : tableaux [3] hook = 1 ∧ tableaux [1,2] hook = 2 ∧ tableaux [1,1,1] hook = 2 := by
    decide +kernel
  have hc : tableaux [3] column = 1 ∧ tableaux [1,2] column = 1 ∧ tableaux [1,1,1] column = 1 := by
    decide +kernel
  intro x y z
  simp only [expand, hr.1, hr.2.1, hr.2.2, hh.1, hh.2.1, hh.2.2, hc.1, hc.2.1,
    hc.2.2, schur3, schur21]
  constructor
  · ring
  constructor <;> ring
