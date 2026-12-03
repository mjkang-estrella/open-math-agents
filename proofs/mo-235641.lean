import OMAStatements.S_mo_235641

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)),
    Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [Finset.sum_mul] using congrArg (fun x => x * B j k) (h j)
