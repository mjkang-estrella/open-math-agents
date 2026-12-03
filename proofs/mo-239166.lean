import OMAStatements.S_mo_239166

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  rw [show Nat.divisors 6 = {1,2,3,6} by decide]
  norm_num [Finset.sum_range_succ, Finset.sum_insert]
  <;> ring
