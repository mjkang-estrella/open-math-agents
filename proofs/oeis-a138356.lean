import OMAStatements.S_oeis_a138356

open OMA.S_oeis_a138356

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138356.main := by
  intro n
  fin_cases n <;>
    norm_num [aData, Finset.sum_range_succ, c, catalan_eq_centralBinom_div, Nat.centralBinom,
      Nat.choose]
