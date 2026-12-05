import OMAStatements.S_mo_279754

open OMA.S_mo_279754

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_279754.main := by
  intro n hn
  have hlo := (Finset.mem_Icc.mp hn).1
  have hhi := (Finset.mem_Icc.mp hn).2
  interval_cases n <;> decide
