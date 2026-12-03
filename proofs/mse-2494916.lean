import OMAStatements.S_mse_2494916

open OMA.S_mse_2494916

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := by
  decide +kernel
