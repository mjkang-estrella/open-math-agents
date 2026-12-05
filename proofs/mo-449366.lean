import OMAStatements.S_mo_449366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449366.main := by
  intro f n w x hf hw hsum
  simpa only [smul_eq_mul] using hf.map_sum_le (fun i _ => hw i) hsum (fun _ _ => Set.mem_univ _)
