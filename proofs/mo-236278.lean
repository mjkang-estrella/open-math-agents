import OMAStatements.S_mo_236278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236278.main := by
  intro t ht C
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t)
  refine ⟨n, ?_⟩
  have hnt := (div_lt_iff₀ ht).mp hn
  exact (show C < ((n : ℝ) + 1) * t + 1 by linarith).trans_le (Real.add_one_le_exp _)
