import OMAStatements.S_mo_237098

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hmono : StrictMono OMA.S_mo_237098.ratio := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold OMA.S_mo_237098.ratio
    have h0 : (0 : ℚ) < (n : ℚ) + 3 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  refine ⟨fun t => by ring, fun n => ?_, hmono, Set.infinite_range_of_injective hmono.injective⟩
  unfold OMA.S_mo_237098.ratio
  have h0 : (0 : ℚ) < (n : ℚ) + 3 := by positivity
  rw [one_lt_div (by positivity)]
  have : (0 : ℚ) ≤ n := by positivity
  nlinarith
