import OMAStatements.S_mo_345970

open OMA.S_mo_345970 in
theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | _ | k <;>
      simp [Finset.sum_range_succ, bernoulliHalf, binomPMF] <;> norm_num
  · intro k
    rcases k with _ | _ | k <;>
      simp [Finset.sum_range_succ, bernoulliHalf, binomPMF] <;> norm_num
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, bernoulliHalf]; norm_num
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [bernoulliHalf, h0, h1]
  · intro k
    unfold bernoulliHalf
    split_ifs <;> norm_num
  · simp [bernoulliHalf]
  · funext k
    rcases k with _ | _ | k <;> simp [bernoulliHalf, binomPMF] <;> norm_num
