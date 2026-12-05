import OMAStatements.S_arxiv_1805_12297

open OMA.S_arxiv_1805_12297 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297.main := by
  intro K _ _ n k d hk _ w U _
  dsimp only
  have grow (i m) : rankCount w i (m+1) =
      rankCount w i m + if permutationValue w m < i then 1 else 0 := by
    by_cases h : permutationValue w m < i <;> simp [h, rankCount, range_add_one, filter_insert, apply_ite Finset.card]
  constructor
  · intro h i hi
    have hb (j) (hj : k ≤ j) : rankCount w i j ≤ rankCount w i k + (j-k) := by
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [grow]
        split <;> omega
    have := hb d hk
    have := h i hi
    omega
  · intro hdec h i hi
    by_cases hex : ∃ a < k, permutationValue w a < i
    · obtain ⟨a, ha, hai⟩ := hex
      have he (j) (hj : k ≤ j) (hjd : j ≤ d) :
          rankCount w i j = rankCount w i k + (j-k) := by
        induction j, hj using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hv : permutationValue w m < i :=
            (hdec (show a < d by omega) (show m < d by omega) (by omega : a < m)).trans hai
          rw [grow, if_pos hv, ih (by omega)]
          omega
      have := he d hk le_rfl
      have := h i hi
      omega
    · have hz : rankCount w i k = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro a ha hai
        exact hex ⟨a, mem_range.mp ha, hai⟩
      simp [hz]
