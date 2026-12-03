import OMAStatements.S_arxiv_2102_13069

open OMA.S_arxiv_2102_13069

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  classical
  have count (B : SignMatrix m n → Prop) [DecidablePred B] :
      (pairCount κ B : ℝ) = ∑ G, if B G then (partitionCount κ G : ℝ) else 0 := by
    simp only [pairCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro G _
    by_cases h : B G
    · simp only [h, true_and, if_true, partitionCount, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    · simp [h]
  rw [count A, count (fun _ => True)]
  simp only [if_true, uniformMean]
  have hc : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (SignMatrix m n) ≠ 0)
  rw [div_div_div_cancel_right₀ hc]
