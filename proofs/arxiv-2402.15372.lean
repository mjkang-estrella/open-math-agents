import OMAStatements.S_arxiv_2402_15372

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u _ hspread
  have hN : (0 : ℤ) < (n : ℤ) + d + 1 := by omega
  unfold OMA.S_arxiv_2402_15372.cliqueWeight
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    exact Int.ediv_eq_zero_of_lt (h i).1 (by linarith [(h i).2])
  · intro hsum i
    by_contra hbad
    rcases (show (n : ℤ) + d < u i ∨ u i < 0 by
      by_contra hh
      push_neg at hh
      exact hbad ⟨hh.2, hh.1⟩) with hbig | hneg
    · have hnn : ∀ j ∈ Finset.univ, 0 ≤ u j / ((n : ℤ) + d + 1) := by
        intro j _
        apply Int.ediv_nonneg _ hN.le
        have := hspread i j
        omega
      have h1 : 1 ≤ u i / ((n : ℤ) + d + 1) := by
        rw [Int.le_ediv_iff_mul_le hN]
        omega
      have h2 := Finset.single_le_sum hnn (Finset.mem_univ i)
      omega
    · have hnp : ∀ j ∈ Finset.univ, 0 ≤ -(u j / ((n : ℤ) + d + 1)) := by
        intro j _
        have hlt : u j < (n : ℤ) + d + 1 := by
          have := hspread j i
          omega
        have : u j / ((n : ℤ) + d + 1) < 1 := by
          rw [Int.ediv_lt_iff_lt_mul hN]
          omega
        omega
      have h1 : u i / ((n : ℤ) + d + 1) < 0 := by
        rw [Int.ediv_lt_iff_lt_mul hN]
        omega
      have h2 := Finset.single_le_sum hnp (Finset.mem_univ i)
      rw [Finset.sum_neg_distrib, hsum] at h2
      omega
