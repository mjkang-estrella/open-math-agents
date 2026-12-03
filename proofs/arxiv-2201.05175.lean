import OMAStatements.S_arxiv_2201_05175

open OMA.S_arxiv_2201_05175

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hn hj i
  have hlow (k : ℤ) (h : n k ≤ 1) : update n j k = n k + 2 := by
    rw [update, (hj k).2.1 h, (hj (k-1)).2.2 (by convert h using 1 <;> ring)]
    ring
  have hnon (k : ℤ) : 0 ≤ update n j k := by
    by_cases hk : n k ≤ 1
    · rw [hlow k hk]
      linarith [(hn k).1]
    · unfold update
      rcases (hj (k-1)).1 with h₁|h₁ <;> rcases (hj k).1 with h₂|h₂ <;> omega
  refine ⟨hnon i, ?_, ?_⟩
  · by_cases hi : n i ≤ 1
    · left
      rw [hlow i hi]
      linarith [(hn i).1]
    by_cases hi' : n (i+1) ≤ 1
    · right
      rw [hlow (i+1) hi']
      linarith [(hn (i+1)).1]
    rw [update, update, show i+1-1=i by ring]
    rcases (hj (i-1)).1 with e|e <;> rcases (hj i).1 with f|f <;>
      rcases (hj (i+1)).1 with g|g <;> omega
  · have hcast (k : ℤ) : (j k : ZMod 2) = 1 := by
      rcases (hj k).1 with e|e <;> rw [e] <;> decide
    rw [update, Int.cast_sub, Int.cast_add, hcast, hcast, add_sub_cancel_right, (hn i).2.2]
