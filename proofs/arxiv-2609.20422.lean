import OMAStatements.S_arxiv_2609_20422

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM h1 h2
  set S := (M.biUnion fun i => ({i - 1, i} : Finset ℕ)) ∩ Icc 1 (k - 1) with hS
  have memS : ∀ x ∈ M, x ≠ k → x ∈ S := by
    intro x hx hxk
    have := hM hx
    rw [mem_Icc] at this
    rw [hS, mem_inter, mem_biUnion, mem_Icc]
    exact ⟨⟨x, hx, by simp⟩, this.1, by omega⟩
  by_cases hkM : k ∈ M
  · have hcomp : (Icc 1 k \ M).Nonempty := by
      rw [sdiff_nonempty]
      intro h
      have := card_le_card h
      simp at this
      omega
    set j := (Icc 1 k \ M).max' hcomp with hjdef
    have hj : j ∈ Icc 1 k \ M := max'_mem _ _
    rw [mem_sdiff, mem_Icc] at hj
    have hjk : j ≠ k := fun h => hj.2 (h ▸ hkM)
    have hj1 : j + 1 ∈ M := by
      by_contra hn
      have : j + 1 ∈ Icc 1 k \ M := by
        rw [mem_sdiff, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hn⟩
      have := le_max' _ _ this
      rw [← hjdef] at this
      omega
    have hsub : insert j (M.erase k) ⊆ S := by
      intro x hx
      rw [mem_insert] at hx
      rcases hx with hx | hx
      · rw [hx, hS, mem_inter, mem_biUnion, mem_Icc]
        exact ⟨⟨j + 1, hj1, by simp⟩, hj.1.1, by omega⟩
      · rw [mem_erase] at hx
        exact memS x hx.2 hx.1
    have hjn : j ∉ M.erase k := fun h => hj.2 (mem_of_mem_erase h)
    have := card_le_card hsub
    rw [card_insert_of_notMem hjn, card_erase_of_mem hkM] at this
    omega
  · exact card_le_card fun x hx => memS x hx (fun h => hkM (h ▸ hx))
