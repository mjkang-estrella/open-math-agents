import OMAStatements.S_arxiv_1905_04761

open OMA.S_arxiv_1905_04761 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_04761.main := by
  intro V _ _ L _ j hj hjn
  constructor
  · intro allFaces s hs
    obtain ⟨hne,hnf⟩ := hs
    have hl : j < sᶜ.card := by
      by_contra! h
      obtain ⟨u, hsub, _, hu⟩ := exists_subsuperset_card_eq (subset_univ sᶜ) h
        (by simpa using hjn)
      exact hnf ((L.isRelLowerSet_faces (allFaces u hu)).2 hsub (nonempty_iff_ne_empty.mpr hne))
    have := card_add_card_compl s
    omega
  · intro h s hs
    by_contra hn
    have hne : s.Nonempty := card_pos.mp (hs ▸ hj)
    have hd : sᶜ ∈ dualFaces L := by simpa [dualFaces] using And.intro hne.ne_empty hn
    have := h _ hd
    have hc := card_add_card_compl s
    omega
