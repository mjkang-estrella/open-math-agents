import OMAStatements.S_mo_209391

open Set Topology OMA.S_mo_209391

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  constructor
  · rintro X _ _ ⟨f,hf,hd,hn⟩ hT
    apply hn
    have hclosed := (isCompact_range hf.continuous).isClosed
    exact Set.range_eq_univ.1 (hclosed.closure_eq.symm.trans hd.closure_eq)
  · let e := CofiniteTopology.of (X := ℕ)
    let f : CofiniteTopology ℕ → CofiniteTopology ℕ := fun x ↦ e (e.symm x + 1)
    have hf : Function.Injective f := by
      intro x y h
      apply e.symm.injective
      exact Nat.succ.inj (e.injective h)
    refine ⟨f, ⟨?_, hf⟩, ?_, ?_⟩
    · rw [isInducing_iff]
      have he (s : Set (CofiniteTopology ℕ)) :
          IsClosed s ↔ @IsClosed _ (TopologicalSpace.induced f inferInstance) s := by
        rw [CofiniteTopology.isClosed_iff, isClosed_induced_iff]
        constructor
        · rintro (rfl|hs)
          · exact ⟨univ, isClosed_univ, preimage_univ⟩
          · exact ⟨f '' s, CofiniteTopology.isClosed_iff.2 (Or.inr (hs.image _)),
              hf.preimage_image _⟩
        · rintro ⟨t,ht,rfl⟩
          rcases CofiniteTopology.isClosed_iff.1 ht with rfl|ht
          · exact Or.inl preimage_univ
          · exact Or.inr (ht.preimage hf.injOn)
      apply TopologicalSpace.ext
      funext s
      exact propext ((@isClosed_compl_iff _ _ s).symm.trans ((he sᶜ).trans
        (@isClosed_compl_iff _ (TopologicalSpace.induced f inferInstance) s)))
    · apply denseRange_iff_closure_range.2
      rcases CofiniteTopology.isClosed_iff.1 (isClosed_closure (s := range f)) with h|h
      · exact h
      · exact ((infinite_range_of_injective hf).not_finite (h.subset subset_closure)).elim
    · intro hs
      obtain ⟨x,hx⟩ := hs (e 0)
      have hh : e.symm x + 1 = 0 := e.injective hx
      omega
