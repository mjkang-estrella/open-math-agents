import OMAStatements.S_mo_303995

theorem OMA.solution : type_of% @OMA.S_mo_303995.main := by
  open OMA.S_mo_303995 Set in
  intro X _ _ _ _ Y Z hY hZ
  have lift (A : Set X) (hA : IsClosed A) : Lifts A := by
    intro L hL
    let B : Set X := Subtype.val '' L
    let D : Set X := Subtype.val '' Lᶜ
    have hB : IsClosed B := hA.isClosedEmbedding_subtypeVal.isClosedMap _ hL.isClosed
    have hD : IsClosed D := hA.isClosedEmbedding_subtypeVal.isClosedMap _ hL.isOpen.isClosed_compl
    have hBD : B ⊆ Dᶜ := by
      rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
      exact hv (Subtype.val_injective he ▸ hu)
    obtain ⟨C,hC,hBC,hCD⟩ := exists_clopen_of_closed_subset_open hB hD.isOpen_compl hBD
    refine ⟨C,hC,?_⟩
    ext x
    constructor
    · intro hx
      by_contra hn
      exact hCD hx ⟨x,hn,rfl⟩
    · intro hx
      exact hBC ⟨x,hx,rfl⟩
  exact ⟨lift _ (hY.inter hZ), lift _ (hY.union hZ)⟩
