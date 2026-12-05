import OMAStatements.S_mo_301744

theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hc hrefl hanti
  have hsing : ∀ x : codes, IsOpen ({x} : Set codes) := by
    intro x
    have h1 : IsOpen ((fun y : codes => leTest (y, x)) ⁻¹' {true} ∩
        (fun y : codes => leTest (x, y)) ⁻¹' {true}) := by
      apply IsOpen.inter
      · exact (isOpen_discrete {true}).preimage (hc.comp (continuous_id.prodMk continuous_const))
      · exact (isOpen_discrete {true}).preimage (hc.comp (continuous_const.prodMk continuous_id))
    convert h1 using 1
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro rfl
      exact ⟨hrefl y, hrefl y⟩
    · rintro ⟨h1, h2⟩
      exact hanti y x h1 h2
  haveI : DiscreteTopology codes := ⟨eq_bot_of_singletons_open hsing⟩
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance
