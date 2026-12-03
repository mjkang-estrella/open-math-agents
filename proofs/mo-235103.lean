import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hf ha
  constructor
  · intro h t ht
    by_contra hneg
    have hle : f t ≤ 0 := le_of_not_gt hneg
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    have hivt := intermediate_value_Icc' ht.1 (hf.mono hsub)
    obtain ⟨c, hc, hfc⟩ := hivt ⟨hle, ha.le⟩
    exact h c (hsub hc) hfc
  · intro h t ht
    exact (h t ht).ne'
