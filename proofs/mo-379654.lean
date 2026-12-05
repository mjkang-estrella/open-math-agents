import OMAStatements.S_mo_379654

open OMA.S_mo_379654 in
theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V _ G hG hcover
  haveI := hG.nonempty
  have wholeTree (F : SimpleGraph V) (hF : F.IsTree) : IsTreeOn F Set.univ := by
    exact ⟨Set.univ_nonempty, hF.isAcyclic, by simp,
      fun u _ v _ => hF.connected.preconnected u v⟩
  have cardBound (S : Set V) : S.ncard ≤ Nat.card V := by
    simpa using Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ
  constructor
  · obtain ⟨m, T₁, T₂, T₃, S₁, S₂, S₃, h₁, h₂, h₃, hAll, ht₁, ht₂, ht₃, _⟩ := hcover
    obtain ⟨F₁, hle₁, hg₁, hf₁⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h₁ ht₁.2.1
    obtain ⟨F₂, hle₂, hg₂, hf₂⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h₂ ht₂.2.1
    obtain ⟨F₃, hle₃, hg₃, hf₃⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h₃ ht₃.2.1
    exact ⟨F₁, F₂, F₃, Set.univ, Set.univ, Set.univ, hg₁, hg₂, hg₃,
      hAll.trans (sup_le_sup (sup_le_sup hle₁ hle₂) hle₃),
      wholeTree F₁ hf₁, wholeTree F₂ hf₂, wholeTree F₃ hf₃, by simp only [Set.ncard_univ]; omega⟩
  · rintro m ⟨T₁, T₂, T₃, S₁, S₂, S₃, _, _, _, _, _, _, _, rfl⟩
    have h₁ := cardBound S₁
    have h₂ := cardBound S₂
    have h₃ := cardBound S₃
    omega
