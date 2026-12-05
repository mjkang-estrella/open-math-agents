import OMAStatements.S_arxiv_2407_17965

open Set OMA.S_arxiv_2407_17965

namespace OMA.X_arxiv_2407_17965

theorem subset_hull {P : Type} [PartialOrder P] (S : Set P) : S ⊆ hull S := by
  intro x hx
  exact mem_sInter.mpr fun T hT => hT.1 hx

theorem hull_subset {P : Type} [PartialOrder P] {S T : Set P}
    (hST : S ⊆ T) (hT : T.OrdConnected) : hull S ⊆ T := by
  intro x hx
  exact mem_sInter.mp hx T ⟨hST, hT⟩

end OMA.X_arxiv_2407_17965

open OMA.X_arxiv_2407_17965

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  constructor
  · rintro ⟨m, hm, huniq⟩
    have hS : S ⊆ Iic m := by
      intro x hx
      obtain ⟨y, hxy, hy⟩ := S.toFinite.exists_le_maximal hx
      exact mem_Iic.mpr ((huniq y hy) ▸ hxy)
    have hgreat : IsGreatest (hull S) m :=
      ⟨subset_hull S hm.1, fun _ hx => hull_subset hS ordConnected_Iic hx⟩
    exact ⟨m, hgreat.maximal, fun _ hy => hgreat.maximal_iff.mp hy⟩
  · rintro ⟨m, hm, huniq⟩
    have hS : S ⊆ Ici m := by
      intro x hx
      obtain ⟨y, hyx, hy⟩ := S.toFinite.exists_le_minimal hx
      exact mem_Ici.mpr ((huniq y hy) ▸ hyx)
    have hleast : IsLeast (hull S) m :=
      ⟨subset_hull S hm.1, fun _ hx => hull_subset hS ordConnected_Ici hx⟩
    exact ⟨m, hleast.minimal, fun _ hy => hleast.minimal_iff.mp hy⟩
