import OMAStatements.S_arxiv_1812_03714

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro universal
  let S := {t : Finset Bool // t.Nonempty}
  have joins (x y : S) : ∃ j, IsLUB ({x,y} : Set S) j := by
    refine ⟨⟨x.val ∪ y.val, x.property.mono Finset.subset_union_left⟩, ?_, ?_⟩
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | h
      · exact Finset.subset_union_left
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact Finset.subset_union_right
    · intro a ha
      exact Finset.union_subset (ha (by simp)) (ha (by simp))
  let x : S := ⟨{false}, by simp⟩
  let y : S := ⟨{true}, by simp⟩
  obtain ⟨m, hm⟩ := (universal S).mpr (fun f g => Or.inl (joins f g)) x y
  obtain ⟨b, hb⟩ := m.property
  have hx : m.val ⊆ {false} := hm.1 (by simp : x ∈ ({x,y} : Set S))
  have hy : m.val ⊆ {true} := hm.1 (by simp : y ∈ ({x,y} : Set S))
  have h₀ := Finset.mem_singleton.mp (hx hb)
  have h₁ := Finset.mem_singleton.mp (hy hb)
  simp_all
