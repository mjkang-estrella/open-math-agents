import OMAStatements.S_mo_472987

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_472987.main := by
  refine ⟨continuous_top,?_,?_⟩
  · intro Y f _
    exact ⟨f,⟨continuous_top,rfl⟩,fun g hg => hg.2⟩
  · rw [@induced_id Bool ⊤]
    intro h
    have ho : IsOpen[⊤] ({true} : Set Bool) := h.symm ▸ (show IsOpen[⊥] {true} from trivial)
    rcases (TopologicalSpace.isOpen_top_iff _).mp ho with he|he
    · have ht : true ∈ ({true} : Set Bool) := Set.mem_singleton _
      rw [he] at ht
      exact ht
    · have hf : false ∈ ({true} : Set Bool) := he.symm ▸ Set.mem_univ false
      exact Bool.false_ne_true (Set.mem_singleton_iff.mp hf)
