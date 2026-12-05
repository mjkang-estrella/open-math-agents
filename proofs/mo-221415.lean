import OMAStatements.S_mo_221415

open OMA.S_mo_221415 Set

theorem OMA.solution : type_of% @OMA.S_mo_221415.main := by
  refine ⟨⟨continuous_iff_le_induced.mpr le_rfl, ?_⟩, ?_, ?_⟩
  · intro τ hτ
    exact continuous_iff_le_induced.mp hτ
  · intro U
    exact isOpen_induced_iff
  · letI := lengthTopology
    intro γ δ
    have h : Topology.IsInducing arclength := ⟨rfl⟩
    exact h.inseparable_iff.symm.trans inseparable_iff_eq
