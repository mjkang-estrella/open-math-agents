import OMAStatements.S_mo_201773

open Set

theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _ x
  constructor
  · intro h
    obtain ⟨Z,hZ,hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ h
    have hx := hCZ (mem_connectedComponent (x := x))
    have he : connectedComponent x = Z :=
      hCZ.antisymm (hZ.1.isConnected.subset_connectedComponent hx)
    refine ⟨Z,hZ,hx,fun W hW hne => Set.disjoint_left.mpr ?_⟩
    intro y hyW hyZ
    have hy : y ∈ connectedComponent x := he.symm ▸ hyZ
    have hWZ : W ⊆ Z := (hW.1.isConnected.subset_connectedComponent hyW).trans
      (by rw [← connectedComponent_eq hy, he])
    exact hne (hWZ.antisymm (hW.2 hZ.1 hWZ))
  · rintro ⟨Z,hZ,hx,hd⟩
    let C := (irreducibleComponents X) \ {Z}
    have hC : IsClosed (⋃₀ C) := by
      rw [sUnion_eq_biUnion]
      exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
        (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)
    have he : Z = (⋃₀ C)ᶜ := by
      ext y
      constructor
      · intro hy hy'
        obtain ⟨W,hW,hyW⟩ := mem_sUnion.mp hy'
        exact Set.disjoint_left.mp (hd W hW.1 (by simpa using hW.2)) hyW hy
      · intro hy
        have hall : y ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
        obtain ⟨W,hW,hyW⟩ := mem_sUnion.mp hall
        by_cases h : W = Z
        · rwa [h] at hyW
        · exact (hy (mem_sUnion.mpr ⟨W, ⟨hW, by simpa using h⟩, hyW⟩)).elim
    have hcl : IsClopen Z := ⟨isClosed_of_mem_irreducibleComponents _ hZ, by rw [he]; exact hC.isOpen_compl⟩
    have hEq : connectedComponent x = Z :=
      (hcl.connectedComponent_subset hx).antisymm (hZ.1.isConnected.subset_connectedComponent hx)
    rw [hEq]
    exact hZ.1
