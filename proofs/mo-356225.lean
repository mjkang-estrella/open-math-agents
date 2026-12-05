import OMAStatements.S_mo_356225

theorem OMA.solution : type_of% @OMA.S_mo_356225.main := by
  open OMA.S_mo_356225 Finset in
  intro h
  let R := MonoidAlgebra ℤ PUnit
  have hi : augIdeal PUnit = ⊥ := by
    apply bot_unique
    intro r hr
    change augHom PUnit r = 0 at hr
    change r = 0
    let e := MonoidAlgebra.uniqueAlgEquiv ℤ (A := ℤ) PUnit
    obtain ⟨z,rfl⟩ := e.symm.surjective r
    change augHom PUnit (e.symm z) = 0 at hr
    have he : e.symm z = MonoidAlgebra.single 1 z :=
      MonoidAlgebra.uniqueAlgEquiv_symm_apply ℤ PUnit z
    rw [he] at hr
    have hz : z = 0 := by simpa [augHom,MonoidAlgebra.lift_single] using hr
    simp [hz]
  let J : Submodule Rᵐᵒᵖ R := ⊤
  have hJflat : IsFlatRightModule R J := by
    intro k m r hr
    refine ⟨1,fun _ => ⟨1,Submodule.mem_top⟩,fun _ i => (m i).val,?_,?_⟩
    · intro i
      rw [Fin.sum_univ_one]
      apply Subtype.ext
      change (m i).val = 1 * (m i).val
      rw [one_mul]
    · intro j
      have hh := congrArg J.subtype hr
      simp only [map_sum,map_smul,map_zero,Submodule.subtype_apply] at hh
      exact hh
  have hJfg : J.FG := by
    have hspan : Submodule.span Rᵐᵒᵖ {(1 : R)} = J := by
      apply le_antisymm le_top
      intro r _
      have hr := (Submodule.span Rᵐᵒᵖ {(1 : R)}).smul_mem (MulOpposite.op r)
        (Submodule.subset_span (Set.mem_singleton (1 : R)))
      change (1:R) * r ∈ Submodule.span Rᵐᵒᵖ {(1 : R)} at hr
      simpa using hr
    rw [← hspan]
    exact Submodule.fg_span_singleton 1
  have hIflat : IsFlatRightModule R (augIdeal PUnit) := by
    rw [hi]
    intro k m r hr
    refine ⟨0,fun _ => 0,fun _ _ => 0,?_,fun j => Fin.elim0 j⟩
    intro i
    have he : m i = 0 := Subtype.ext (m i).property
    simp [he]
  obtain ⟨L,_,_,⟨e⟩⟩ := h PUnit J hIflat (hi ▸ Submodule.fg_bot) hJflat hJfg
  have hzero (v : augIdeal PUnit) : v = 0 := by
    apply Subtype.ext
    have hbot : augIdeal PUnit ≤ (⊥ : Submodule Rᵐᵒᵖ R) := hi.le
    exact hbot v.property
  have heq := e.injective ((hzero (e (⟨1,Submodule.mem_top⟩,0))).trans (hzero (e (0,0))).symm)
  exact (one_ne_zero : (1:R) ≠ 0) (congrArg (fun p : J × L => p.1.val) heq)
